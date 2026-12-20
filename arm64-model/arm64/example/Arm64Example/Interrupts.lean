-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def irqBaseState : MachineState :=
  { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := Memory.zero.write32 0x1000 (encode .nop) }
    sys := { currentEl := .el0, pstate := { el := .el0, i := false }, vbarEl1 := 0x400000 } }

theorem irq_unmasked_delivers :
    let m := injectIrq irqBaseState 7
    m.cpu.pc = 0x400480 ∧
    m.sys.currentEl = .el1 ∧
    m.sys.pstate.i = true ∧
    m.sys.elrEl1 = 0x1000 ∧
    m.gic.active &&& gicBit 7 ≠ 0 := by
  decide +kernel

theorem irq_masked_stays_pending :
    let m0 := { irqBaseState with sys := { irqBaseState.sys with pstate := { el := .el0, i := true } } }
    let m := injectIrq m0 7
    m.cpu.pc = 0x1000 ∧ m.gic.pendingIrq? = some 7 ∧ m.gic.active = 0 := by
  decide +kernel

theorem irq_delivered_after_unmask :
    let m0 := { irqBaseState with sys := { irqBaseState.sys with pstate := { el := .el0, i := true } } }
    let m1 := injectIrq m0 7
    let m2 := deliverPendingIrq { m1 with sys := { m1.sys with pstate := { el := .el0, i := false } } }
    m2.cpu.pc = 0x400480 ∧ m2.gic.active &&& gicBit 7 ≠ 0 ∧ m2.gic.pending = 0 := by
  decide +kernel

def timerProgramState : MachineState :=
  let mem := ((Memory.zero.write32 0x1000 (encode .nop)).write32 0x1004 (encode .nop)).write32 0x1008 (encode .nop)
  { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := mem }
    sys := { currentEl := .el0, pstate := { el := .el0, i := false }, vbarEl1 := 0x400000 }
    timer := GenericTimer.setTimer {} 2 true false }

theorem timer_irq_not_before_cval :
    let m := match stepSystem timerProgramState with | .running m => m | _ => {}
    m.cpu.pc = 0x1004 ∧ m.timer.pendingIrq = false := by
  decide +kernel

theorem timer_irq_delivered_at_cval :
    let m1 := match stepSystem timerProgramState with | .running m => m | _ => {}
    let m2 := match stepSystem m1 with | .running m => m | _ => {}
    m2.timer.pendingIrq = true ∧
    m2.cpu.pc = 0x400480 ∧
    m2.sys.elrEl1 = 0x1008 ∧
    m2.gic.active &&& gicBit 30 ≠ 0 := by
  decide +kernel

#eval (injectIrq irqBaseState 7).cpu.pc
