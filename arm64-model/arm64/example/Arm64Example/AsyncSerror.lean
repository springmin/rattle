-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Asynchronous physical SError pending latch and delivery:
    ISR_EL1.A, PSTATE.A masking, SCR_EL3.EA / HCR_EL2.AMO / TGE routing,
    instruction-boundary delivery after a normal step, and SError priority
    over a pending physical IRQ. -/

def asyncSerrorBase (el : ExceptionLevel) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el, spSel := el != .el0, a := false }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem async_serror_helpers_and_isr :
    physicalSerrorTargets = 3 ∧
    isrABit = (1 : UInt64) <<< 8 ∧
    physicalSerrorPending ({} : MachineState) = false ∧
    physicalSerrorPending (injectAsyncSerror ({} : MachineState)) = true ∧
    physicalSerrorPending (clearAsyncSerrorPending
      (injectAsyncSerror ({} : MachineState))) = false ∧
    isrEl1Value (injectAsyncSerror (asyncSerrorBase .el1)) &&& isrABit ≠ 0 ∧
    isrEl1Value (asyncSerrorBase .el1) &&& isrABit = 0 := by
  decide +kernel

theorem async_serror_routing_and_masking :
    let m := asyncSerrorBase .el1
    let rEl1 := deliverPendingPhysicalSerror (injectAsyncSerror m)
    let mMasked := { m with sys := { m.sys with pstate := { m.sys.pstate with a := true } } }
    let rMasked := deliverPendingPhysicalSerror (injectAsyncSerror mMasked)
    let mAmO := { m with sys := { m.sys with hcrEl2 := hcrAmoBit } }
    let rEl2 := deliverPendingPhysicalSerror (injectAsyncSerror mAmO)
    let mEa := { m with sys := { m.sys with hcrEl2 := hcrAmoBit, scrEl3 := scrEaBit } }
    let rEl3 := deliverPendingPhysicalSerror (injectAsyncSerror mEa)
    let mEl0 := asyncSerrorBase .el0
    let rEl0El1 := deliverPendingPhysicalSerror (injectAsyncSerror mEl0)
    let mEl0AmO := { mEl0 with sys := { mEl0.sys with hcrEl2 := hcrAmoBit } }
    let rEl0El2 := deliverPendingPhysicalSerror (injectAsyncSerror mEl0AmO)
    let mEl0Tge := { mEl0 with sys := { mEl0.sys with
      hcrEl2 := hcrE2hBit ||| hcrTgeBit } }
    let rEl0Tge := deliverPendingPhysicalSerror (injectAsyncSerror mEl0Tge)
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x400380 ∧
    rEl1.sys.elrEl1 = 0x2000 ∧ rEl1.sys.esrEl1 = 0 ∧
    rEl1.sys.pstate.a = true ∧ rEl1.serrorPending = false ∧
    rMasked.sys.currentEl = .el1 ∧ rMasked.cpu.pc = 0x2000 ∧
    rMasked.serrorPending = true ∧ rMasked.sys.pstate.a = true ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x800580 ∧
    rEl2.sys.elrEl2 = 0x2000 ∧ rEl2.serrorPending = false ∧
    rEl2.sys.pstate.a = true ∧
    rEl3.sys.currentEl = .el3 ∧ rEl3.cpu.pc = 0x600580 ∧
    rEl3.sys.elrEl3 = 0x2000 ∧ rEl3.sys.security = .secure ∧
    rEl3.serrorPending = false ∧
    rEl0El1.sys.currentEl = .el1 ∧ rEl0El1.cpu.pc = 0x400580 ∧
    rEl0El1.sys.elrEl1 = 0x2000 ∧
    rEl0El2.sys.currentEl = .el2 ∧ rEl0El2.cpu.pc = 0x800580 ∧
    rEl0Tge.sys.currentEl = .el2 ∧ rEl0Tge.cpu.pc = 0x800580 ∧
    rEl0Tge.sys.elrEl2 = 0x2000 := by
  native_decide

theorem async_serror_instruction_boundary_delivery :
    let code := Memory.write32 Memory.zero 0x2000 (encode .nop)
    let m0 : MachineState :=
      { cpu := { pc := 0x2000, mem := code }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true, f := true, a := false }
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
        serrorPending := true }
    let rTrace : MachineState :=
      match stepSystemWithSysRegs m0 with
      | .running m' => m'
      | _ => {}
    let mMasked : MachineState :=
      { m0 with sys := { m0.sys with pstate := { m0.sys.pstate with a := true } } }
    let rMasked : MachineState :=
      match stepSystemWithSysRegs mMasked with
      | .running m' => m'
      | _ => {}
    let mEl2 : MachineState :=
      { m0 with sys := { m0.sys with hcrEl2 := hcrAmoBit } }
    let rEl2 : MachineState :=
      match stepSystemWithSysRegs mEl2 with
      | .running m' => m'
      | _ => {}
    rTrace.sys.currentEl = .el1 ∧ rTrace.cpu.pc = 0x400380 ∧
    rTrace.sys.elrEl1 = 0x2004 ∧ rTrace.sys.pstate.a = true ∧
    rTrace.serrorPending = false ∧
    rMasked.sys.currentEl = .el1 ∧ rMasked.cpu.pc = 0x2004 ∧
    rMasked.serrorPending = true ∧ rMasked.sys.pstate.a = true ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x800580 ∧
    rEl2.sys.elrEl2 = 0x2004 ∧ rEl2.serrorPending = false ∧
    rEl2.sys.pstate.a = true := by
  native_decide

theorem async_serror_precedes_pending_irq :
    let m := asyncSerrorBase .el1
    let mIrq := { (injectAsyncSerror m) with
      gic := ({} : GicState).raiseIrq 7 }
    let r := deliverPendingPhysical mIrq
    r.sys.currentEl = .el1 ∧ r.cpu.pc = 0x400380 ∧
    r.serrorPending = false ∧
    r.gic.pending = gicBit 7 ∧ r.gic.active = 0 := by
  decide +kernel

theorem async_serror_service_helpers :
    let m := injectAsyncSerror (asyncSerrorBase .el1)
    let r := servicePendingSerror m
    r.sys.currentEl = .el1 ∧ r.cpu.pc = 0x400380 ∧
    r.serrorPending = false ∧ r.sys.elrEl1 = 0x2000 := by
  decide +kernel
