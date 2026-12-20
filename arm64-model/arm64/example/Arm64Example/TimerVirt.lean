-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def timerTrapProgram : Memory :=
  Memory.zero.write32 0x400000 (encode (.mrs (x 0) .cntpctEl0))
    |>.write32 0x400004 (encode .nop)

def timerVirtStart (cnthctl : UInt64) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := timerTrapProgram }
        sys := { currentEl := .el0, pstate := { el := .el0, i := true },
                 vbarEl1 := 0x500000, cnthctlEl2 := cnthctl,
                 cntkctlEl1 := 0x303 }
        timer := { cntpct := 0x1234 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, inGuest := true }
    vgic := {}
    vtimer := {} }

def timerVirtStepOk (o : VirtOutcome) : VirtMachineState :=
  match o with
  | .running v => v
  | _ => {}

def timerTrapTrapped := timerVirtStepOk (vstep (timerVirtStart 0))
def timerTrapAllowed := timerVirtStepOk (vstep (timerVirtStart 1))

theorem cnthctl_traps_physical_counter_access :
    timerTrapTrapped.host.cpu.pc = 0x800400 ∧
    timerTrapTrapped.host.sys.currentEl = .el2 ∧
    timerTrapTrapped.el2.inGuest = false ∧
    timerTrapTrapped.el2.elrEl2 = 0x400000 ∧
    timerTrapTrapped.el2.esrEl2 = esrForSysRegTrap .cntpctEl0 false (x 0) ∧
    timerTrapTrapped.host.cpu.getReg (x 0) = 0 := by
  native_decide

theorem cnthctl_allows_physical_counter_access :
    timerTrapAllowed.host.cpu.pc = 0x400004 ∧
    timerTrapAllowed.host.sys.currentEl = .el0 ∧
    timerTrapAllowed.el2.inGuest = true ∧
    timerTrapAllowed.host.cpu.getReg (x 0) = 0x1234 := by
  native_decide

def timerCvalProgram : Memory :=
  let mem := Memory.zero.write32 0x400000 (encode (.movz (x 1) 0x55 0))
  let mem := mem.write32 0x400004 (encode (.msr .cntpCvalEl0 (x 1)))
  mem.write32 0x400008 (encode .nop)

def timerCvalStart (cnthctl : UInt64) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := timerCvalProgram }
        sys := { currentEl := .el0, pstate := { el := .el0, i := true },
                 vbarEl1 := 0x500000, cnthctlEl2 := cnthctl,
                 cntkctlEl1 := 0x303 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, inGuest := true }
    vgic := {}
    vtimer := {} }

def timerCvalStepOk (o : VirtOutcome) : VirtMachineState :=
  match o with
  | .running v => v
  | _ => {}

def timerCvalTrap1 := timerCvalStepOk (vstep (timerCvalStart 0))
def timerCvalTrap2 := timerCvalStepOk (vstep timerCvalTrap1)
def timerCvalAllowed1 := timerCvalStepOk (vstep (timerCvalStart 2))
def timerCvalAllowed2 := timerCvalStepOk (vstep timerCvalAllowed1)

theorem cnthctl_cval_trap_and_allow :
    timerCvalTrap1.host.cpu.pc = 0x400004 ∧
    timerCvalTrap2.host.cpu.pc = 0x800400 ∧
    timerCvalTrap2.el2.inGuest = false ∧
    timerCvalTrap2.el2.esrEl2 = esrForSysRegTrap .cntpCvalEl0 true (x 1) ∧
    timerCvalAllowed2.host.cpu.pc = 0x400008 ∧
    timerCvalAllowed2.host.timer.cntpCval = 0x55 ∧
    timerCvalAllowed2.el2.inGuest = true := by
  native_decide

def cntvoffState : MachineState :=
  { sys := { currentEl := .el1, pstate := { el := .el1 } }
    vtimer := { cntpct := 10, cntpCval := 8, cntpCtl := 1 } }

def cntvoffWritten : MachineState :=
  writeSysReg cntvoffState .cntvoffEl2 3

theorem cntvoff_shifts_virtual_counter :
    cntvoffWritten.sys.cntvoffEl2 = 3 ∧
    cntvoffWritten.vtimer.cntpct = 7 ∧
    readSysReg cntvoffWritten .cntvctEl0 = 7 ∧
    cntvoffWritten.vtimer.pendingIrq = false ∧
    (cntvoffWritten.vtimer.advance 1).pendingIrq = true := by
  native_decide


def timerVirtCntProgram : Memory :=
  Memory.zero.write32 0x400000 (encode (.mrs (x 0) .cntvctEl0))
    |>.write32 0x400004 (encode (.mrs (x 1) .cntvCvalEl0))

def timerVirtCntStart (cnthctl : UInt64) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := timerVirtCntProgram }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x500000, cnthctlEl2 := cnthctl } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, inGuest := true }
    vgic := {}
    vtimer := { cntpct := 0x99 } }

def timerVirtTrapStart := timerVirtStepOk (vstep (timerVirtCntStart ((1 : UInt64) <<< 14)))
def timerVirtTrapStart2 : VirtMachineState :=
  let s := timerVirtCntStart ((1 : UInt64) <<< 13)
  timerVirtStepOk (vstep { s with host := { s.host with
    cpu := { s.host.cpu with pc := 0x400004 } } })
def timerVirtAllowed := timerVirtStepOk (vstep (timerVirtCntStart 0))

theorem cnthctl_virtual_counter_and_timer_traps :
    timerVirtTrapStart.host.cpu.pc = 0x800400 ∧
    timerVirtTrapStart.el2.inGuest = false ∧
    timerVirtTrapStart.el2.esrEl2 = esrForSysRegTrap .cntvctEl0 false (x 0) ∧
    timerVirtTrapStart2.host.cpu.pc = 0x800400 ∧
    timerVirtTrapStart2.el2.esrEl2 = esrForSysRegTrap .cntvCvalEl0 false (x 1) ∧
    timerVirtAllowed.host.cpu.pc = 0x400004 ∧
    timerVirtAllowed.host.cpu.getReg (x 0) = 0x99 ∧
    timerVirtAllowed.el2.inGuest = true := by
  native_decide
