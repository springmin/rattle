-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! EL0-EL3 system-register privilege classes and EL0 timer access traps. -/

def permBaseState : MachineState :=
  { sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def permEl1State : MachineState :=
  { permBaseState with sys := { permBaseState.sys with
      currentEl := .el1, pstate := { el := .el1 } } }

def permEl2State : MachineState :=
  { permBaseState with sys := { permBaseState.sys with
      currentEl := .el2, pstate := { el := .el2 } } }

def permEl3State : MachineState :=
  { permBaseState with sys := { permBaseState.sys with
      currentEl := .el3, pstate := { el := .el3 } } }

theorem sysreg_privilege_classes :
    sysRegClass .scrEl3 = .el3 ∧
    sysRegClass .vbarEl3 = .el3 ∧
    sysRegClass .hcrEl2 = .el2 ∧
    sysRegClass .cntvoffEl2 = .el2 ∧
    sysRegClass .ttbr0El1 = .el1 ∧
    sysRegClass .cntkctlEl1 = .el1 ∧
    sysRegClass .cntpctEl0 = .el0Timer ∧
    sysRegClass .cntpCvalEl0 = .el0Timer ∧
    sysRegClass .cntvCtlEl0 = .el0Timer ∧
    sysRegClass .cntfrqEl0 = .el0Timer ∧
    sysRegClass .tpidrEl0 = .el0 ∧
    sysRegClass .nzcv = .el0 := by
  decide +kernel

theorem sysreg_trap_matrix_pure :
    sysRegTrapTarget permEl1State .scrEl3 false = .toEl3 ∧
    sysRegTrapTarget permEl2State .scrEl3 false = .toEl3 ∧
    sysRegTrapTarget permEl3State .scrEl3 false = .none ∧
    sysRegTrapTarget permEl1State .hcrEl2 false = .toEl2 ∧
    sysRegTrapTarget permBaseState .vbarEl2 false = .toEl2 ∧
    sysRegTrapTarget permEl2State .vbarEl2 false = .none ∧
    sysRegTrapTarget permEl3State .hcrEl2 false = .none ∧
    sysRegTrapTarget permBaseState .ttbr0El1 false = .toEl1 ∧
    sysRegTrapTarget permEl1State .ttbr0El1 false = .none ∧
    sysRegTrapTarget permEl2State .cntkctlEl1 false = .none ∧
    sysRegTrapTarget permBaseState .nzcv false = .none := by
  decide +kernel

def permEl0Timer (cntkctl : UInt64) : MachineState :=
  { permBaseState with sys := { permBaseState.sys with cntkctlEl1 := cntkctl } }

theorem el0_cntkctl_access_bits :
    let m0 := permEl0Timer 0
    let m1 := permEl0Timer 1
    let m2 := permEl0Timer 2
    let m8 := permEl0Timer 0x100
    let m9 := permEl0Timer 0x200
    sysRegTrapTarget m0 .cntpctEl0 false = .toEl1 ∧
    sysRegTrapTarget m0 .cntvctEl0 false = .toEl1 ∧
    sysRegTrapTarget m0 .cntpCvalEl0 false = .toEl1 ∧
    sysRegTrapTarget m0 .cntpCtlEl0 true = .toEl1 ∧
    sysRegTrapTarget m0 .cntvCvalEl0 false = .toEl1 ∧
    sysRegTrapTarget m0 .cntvCtlEl0 true = .toEl1 ∧
    sysRegTrapTarget m0 .cntfrqEl0 false = .none ∧
    sysRegTrapTarget m0 .cntfrqEl0 true = .toEl1 ∧
    sysRegTrapTarget m1 .cntpctEl0 false = .none ∧
    sysRegTrapTarget m2 .cntvctEl0 false = .none ∧
    sysRegTrapTarget m8 .cntpCvalEl0 false = .none ∧
    sysRegTrapTarget m8 .cntpCtlEl0 true = .none ∧
    sysRegTrapTarget m9 .cntvCvalEl0 false = .none ∧
    sysRegTrapTarget m9 .cntvCtlEl0 true = .none ∧
    sysRegTrapTarget m1 .cntvctEl0 false = .toEl1 ∧
    sysRegTrapTarget m8 .cntvCvalEl0 false = .toEl1 := by
  decide +kernel

def permEl1VirtTimer (hcr cnthctl cntkctl : UInt64) : MachineState :=
  { permEl1State with sys := { permEl1State.sys with
      hcrEl2 := hcr, cnthctlEl2 := cnthctl, cntkctlEl1 := cntkctl } }

theorem cnthctl_trap_matrix_pure :
    let m0 := permEl1VirtTimer 1 0 0
    let mPhysEn := permEl1VirtTimer 1 3 0
    let mTvct := permEl1VirtTimer 1 0x4000 0
    let mTvt := permEl1VirtTimer 1 0x2000 0
    let mNoVm := permEl1VirtTimer 0 0 0
    sysRegTrapTarget m0 .cntpctEl0 false = .toEl2 ∧
    sysRegTrapTarget m0 .cntpCtlEl0 true = .toEl2 ∧
    sysRegTrapTarget m0 .cntvctEl0 false = .none ∧
    sysRegTrapTarget m0 .cntvCtlEl0 false = .none ∧
    sysRegTrapTarget mPhysEn .cntpctEl0 false = .none ∧
    sysRegTrapTarget mPhysEn .cntpCvalEl0 true = .none ∧
    sysRegTrapTarget mTvct .cntvctEl0 false = .toEl2 ∧
    sysRegTrapTarget mTvct .cntvCtlEl0 false = .none := by
  decide +kernel


def permStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def permCntpctProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .cntpctEl0))
  mem.write32 0x2004 (encode .nop)

def permEl0CntpctState (cntkctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := permCntpctProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             cntkctlEl1 := cntkctl }
    timer := { cntpct := 0x1234 } }

theorem el0_cntpct_denied_traps_el1 :
    let r := permStep (permEl0CntpctState 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForSysRegTrap .cntpctEl0 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 ∧
    r.sys.pstate.i = true ∧
    r.sys.spsrEl1.el = .el0 := by
  native_decide

theorem el0_cntpct_enabled_reads :
    let r := permStep (permEl0CntpctState 1)
    r.cpu.pc = 0x2004 ∧
    r.sys.currentEl = .el0 ∧
    r.cpu.getReg (x 0) = 0x1234 := by
  native_decide

def permTimerWriteProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.movz (x 1) 0x55 0))
  let mem := mem.write32 0x2004 (encode (.msr .cntpCvalEl0 (x 1)))
  mem.write32 0x2008 (encode .nop)

def permEl0TimerWriteState (cntkctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := permTimerWriteProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, cntkctlEl1 := cntkctl } }

def permTimerWriteStep1 (cntkctl : UInt64) : MachineState :=
  permStep (permEl0TimerWriteState cntkctl)

theorem el0_cntp_cval_write_denied_traps_el1 :
    let r := permStep (permTimerWriteStep1 0)
    r.cpu.pc = 0x400400 ∧
    r.sys.currentEl = .el1 ∧
    r.sys.elrEl1 = 0x2008 ∧
    r.sys.esrEl1 = esrForSysRegTrap .cntpCvalEl0 true (x 1) ∧
    r.timer.cntpCval = 0 := by
  native_decide

theorem el0_cntp_cval_write_enabled :
    let r := permStep (permTimerWriteStep1 0x100)
    r.cpu.pc = 0x2008 ∧
    r.sys.currentEl = .el0 ∧
    r.timer.cntpCval = 0x55 := by
  native_decide

def permHcrProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .hcrEl2))

def permEl1HcrState : MachineState :=
  { cpu := { pc := 0x2000, mem := permHcrProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             hcrEl2 := 0x55 } }

theorem el1_hcr_access_traps_el2 :
    let r := permStep permEl1HcrState
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .hcrEl2 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 ∧
    r.sys.hcrEl2 = 0x55 := by
  native_decide

def permScrProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .scrEl3))

def permEl2ScrState : MachineState :=
  { cpu := { pc := 0x2000, mem := permScrProgram }
    sys := { currentEl := .el2, pstate := { el := .el2 },
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem el2_scr_access_traps_el3 :
    let r := permStep permEl2ScrState
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.esrEl3 = esrForSysRegTrap .scrEl3 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

def permEl1CntpctState (cnthctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := permCntpctProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             hcrEl2 := 1, cnthctlEl2 := cnthctl }
    timer := { cntpct := 0x1234 } }

theorem el1_cnthctl_counter_trap_and_allow :
    let trapped := permStep (permEl1CntpctState 0)
    let allowed := permStep (permEl1CntpctState 1)
    trapped.sys.currentEl = .el2 ∧
    trapped.cpu.pc = 0x800400 ∧
    trapped.sys.elrEl2 = 0x2004 ∧
    trapped.sys.esrEl2 = esrForSysRegTrap .cntpctEl0 false (x 0) ∧
    trapped.cpu.getReg (x 0) = 0 ∧
    allowed.cpu.pc = 0x2004 ∧
    allowed.sys.currentEl = .el1 ∧
    allowed.cpu.getReg (x 0) = 0x1234 := by
  native_decide

def permCntkctlProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .cntkctlEl1))

def permEl0CntkctlState : MachineState :=
  { cpu := { pc := 0x2000, mem := permCntkctlProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, cntkctlEl1 := 0x303 } }

theorem el0_cntkctl_itself_traps_el1 :
    let r := permStep permEl0CntkctlState
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForSysRegTrap .cntkctlEl1 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide
