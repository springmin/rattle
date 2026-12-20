-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SCR_EL3.TWI/TWE and SCTLR_EL1.nTWI/nTWE WFI/WFE trap matrix. -/

theorem scr_wait_bits :
    scrTwiBit = 0x1000 ∧ scrTweBit = 0x2000 ∧
    sctlrNtwiBit = 0x10000 ∧ sctlrNtweBit = 0x40000 := by
  decide +kernel

def waitMatrixState (el : ExceptionLevel) (hcr scr sctlr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             scrEl3 := scr, sctlrEl1 := sctlr } }

theorem wait_trap_target_matrix :
    let el1 := waitMatrixState .el1 0 0 0
    let scrTwi := waitMatrixState .el1 0 scrTwiBit 0
    let scrTwe := waitMatrixState .el1 0 scrTweBit 0
    let hcrAndScr := waitMatrixState .el1 hcrTwiBit scrTwiBit 0
    let el2 := waitMatrixState .el2 0 scrTwiBit 0
    let el3 := waitMatrixState .el3 0 scrTwiBit 0
    let el0Default := waitMatrixState .el0 0 scrTwiBit 0
    let el0Allowed := waitMatrixState .el0 0 (scrTwiBit ||| scrTweBit)
      (sctlrNtwiBit ||| sctlrNtweBit)
    let el0Hcr := waitMatrixState .el0 (hcrTwiBit ||| hcrTweBit)
      (scrTwiBit ||| scrTweBit) (sctlrNtwiBit ||| sctlrNtweBit)
    let el0Free := waitMatrixState .el0 0 0 (sctlrNtwiBit ||| sctlrNtweBit)
    waitTrapTarget el1 false = .none ∧
    waitTrapTarget scrTwi false = .toEl3 ∧
    waitTrapTarget scrTwi true = .none ∧
    waitTrapTarget scrTwe true = .toEl3 ∧
    waitTrapTarget scrTwe false = .none ∧
    waitTrapTarget hcrAndScr false = .toEl2 ∧
    waitTrapTarget hcrAndScr true = .none ∧
    waitTrapTarget el2 false = .toEl3 ∧
    waitTrapTarget el3 false = .none ∧
    waitTrapTarget el0Default false = .toEl1 ∧
    waitTrapTarget el0Default true = .toEl1 ∧
    waitTrapTarget el0Allowed false = .toEl3 ∧
    waitTrapTarget el0Allowed true = .toEl3 ∧
    waitTrapTarget el0Hcr false = .toEl2 ∧
    waitTrapTarget el0Hcr true = .toEl2 ∧
    waitTrapTarget el0Free false = .none ∧
    waitTrapTarget el0Free true = .none := by
  decide +kernel

def scrWaitStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def scrWfiProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.hint 3))))
  mem.write32 0x2004 (encode .nop)

def scrWfeProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.hint 2))))
  mem.write32 0x2004 (encode .nop)

def scrWaitExecState (el : ExceptionLevel) (hcr scr sctlr : UInt64)
    (mem : Memory) : MachineState :=
  { cpu := { pc := 0x2000, mem := mem }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             scrEl3 := scr, sctlrEl1 := sctlr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem scr_twi_wfi_traps_el3 :
    let r := scrWaitStep (scrWaitExecState .el1 0 scrTwiBit 0 scrWfiProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.esrEl3 = esrForWaitTrap ∧
    r.sys.spsrEl3.el = .el1 ∧
    r.sys.pstate.i = true ∧ r.sys.pstate.a = true ∧
    r.sys.pstate.d = true ∧ r.sys.pstate.f = true ∧
    r.sys.security = .secure := by
  native_decide

theorem scr_twe_wfe_traps_el3 :
    let r := scrWaitStep (scrWaitExecState .el1 0 scrTweBit 0 scrWfeProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.esrEl3 = esrForWaitTrap ∧
    r.sys.spsrEl3.el = .el1 := by
  native_decide

theorem hcr_wait_trap_precedes_scr_el3 :
    let r := scrWaitStep (scrWaitExecState .el1 hcrTwiBit scrTwiBit 0 scrWfiProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForWaitTrap ∧
    r.sys.spsrEl2.el = .el1 := by
  native_decide

theorem scr_twi_only_wfi_not_wfe :
    let r := scrWaitStep (scrWaitExecState .el1 0 scrTwiBit 0 scrWfeProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem scr_twi_el2_wfi_traps_el3 :
    let r := scrWaitStep (scrWaitExecState .el2 0 scrTwiBit 0 scrWfiProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.spsrEl3.el = .el2 ∧
    r.sys.esrEl3 = esrForWaitTrap := by
  native_decide

theorem scr_twi_el3_wfi_no_trap :
    let r := scrWaitStep (scrWaitExecState .el3 0 scrTwiBit 0 scrWfiProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem sctlr_trap_el0_wfi_traps_el1 :
    let r := scrWaitStep (scrWaitExecState .el0 0 scrTwiBit 0 scrWfiProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForWaitTrap ∧
    r.sys.spsrEl1.el = .el0 := by
  native_decide

theorem scr_twi_el0_with_ntwi_traps_el3 :
    let r := scrWaitStep (scrWaitExecState .el0 0 scrTwiBit sctlrNtwiBit scrWfiProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.spsrEl3.el = .el0 ∧
    r.sys.esrEl3 = esrForWaitTrap := by
  native_decide

theorem hcr_wait_el0_with_ntwi_traps_el2 :
    let r := scrWaitStep
      (scrWaitExecState .el0 hcrTwiBit scrTwiBit sctlrNtwiBit scrWfiProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.spsrEl2.el = .el0 ∧
    r.sys.esrEl2 = esrForWaitTrap := by
  native_decide

theorem el0_with_ntwi_no_trap_is_noop :
    let r := scrWaitStep (scrWaitExecState .el0 0 0 sctlrNtwiBit scrWfiProgram)
    r.sys.currentEl = .el0 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem scr_twe_el0_wfe_respects_ntwe :
    let r := scrWaitStep
      (scrWaitExecState .el0 0 scrTweBit sctlrNtweBit scrWfeProgram)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.spsrEl3.el = .el0 := by
  native_decide

theorem sctlr_ntwe_set_wfe_no_trap :
    let r := scrWaitStep
      (scrWaitExecState .el0 0 0 (sctlrNtwiBit ||| sctlrNtweBit) scrWfeProgram)
    r.sys.currentEl = .el0 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem sctlr_ntwe_cleared_wfe_traps_el1 :
    let r := scrWaitStep
      (scrWaitExecState .el0 0 0 sctlrNtwiBit scrWfeProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 := by
  native_decide
