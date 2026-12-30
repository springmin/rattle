-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! EL0 privilege/trap fixes for CurrentEL, SP_EL0 and DAIF:
    CurrentEL and SP_EL0 are EL1 registers, SP_EL0 accesses while
    PSTATE.SP=0 are undefined, and EL0 DAIF accesses require SCTLR_EL1.UMA. -/

theorem sysreg_el0_priv_classes :
    sysRegClass .currentEl = .el1 ∧
    sysRegClass .spEl0 = .el1 ∧
    sysRegClass .daif = .el0 ∧
    sctlrUmaBit = (1 : UInt64) <<< 9 := by
  decide +kernel

def el0PrivState (el : ExceptionLevel) (id : SysRegId) (isWrite : Bool)
    (spSel : Bool := false) (sctlr : UInt64 := 0) (hcr : UInt64 := 0)
    (x1 : UInt64 := 0) (spEl0 : UInt64 := 0) (d a i f : Bool := false) : MachineState :=
  let w := if isWrite then encode (.msr id (x 1)) else encode (.mrs (x 0) id)
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop),
             regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el,
             pstate := { el := el, spSel := spSel, d := d, a := a, i := i, f := f },
             sctlrEl1 := sctlr, hcrEl2 := hcr, spEl0 := spEl0,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def el0PrivRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem currentel_privilege_matrix :
    let el0 := el0PrivRun (el0PrivState .el0 .currentEl false)
    let el1 := el0PrivRun (el0PrivState .el1 .currentEl false)
    let el2 := el0PrivRun (el0PrivState .el2 .currentEl false)
    let el3 := el0PrivRun (el0PrivState .el3 .currentEl false)
    el0.sys.currentEl = .el1 ∧ el0.cpu.pc = 0x400400 ∧
    el0.sys.elrEl1 = 0x2004 ∧
    el0.sys.esrEl1 = esrForSysRegTrap .currentEl false (x 0) ∧
    el0.cpu.getReg (x 0) = 0 ∧
    el1.sys.currentEl = .el1 ∧ el1.cpu.pc = 0x2004 ∧
    el1.cpu.getReg (x 0) = 4 ∧
    el2.sys.currentEl = .el2 ∧ el2.cpu.pc = 0x2004 ∧
    el2.cpu.getReg (x 0) = 8 ∧
    el3.sys.currentEl = .el3 ∧ el3.cpu.pc = 0x2004 ∧
    el3.cpu.getReg (x 0) = 12 := by
  native_decide

theorem sp_el0_access_matrix :
    -- EL1 with PSTATE.SP=1 permits SP_EL0 read/write.
    let rdOk := el0PrivRun
      (el0PrivState .el1 .spEl0 false (spSel := true) (spEl0 := 0xCAFE))
    let wrOk := el0PrivRun
      (el0PrivState .el1 .spEl0 true (spSel := true) (x1 := 0x1234))
    -- EL1/EL2 with PSTATE.SP=0 raise undefined-instruction at current EL.
    let el1Undef := el0PrivRun
      (el0PrivState .el1 .spEl0 false (spSel := false) (spEl0 := 0xCAFE))
    let el2Undef := el0PrivRun
      (el0PrivState .el2 .spEl0 false (spSel := false) (spEl0 := 0xCAFE))
    -- EL0 always denies SP_EL0: SP=0 is undefined, SP=1 traps to EL1.
    let el0Undef := el0PrivRun
      (el0PrivState .el0 .spEl0 false (spSel := false) (spEl0 := 0xCAFE))
    let el0Trap := el0PrivRun
      (el0PrivState .el0 .spEl0 false (spSel := true) (spEl0 := 0xCAFE))
    let el0WrUndef := el0PrivRun
      (el0PrivState .el0 .spEl0 true (spSel := true) (x1 := 0x1234)
        (spEl0 := 0xCAFE))
    rdOk.sys.currentEl = .el1 ∧ rdOk.cpu.pc = 0x2004 ∧
    rdOk.cpu.getReg (x 0) = 0xCAFE ∧
    wrOk.sys.currentEl = .el1 ∧ wrOk.cpu.pc = 0x2004 ∧
    wrOk.sys.spEl0 = 0x1234 ∧
    el1Undef.sys.currentEl = .el1 ∧ el1Undef.cpu.pc = 0x400000 ∧
    el1Undef.sys.elrEl1 = 0x2004 ∧
    el1Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    el1Undef.sys.spEl0 = 0xCAFE ∧
    el2Undef.sys.currentEl = .el2 ∧ el2Undef.cpu.pc = 0x800000 ∧
    el2Undef.sys.elrEl2 = 0x2004 ∧
    el2Undef.sys.esrEl2 = esrForUndefinedInstruction ∧
    el0Undef.sys.currentEl = .el1 ∧ el0Undef.cpu.pc = 0x400400 ∧
    el0Undef.sys.elrEl1 = 0x2004 ∧
    el0Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0Undef.sys.spEl0 = 0xCAFE ∧
    el0Trap.sys.currentEl = .el1 ∧ el0Trap.cpu.pc = 0x400400 ∧
    el0Trap.sys.elrEl1 = 0x2004 ∧
    el0Trap.sys.esrEl1 = esrForSysRegTrap .spEl0 false (x 0) ∧
    el0Trap.sys.spEl0 = 0xCAFE ∧
    el0WrUndef.sys.currentEl = .el1 ∧ el0WrUndef.cpu.pc = 0x400400 ∧
    el0WrUndef.sys.esrEl1 = esrForSysRegTrap .spEl0 true (x 1) ∧
    el0WrUndef.sys.spEl0 = 0xCAFE := by
  native_decide

theorem daif_uma_access_matrix :
    -- EL0 without UMA traps both reads and writes to EL1.
    let el0RdTrap := el0PrivRun
      (el0PrivState .el0 .daif false (sctlr := 0) (d := true))
    let el0WrTrap := el0PrivRun
      (el0PrivState .el0 .daif true (sctlr := 0) (x1 := 0x3C0))
    -- EL0 with UMA reads and writes PSTATE.DAIF.
    let el0RdOk := el0PrivRun
      (el0PrivState .el0 .daif false (sctlr := sctlrUmaBit)
        (d := true) (i := true))
    let el0WrOk := el0PrivRun
      (el0PrivState .el0 .daif true (sctlr := sctlrUmaBit) (x1 := 0x3C0))
    -- EL1 is unaffected by UMA.
    let el1Rd := el0PrivRun
      (el0PrivState .el1 .daif false (sctlr := 0) (d := true) (f := true))
    let el1Wr := el0PrivRun
      (el0PrivState .el1 .daif true (sctlr := 0) (x1 := 0x100))
    -- TGE routes the EL0 UMA trap to EL2.
    let el0TgeTrap := el0PrivRun
      (el0PrivState .el0 .daif false (sctlr := 0) (hcr := hcrTgeBit))
    el0RdTrap.sys.currentEl = .el1 ∧ el0RdTrap.cpu.pc = 0x400400 ∧
    el0RdTrap.sys.elrEl1 = 0x2004 ∧
    el0RdTrap.sys.esrEl1 = esrForSysRegTrap .daif false (x 0) ∧
    el0RdTrap.cpu.getReg (x 0) = 0 ∧
    el0WrTrap.sys.currentEl = .el1 ∧ el0WrTrap.cpu.pc = 0x400400 ∧
    el0WrTrap.sys.esrEl1 = esrForSysRegTrap .daif true (x 1) ∧
    el0WrTrap.sys.pstate.d = true ∧ el0WrTrap.sys.pstate.i = true ∧
    el0RdOk.sys.currentEl = .el0 ∧ el0RdOk.cpu.pc = 0x2004 ∧
    el0RdOk.cpu.getReg (x 0) = 0x280 ∧
    el0WrOk.sys.currentEl = .el0 ∧ el0WrOk.cpu.pc = 0x2004 ∧
    el0WrOk.sys.pstate.d = true ∧ el0WrOk.sys.pstate.a = true ∧
    el0WrOk.sys.pstate.i = true ∧ el0WrOk.sys.pstate.f = true ∧
    el1Rd.sys.currentEl = .el1 ∧ el1Rd.cpu.pc = 0x2004 ∧
    el1Rd.cpu.getReg (x 0) = 0x240 ∧
    el1Wr.sys.currentEl = .el1 ∧ el1Wr.cpu.pc = 0x2004 ∧
    el1Wr.sys.pstate.a = true ∧ el1Wr.sys.pstate.d = false ∧
    el0TgeTrap.sys.currentEl = .el2 ∧ el0TgeTrap.cpu.pc = 0x800400 ∧
    el0TgeTrap.sys.elrEl2 = 0x2004 ∧
    el0TgeTrap.sys.esrEl2 = esrForSysRegTrap .daif false (x 0) := by
  native_decide
