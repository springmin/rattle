-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! TPIDR2_EL0 (FEAT_SME thread identifier 2): MRS/MSR encodings, EL0
    read/write state and HFGRTR/HFGWTR.nTPIDR2_EL0 bit 55 fine-grained
    traps to EL2 with SCR_EL3.FGTEn. -/

theorem tpidr2_encodings :
    encode (.mrs (x 0) .tpidr2El0) = 0xD53BD0A0 ∧
    encode (.msr .tpidr2El0 (x 1)) = 0xD51BD0A1 ∧
    decode? 0xD53BD0A0 = some (.mrs (x 0) .tpidr2El0) ∧
    decode? 0xD51BD0A1 = some (.msr .tpidr2El0 (x 1)) ∧
    decode? (encode (.mrs (x 7) .tpidr2El0)) =
      some (.mrs (x 7) .tpidr2El0) ∧
    decode? (encode (.msr .tpidr2El0 (x 8))) =
      some (.msr .tpidr2El0 (x 8)) ∧
    sysRegClass .tpidr2El0 = .el0 := by
  decide +kernel

def tp2RawState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (sctlr1 sctlr2 scr hcr hfgrtr hfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2,
             scrEl3 := scr, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tp2State (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr hcr hfgrtr hfgwtr : UInt64 := 0) : MachineState :=
  tp2RawState el w x1 sctlrEntp2Bit sctlrEntp2Bit
    (scr ||| scrEntp2Bit) hcr hfgrtr hfgwtr

def tp2Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def tp2Bit55 : UInt64 := (1 : UInt64) <<< 55

theorem tpidr2_el0_read_write :
    let w0 := tp2Run (tp2State .el0 (encode (.msr .tpidr2El0 (x 1)))
      0x1122334455667788)
    -- Perform write then read using a two-instruction program.
    let prog := (Memory.zero.write32 0x2000
        (encode (.msr .tpidr2El0 (x 1)))).write32 0x2004
        (encode (.mrs (x 0) .tpidr2El0))
    let base := tp2State .el0 0 0x1122334455667788
    let s0 := { base with cpu := { base.cpu with mem := prog } }
    let s1 := tp2Run s0
    let s2 := tp2Run s1
    w0.sys.fgt2.tpidr2El0 = 0x1122334455667788 ∧
    w0.cpu.pc = 0x2004 ∧
    s1.sys.fgt2.tpidr2El0 = 0x1122334455667788 ∧
    s2.cpu.getReg (x 0) = 0x1122334455667788 ∧
    s2.cpu.pc = 0x2008 ∧
    s2.sys.currentEl = .el0 ∧
    readSysReg w0 .tpidr2El0 = 0x1122334455667788
  := by
  native_decide

theorem tpidr2_fgt_traps :
    let rd := encode (.mrs (x 0) .tpidr2El0)
    let wr := encode (.msr .tpidr2El0 (x 1))
    let el1ReadTrap := tp2Run (tp2State .el1 rd 0 scrFgtenBit 0 tp2Bit55 0)
    let el1WriteTrap := tp2Run (tp2State .el1 wr 0x55 scrFgtenBit 0 0 tp2Bit55)
    let el0ReadTrap := tp2Run (tp2State .el0 rd 0 scrFgtenBit 0 tp2Bit55 0)
    let el1ReadAllowed := tp2Run (tp2State .el1 rd 0 scrFgtenBit 0 0 0)
    let el1WriteAllowed := tp2Run (tp2State .el1 wr 0x77 scrFgtenBit 0 0 0)
    el1ReadTrap.sys.currentEl = .el2 ∧
    el1ReadTrap.cpu.pc = 0x800400 ∧
    el1ReadTrap.sys.esrEl2 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    el1WriteTrap.sys.currentEl = .el2 ∧
    el1WriteTrap.cpu.pc = 0x800400 ∧
    el1WriteTrap.sys.esrEl2 = esrForSysRegTrap .tpidr2El0 true (x 1) ∧
    el1WriteTrap.sys.fgt2.tpidr2El0 = 0 ∧
    el0ReadTrap.sys.currentEl = .el2 ∧
    el0ReadTrap.cpu.pc = 0x800400 ∧
    el0ReadTrap.sys.esrEl2 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    el1ReadAllowed.sys.currentEl = .el1 ∧
    el1ReadAllowed.cpu.pc = 0x2004 ∧
    el1WriteAllowed.sys.currentEl = .el1 ∧
    el1WriteAllowed.cpu.pc = 0x2004 ∧
    el1WriteAllowed.sys.fgt2.tpidr2El0 = 0x77 := by
  native_decide

theorem tpidr2_fgt_target_matrix :
    sysRegTrapTarget (tp2State .el1 0 0 scrFgtenBit 0 tp2Bit55 0)
      .tpidr2El0 false = .toEl2 ∧
    sysRegTrapTarget (tp2State .el1 0 0 scrFgtenBit 0 0 tp2Bit55)
      .tpidr2El0 true = .toEl2 ∧
    sysRegTrapTarget (tp2State .el1 0 0 scrFgtenBit 0 0 0)
      .tpidr2El0 false = .none ∧
    sysRegTrapTarget (tp2State .el1 0 0 0 0 tp2Bit55 tp2Bit55)
      .tpidr2El0 false = .none := by
  decide +kernel

theorem tpidr2_entp2_traps :
    let rd := encode (.mrs (x 0) .tpidr2El0)
    let wr := encode (.msr .tpidr2El0 (x 1))
    let el1ScrTrap := tp2Run (tp2RawState .el1 rd 0 sctlrEntp2Bit
      sctlrEntp2Bit 0 0 0 0)
    let el2ScrTrap := tp2Run (tp2RawState .el2 wr 0x99 sctlrEntp2Bit
      sctlrEntp2Bit 0 0 0 0)
    let el0SctlrTrap := tp2Run (tp2RawState .el0 rd 0 0 sctlrEntp2Bit
      scrEntp2Bit 0 0 0)
    let el0TgeTrap := tp2Run (tp2RawState .el0 rd 0 0 sctlrEntp2Bit
      scrEntp2Bit hcrTgeBit 0 0)
    let hostTrap := tp2Run (tp2RawState .el0 rd 0 sctlrEntp2Bit 0
      scrEntp2Bit (hcrE2hBit ||| hcrTgeBit) 0 0)
    let hostAllowed := tp2Run (tp2RawState .el0 rd 0 sctlrEntp2Bit
      sctlrEntp2Bit scrEntp2Bit (hcrE2hBit ||| hcrTgeBit) 0 0)
    el1ScrTrap.sys.currentEl = .el3 ∧
    el1ScrTrap.cpu.pc = 0x600400 ∧
    el1ScrTrap.sys.esrEl3 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    el2ScrTrap.sys.currentEl = .el3 ∧
    el2ScrTrap.cpu.pc = 0x600400 ∧
    el2ScrTrap.sys.esrEl3 = esrForSysRegTrap .tpidr2El0 true (x 1) ∧
    el0SctlrTrap.sys.currentEl = .el1 ∧
    el0SctlrTrap.cpu.pc = 0x400400 ∧
    el0SctlrTrap.sys.esrEl1 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    el0TgeTrap.sys.currentEl = .el2 ∧
    el0TgeTrap.cpu.pc = 0x800400 ∧
    el0TgeTrap.sys.esrEl2 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    hostTrap.sys.currentEl = .el2 ∧
    hostTrap.cpu.pc = 0x800400 ∧
    hostTrap.sys.esrEl2 = esrForSysRegTrap .tpidr2El0 false (x 0) ∧
    hostAllowed.sys.currentEl = .el0 ∧
    hostAllowed.cpu.pc = 0x2004 := by
  native_decide

theorem tpidr2_entp2_target_matrix :
    sysRegTrapTarget (tp2RawState .el2 0) .tpidr2El0 false = .toEl3 ∧
    sysRegTrapTarget (tp2RawState .el1 0 0 sctlrEntp2Bit
      sctlrEntp2Bit scrEntp2Bit) .tpidr2El0 false = .none ∧
    sysRegTrapTarget (tp2RawState .el0 0 0 0 sctlrEntp2Bit
      scrEntp2Bit) .tpidr2El0 false = .toEl1 ∧
    sysRegTrapTarget (tp2RawState .el0 0 0 0 sctlrEntp2Bit
      scrEntp2Bit hcrTgeBit) .tpidr2El0 false = .toEl2 ∧
    sysRegTrapTarget (tp2RawState .el0 0 0 sctlrEntp2Bit 0
      scrEntp2Bit (hcrE2hBit ||| hcrTgeBit)) .tpidr2El0 false = .toEl2 ∧
    sysRegTrapTarget (tp2RawState .el0 0 0 sctlrEntp2Bit
      sctlrEntp2Bit scrEntp2Bit (hcrE2hBit ||| hcrTgeBit))
      .tpidr2El0 false = .none := by
  decide +kernel
