-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Debug ROM, authentication and CLAIM tag registers: MDRAR_EL1 with
    TDRA/TDE/TDA traps, DBGAUTHSTATUS_EL1, DBGCLAIMSET_EL1/DBGCLAIMCLR_EL1
    W1S/W1C claim tag state, and HFGRTR/HFGWTR bits 5/6. -/

theorem debug_rom_auth_claim_encodings :
    encode (.mrs (x 0) .mdrarEl1) = 0xD5301000 ∧
    encode (.msr .mdrarEl1 (x 1)) = 0xD5101001 ∧
    encode (.mrs (x 0) .dbgclaimsetEl1) = 0xD53078C0 ∧
    encode (.msr .dbgclaimsetEl1 (x 1)) = 0xD51078C1 ∧
    encode (.mrs (x 0) .dbgclaimclrEl1) = 0xD53079C0 ∧
    encode (.msr .dbgclaimclrEl1 (x 1)) = 0xD51079C1 ∧
    encode (.mrs (x 0) .dbgauthstatusEl1) = 0xD5307EC0 ∧
    encode (.msr .dbgauthstatusEl1 (x 1)) = 0xD5107EC1 ∧
    decode? 0xD5301000 = some (.mrs (x 0) .mdrarEl1) ∧
    decode? 0xD5101001 = some (.msr .mdrarEl1 (x 1)) ∧
    decode? 0xD53078C0 = some (.mrs (x 0) .dbgclaimsetEl1) ∧
    decode? 0xD51078C1 = some (.msr .dbgclaimsetEl1 (x 1)) ∧
    decode? 0xD53079C0 = some (.mrs (x 0) .dbgclaimclrEl1) ∧
    decode? 0xD51079C1 = some (.msr .dbgclaimclrEl1 (x 1)) ∧
    decode? 0xD5307EC0 = some (.mrs (x 0) .dbgauthstatusEl1) ∧
    decode? 0xD5107EC1 = some (.msr .dbgauthstatusEl1 (x 1)) ∧
    sysRegClass .mdrarEl1 = .el1 ∧
    sysRegClass .dbgclaimsetEl1 = .el1 ∧
    sysRegClass .dbgclaimclrEl1 = .el1 ∧
    sysRegClass .dbgauthstatusEl1 = .el1 ∧
    dbgClaimMask = 0xFF ∧
    dbgAuthStatusValue = 0xFF ∧
    isGeneralDebugReg .mdrarEl1 = false ∧
    isGeneralDebugReg .dbgclaimsetEl1 = true ∧
    isGeneralDebugReg .dbgclaimclrEl1 = true ∧
    isGeneralDebugReg .dbgauthstatusEl1 = true ∧
    fgtDebugReadBit? .mdrarEl1 = none ∧
    fgtDebugReadBit? .dbgclaimsetEl1 = some 5 ∧
    fgtDebugReadBit? .dbgclaimclrEl1 = some 5 ∧
    fgtDebugReadBit? .dbgauthstatusEl1 = some 6 ∧
    fgtDebugWriteBit? .mdrarEl1 = none ∧
    fgtDebugWriteBit? .dbgclaimsetEl1 = some 5 ∧
    fgtDebugWriteBit? .dbgclaimclrEl1 = some 5 ∧
    fgtDebugWriteBit? .dbgauthstatusEl1 = none := by
  decide +kernel

def romClaimState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (mdcr2 : UInt64 := 31) (mdcr3 : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (mdrar claim : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             debug := { bvr := List.replicate dbgNumSlots 0,
                        bcr := List.replicate dbgNumSlots 0,
                        wvr := List.replicate dbgNumSlots 0,
                        wcr := List.replicate dbgNumSlots 0,
                        mdrarEl1 := mdrar, dbgClaimEl1 := claim },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def romClaimRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem debug_rom_auth_claim_semantics :
    let m0 := romClaimState .el3 0
    let mSet := writeSysReg m0 .dbgclaimsetEl1 0x5
    let mSet2 := writeSysReg mSet .dbgclaimsetEl1 0xFA
    let mClr := writeSysReg mSet2 .dbgclaimclrEl1 0x0F
    let mHigh := writeSysReg mClr .dbgclaimsetEl1 0x100
    let mHighClr := writeSysReg mHigh .dbgclaimclrEl1 0x100
    let mAuthWr := writeSysReg m0 .dbgauthstatusEl1 0x1234
    let mMdrar := writeSysReg m0 .mdrarEl1 0x123456789ABC
    let mSeeded := romClaimState .el1 0 (mdrar := 0x123456789ABC0003)
      (claim := 0x5A)
    readSysReg m0 .dbgauthstatusEl1 = 0xFF ∧
    readSysReg m0 .dbgclaimsetEl1 = 0xFF ∧
    readSysReg m0 .dbgclaimclrEl1 = 0 ∧
    readSysReg mSet .dbgclaimclrEl1 = 0x5 ∧
    readSysReg mSet2 .dbgclaimclrEl1 = 0xFF ∧
    readSysReg mClr .dbgclaimclrEl1 = 0xF0 ∧
    readSysReg mHigh .dbgclaimclrEl1 = 0xF0 ∧
    readSysReg mHighClr .dbgclaimclrEl1 = 0xF0 ∧
    mSet.sys.debug.dbgClaimEl1 = 0x5 ∧
    readSysReg mAuthWr .dbgauthstatusEl1 = 0xFF ∧
    readSysReg mMdrar .mdrarEl1 = 0 ∧
    readSysReg mSeeded .mdrarEl1 = 0x123456789ABC0003 ∧
    readSysReg mSeeded .dbgclaimclrEl1 = 0x5A := by
  native_decide

theorem debug_rom_auth_claim_traps :
    let rdMdrar := encode (.mrs (x 0) .mdrarEl1)
    let rdAuth := encode (.mrs (x 0) .dbgauthstatusEl1)
    let rdSet := encode (.mrs (x 0) .dbgclaimsetEl1)
    let wrSet := encode (.msr .dbgclaimsetEl1 (x 1))
    let rdClr := encode (.mrs (x 0) .dbgclaimclrEl1)
    let wrClr := encode (.msr .dbgclaimclrEl1 (x 1))
    let rMdrarTdra := romClaimRun
      (romClaimState .el1 rdMdrar (mdcr2 := 31 ||| mdcrTdraBit))
    let rMdrarTdaOk := romClaimRun
      (romClaimState .el1 rdMdrar (mdcr2 := 31 ||| mdcrTdaBit))
    let rMdrarTde := romClaimRun
      (romClaimState .el1 rdMdrar (mdcr2 := 31 ||| mdcrTdeBit))
    let rMdrarEl2El3 := romClaimRun
      (romClaimState .el2 rdMdrar (mdcr3 := mdcrTdaBit))
    let rMdrarEl1El3 := romClaimRun
      (romClaimState .el1 rdMdrar (mdcr3 := mdcrTdaBit))
    let rMdrarPriEl2 := romClaimRun
      (romClaimState .el1 rdMdrar (mdcr2 := 31 ||| mdcrTdraBit)
        (mdcr3 := mdcrTdaBit))
    let rMdrarAllowed := romClaimRun (romClaimState .el3 rdMdrar)
    let rAuthTda := romClaimRun
      (romClaimState .el1 rdAuth (mdcr2 := 31 ||| mdcrTdaBit))
    let fgtOn := scrFgtenBit
    let rAuthFgt := romClaimRun
      (romClaimState .el1 rdAuth (scr := fgtOn)
        (hdfgrtr := (1 : UInt64) <<< 6))
    let rAuthFgtOff := romClaimRun
      (romClaimState .el1 rdAuth (hdfgrtr := (1 : UInt64) <<< 6))
    let rAuthAllowed := romClaimRun (romClaimState .el1 rdAuth)
    let rSetFgt := romClaimRun
      (romClaimState .el1 wrSet 5 (scr := fgtOn)
        (hdfgwtr := (1 : UInt64) <<< 5))
    let rClrFgtRead := romClaimRun
      (romClaimState .el1 rdClr (scr := fgtOn) (claim := 0xF0)
        (hdfgrtr := (1 : UInt64) <<< 5))
    let rSetEl3Tda := romClaimRun
      (romClaimState .el1 wrSet 5 (mdcr3 := mdcrTdaBit))
    let rSetOk := romClaimRun (romClaimState .el1 wrSet 5)
    let rClrOk := romClaimRun
      (romClaimState .el1 wrClr 0xF0 (claim := 0xF0))
    rMdrarTdra.sys.currentEl = .el2 ∧
    rMdrarTdra.cpu.pc = 0x800400 ∧
    rMdrarTdra.sys.esrEl2 = esrForSysRegTrap .mdrarEl1 false (x 0) ∧
    rMdrarTdaOk.sys.currentEl = .el1 ∧
    rMdrarTdaOk.cpu.pc = 0x2004 ∧
    rMdrarTdaOk.cpu.getReg (x 0) = 0 ∧
    rMdrarTde.sys.currentEl = .el2 ∧
    rMdrarTde.cpu.pc = 0x800400 ∧
    rMdrarEl2El3.sys.currentEl = .el3 ∧
    rMdrarEl2El3.cpu.pc = 0x600400 ∧
    rMdrarEl2El3.sys.esrEl3 = esrForSysRegTrap .mdrarEl1 false (x 0) ∧
    rMdrarEl1El3.sys.currentEl = .el3 ∧
    rMdrarPriEl2.sys.currentEl = .el2 ∧
    rMdrarPriEl2.cpu.pc = 0x800400 ∧
    rMdrarAllowed.sys.currentEl = .el3 ∧
    rMdrarAllowed.cpu.pc = 0x2004 ∧
    rMdrarAllowed.cpu.getReg (x 0) = 0 ∧
    rAuthTda.sys.currentEl = .el2 ∧
    rAuthTda.cpu.pc = 0x800400 ∧
    rAuthTda.sys.esrEl2 = esrForSysRegTrap .dbgauthstatusEl1 false (x 0) ∧
    rAuthFgt.sys.currentEl = .el2 ∧
    rAuthFgt.cpu.pc = 0x800400 ∧
    rAuthFgt.sys.esrEl2 = esrForSysRegTrap .dbgauthstatusEl1 false (x 0) ∧
    rAuthFgtOff.sys.currentEl = .el1 ∧
    rAuthFgtOff.cpu.pc = 0x2004 ∧
    rAuthFgtOff.cpu.getReg (x 0) = 0xFF ∧
    rAuthAllowed.sys.currentEl = .el1 ∧
    rAuthAllowed.cpu.pc = 0x2004 ∧
    rAuthAllowed.cpu.getReg (x 0) = 0xFF ∧
    rSetFgt.sys.currentEl = .el2 ∧
    rSetFgt.cpu.pc = 0x800400 ∧
    rSetFgt.sys.esrEl2 = esrForSysRegTrap .dbgclaimsetEl1 true (x 1) ∧
    rSetFgt.sys.debug.dbgClaimEl1 = 0 ∧
    rClrFgtRead.sys.currentEl = .el2 ∧
    rClrFgtRead.cpu.pc = 0x800400 ∧
    rClrFgtRead.sys.esrEl2 = esrForSysRegTrap .dbgclaimclrEl1 false (x 0) ∧
    rSetEl3Tda.sys.currentEl = .el3 ∧
    rSetEl3Tda.cpu.pc = 0x600400 ∧
    rSetEl3Tda.sys.esrEl3 = esrForSysRegTrap .dbgclaimsetEl1 true (x 1) ∧
    rSetEl3Tda.sys.debug.dbgClaimEl1 = 0 ∧
    rSetOk.sys.currentEl = .el1 ∧
    rSetOk.cpu.pc = 0x2004 ∧
    rSetOk.sys.debug.dbgClaimEl1 = 5 ∧
    rClrOk.sys.currentEl = .el1 ∧
    rClrOk.cpu.pc = 0x2004 ∧
    rClrOk.sys.debug.dbgClaimEl1 = 0 := by
  native_decide
