-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SPMU fixed register subset: SPMCR_EL0, SPMSELR_EL0,
    SPMACCESSR_EL1/EL2/EL3, SPMSCR_EL1, SPMROOTCR_EL3,
    SPMCNTEN/OVS/INTEN SET/CLR regs, SPMCFGR/SPMIIDR/SPMDEVARCH/SPMDEVAFF
    read-only identification regs, ID_AA64DFR1_EL1 SPMU reporting,
    MDSCR_EL1.EnSPM / MDCR_EL2.EnSPM / MDCR_EL3.EnPM2 / FGT2 traps,
    SPMACCESSR per-PMU trapping, NV2 SPMACCESSR_EL1 redirection at
    0x8E8, and SPMROOTCR_EL3 FGWTE3 write trap at bit 17. -/

def spmState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0)
    (mdcr2 : UInt64 := mdcrEl2EnSpmBit)
    (mdcr3 : UInt64 := mdcrEl3EnPm2Bit)
    (mdscr : UInt64 := dbgMdscrEnSpmBit)
    (selr : UInt64 := 0) (acc1 : UInt64 := 3)
    (acc2 : UInt64 := 3) (acc3 : UInt64 := 3)
    (hdfgrtr2 : UInt64 := 0x1DFFFFF) (hdfgwtr2 : UInt64 := 0x1F9FFBF)
    (security : SecurityState := .secure)
    (vncr : UInt64 := 0) (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             mdscrEl1 := mdscr, hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             security := security, vncrEl2 := vncr,
             fgt2 := { spmu := { spmselrEl0 := selr,
                                 spmaccessrEl1 := acc1,
                                 spmaccessrEl2 := acc2,
                                 spmaccessrEl3 := acc3 } },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def spmRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def spmEncodingSamples : List (SysRegId × UInt32) :=
  [ (.spmaccessrEl1, 0xD5309D60), (.spmaccessrEl2, 0xD5349D60)
  , (.spmaccessrEl3, 0xD5369D60), (.spmiidrEl1, 0xD5309D80)
  , (.spmdevarchEl1, 0xD5309DA0), (.spmdevaffEl1, 0xD5309DC0)
  , (.spmcfgrEl1, 0xD5309DE0), (.spmintensetEl1, 0xD5309E20)
  , (.spmintenclrEl1, 0xD5309E40), (.spmcrEl0, 0xD5339C00)
  , (.spmcntensetEl0, 0xD5339C20), (.spmcntenclrEl0, 0xD5339C40)
  , (.spmovsclrEl0, 0xD5339C60), (.spmselrEl0, 0xD5339CA0)
  , (.spmovssetEl0, 0xD5339E60), (.spmscrEl1, 0xD5379EE0)
  , (.spmrootcrEl3, 0xD5369EE0), (.idAa64Dfr1El1, 0xD5380520) ]

def spmWithCounters (m : MachineState) : MachineState :=
  spmSetCounterValue (spmSetCounterValue (spmSetCounterValue
    (spmSetCounterValue m 0 0x11) 1 0x22) 2 0x33) 3 0x44

def spmPrep (m : MachineState) (w : UInt32) (x1 : UInt64 := 0) : MachineState :=
  { m with cpu := { m.cpu with
      pc := 0x2000
      regs := m.cpu.regs.set (x 1) x1
      mem := (m.cpu.mem.write32 0x2000 w).write32 0x2004 (encode .nop) } }

theorem spmu_constants_encodings_and_id :
    spmEncodingSamples.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (decode? (encode (.mrs (x 5) p.1)) = some (.mrs (x 5) p.1))) =
      true ∧
    encode (.msr .spmcrEl0 (x 1)) = 0xD5139C01 ∧
    encode (.mrs (x 0) .spmzrEl0) = 0xD5339C80 ∧
    encode (.msr .spmzrEl0 (x 1)) = 0xD5139C81 ∧
    encode (.mrs (x 0) (.spmSpec .evcntr 0)) = 0xD533E000 ∧
    encode (.msr (.spmSpec .evcntr 0) (x 1)) = 0xD513E001 ∧
    encode (.mrs (x 0) (.spmSpec .evcntr 5)) = 0xD533E0A0 ∧
    encode (.mrs (x 0) (.spmSpec .evtyper 5)) = 0xD533E2A0 ∧
    encode (.mrs (x 0) (.spmSpec .evfiltr 15)) = 0xD533E5E0 ∧
    encode (.mrs (x 0) (.spmSpec .evfilt2r 9)) = 0xD533E720 ∧
    encode (.mrs (x 0) (.spmSpec .cgcr 1)) = 0xD5309D20 ∧
    decode? 0xD5339C80 = some (.mrs (x 0) .spmzrEl0) ∧
    decode? 0xD533E000 = some (.mrs (x 0) (.spmSpec .evcntr 0)) ∧
    decode? 0xD533E0A0 = some (.mrs (x 0) (.spmSpec .evcntr 5)) ∧
    decode? 0xD533E2A0 = some (.mrs (x 0) (.spmSpec .evtyper 5)) ∧
    decode? 0xD533E5E0 = some (.mrs (x 0) (.spmSpec .evfiltr 15)) ∧
    decode? 0xD533E720 = some (.mrs (x 0) (.spmSpec .evfilt2r 9)) ∧
    decode? 0xD5309D20 = some (.mrs (x 0) (.spmSpec .cgcr 1)) ∧
    encode (.msr .spmaccessrEl1 (x 1)) = 0xD5109D61 ∧
    encode (.msr .spmrootcrEl3 (x 1)) = 0xD5169EE1 ∧
    decode? 0xD5139C01 = some (.msr .spmcrEl0 (x 1)) ∧
    decode? 0xD5109D61 = some (.msr .spmaccessrEl1 (x 1)) ∧
    decode? 0xD5169EE1 = some (.msr .spmrootcrEl3 (x 1)) := by
  native_decide

theorem spmu_constants_and_fgt2_maps :
    mdcrEl2EnSpmBit = 0x8000 ∧
    dbgMdscrEnSpmBit = 0x400000000 ∧
    spmSelShift = 4 ∧ spmSelMask = 0x3F ∧ spmBankMask = 3 ∧
    spmSelrWritableMask = 0x3F3 ∧ spmAccessrWritableMask = 3 ∧
    spmCounterMask = 0xFFFF ∧ spmcrWritableMask = 0xE11 ∧
    spmscrWritableMask = 0xFFFFFFFF00000011 ∧
    spmscrRaoBit = 0x80000000 ∧
    spmrootcrWritableMask = 0xFFFFFFFF0000000B ∧
    spmrootcrRaoBit = 0x80000000 ∧
    spmcfgrValue = 0x1FB3F0F ∧ spmiidrValue = 0x43B ∧
    spmdevarchValue = 0x4770143B ∧ spmdevaffValue = 0x80000000 ∧
    spmrootcrFgwte3Bit = 17 ∧ nv2SpmaccessrOffset = 0x8E8 ∧
    readSysReg ({} : MachineState) .idAa64Dfr1El1 = 0x0000000200000000 ∧
    ((({} : MachineState).idExt.idAa64Dfr1El1 >>> 32) &&& 0xF) = 2 ∧
    ((({} : MachineState).idExt.idAa64Dfr1El1) &&& 0xFF) = 0 ∧
    Chip.neoverseN2.idExtRegs.idAa64Dfr1El1 = 0x0000000200000000 ∧
    Chip.cortexA53.idExtRegs.idAa64Dfr1El1 = 0 ∧
    fgt2DebugReadBit? .spmcrEl0 = some 14 ∧
    fgt2DebugWriteBit? .spmcrEl0 = some 14 ∧
    fgt2DebugReadBit? .spmselrEl0 = some 10 ∧
    fgt2DebugWriteBit? .spmselrEl0 = some 10 ∧
    fgt2DebugReadBit? .spmdevaffEl1 = some 18 ∧
    fgt2DebugWriteBit? .spmdevaffEl1 = none ∧
    fgt2DebugReadBit? .spmcfgrEl1 = some 17 ∧
    fgt2DebugWriteBit? .spmcfgrEl1 = none ∧
    fgt2DebugReadBit? .spmscrEl1 = some 16 ∧
    fgt2DebugWriteBit? .spmscrEl1 = some 16 ∧
    fgt2DebugReadBit? .spmaccessrEl1 = some 15 ∧
    fgt2DebugWriteBit? .spmaccessrEl1 = some 15 ∧
    fgt2DebugReadBit? .spmovssetEl0 = some 13 ∧
    fgt2DebugReadBit? .spmintensetEl1 = some 12 ∧
    fgt2DebugReadBit? .spmcntensetEl0 = some 11 ∧
    fgt2DebugReadBit? (.spmSpec .evcntr 0) = some 8 ∧
    fgt2DebugWriteBit? (.spmSpec .evcntr 0) = some 8 ∧
    fgt2DebugReadBit? (.spmSpec .evtyper 0) = some 9 ∧
    fgt2DebugWriteBit? (.spmSpec .evtyper 0) = some 9 ∧
    fgt2DebugReadBit? (.spmSpec .evfiltr 0) = some 9 ∧
    fgt2DebugReadBit? (.spmSpec .evfilt2r 0) = some 9 ∧
    fgt2DebugReadBit? (.spmSpec .cgcr 0) = some 17 ∧
    fgt2DebugWriteBit? (.spmSpec .cgcr 0) = none := by
  native_decide

theorem spmu_register_storage_masks_and_selection :
    let m0 := spmState .el1 0
    let mCr := writeSysReg m0 .spmcrEl0 0xFFFFFFFFFFFFFFFF
    let mCntSet := writeSysReg m0 .spmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let mCntClr := writeSysReg mCntSet .spmcntenclrEl0 0x3
    let mOvsSet := writeSysReg m0 .spmovssetEl0 0xFF
    let mOvsClr := writeSysReg mOvsSet .spmovsclrEl0 0x5
    let mIntSet := writeSysReg m0 .spmintensetEl1 0xFF
    let mIntClr := writeSysReg mIntSet .spmintenclrEl1 0x1
    let mScr := writeSysReg m0 .spmscrEl1 0xFFFFFFFFFFFFFFFF
    let mScr0 := writeSysReg mScr .spmscrEl1 0
    let mRoot := writeSysReg m0 .spmrootcrEl3 0xFFFFFFFFFFFFFFFF
    let mRoot0 := writeSysReg mRoot .spmrootcrEl3 0
    let mSelr := writeSysReg m0 .spmselrEl0 0xFFFFFFFFFFFFFFFF
    let mSel1 := writeSysReg m0 .spmselrEl0 0x10
    let mAcc1 := writeSysReg m0 .spmaccessrEl1 0xFFFFFFFFFFFFFFFF
    let mAcc2 := writeSysReg m0 .spmaccessrEl2 0xFFFFFFFFFFFFFFFF
    let mAcc3 := writeSysReg m0 .spmaccessrEl3 0xFFFFFFFFFFFFFFFF
    let host := spmState .el2 0 (hcr := hcrE2hBit)
    let mHost := writeSysReg host .spmaccessrEl1 2
    readSysReg mCr .spmcrEl0 = 0xE11 ∧
    readSysReg m0 .spmcfgrEl1 = 0x1FB3F0F ∧
    readSysReg m0 .spmiidrEl1 = 0x43B ∧
    readSysReg m0 .spmdevarchEl1 = 0x4770143B ∧
    readSysReg m0 .spmdevaffEl1 = 0x80000000 ∧
    readSysReg mCntSet .spmcntensetEl0 = 0xFFFF ∧
    readSysReg mCntSet .spmcntenclrEl0 = 0xFFFF ∧
    readSysReg mCntClr .spmcntensetEl0 = 0xFFFC ∧
    readSysReg mOvsSet .spmovssetEl0 = 0xFF ∧
    readSysReg mOvsSet .spmovsclrEl0 = 0xFF ∧
    readSysReg mOvsClr .spmovssetEl0 = 0xFA ∧
    readSysReg mIntSet .spmintensetEl1 = 0xFF ∧
    readSysReg mIntSet .spmintenclrEl1 = 0xFF ∧
    readSysReg mIntClr .spmintensetEl1 = 0xFE ∧
    readSysReg mScr .spmscrEl1 = 0xFFFFFFFF80000011 ∧
    readSysReg mScr0 .spmscrEl1 = 0x80000000 ∧
    readSysReg m0 .spmrootcrEl3 = 0x80000008 ∧
    readSysReg mRoot .spmrootcrEl3 = 0xFFFFFFFF8000000B ∧
    readSysReg mRoot0 .spmrootcrEl3 = 0x80000000 ∧
    readSysReg mSelr .spmselrEl0 = 0x3F3 ∧
    spmSelected mSel1 = 1 ∧
    spmSelectedImplemented m0 = true ∧
    spmSelectedImplemented mSel1 = false ∧
    readSysReg mSel1 .spmcfgrEl1 = 0 ∧
    readSysReg mSel1 .spmiidrEl1 = 0 ∧
    (writeSysReg mSel1 .spmcrEl0 0x1).sys.fgt2.spmu.spmcrEl0 = 0 ∧
    readSysReg mAcc1 .spmaccessrEl1 = 3 ∧
    readSysReg mAcc2 .spmaccessrEl2 = 3 ∧
    readSysReg mAcc3 .spmaccessrEl3 = 3 ∧
    mHost.sys.fgt2.spmu.spmaccessrEl2 = 2 ∧
    mHost.sys.fgt2.spmu.spmaccessrEl1 = 3 ∧
    readSysReg mHost .spmaccessrEl1 = 2 ∧
    spmAccessAllowed m0 3 false = true ∧
    spmAccessAllowed m0 3 true = true ∧
    spmAccessAllowed m0 1 false = true ∧
    spmAccessAllowed m0 1 true = false ∧
    spmAccessAllowed m0 0 false = false ∧
    spmAccessAllowed m0 0 true = false := by
  native_decide

theorem spmu_traps_mdcr_mdscr_accessr_fgt2 :
    let rdCr := encode (.mrs (x 0) .spmcrEl0)
    let wrCr := encode (.msr .spmcrEl0 (x 1))
    let rdSel := encode (.mrs (x 0) .spmselrEl0)
    let rdAcc1 := encode (.mrs (x 0) .spmaccessrEl1)
    let rEl0Ok := spmRunWord (spmState .el0 rdCr 0)
    let rEl0MdscrOff := spmRunWord (spmState .el0 rdCr 0
      (mdscr := 0))
    let rEl0TgeMdscrOff := spmRunWord (spmState .el0 rdCr 0
      (hcr := hcrTgeBit) (mdscr := 0))
    let rEl0Acc1Zero := spmRunWord (spmState .el0 rdCr 0 (acc1 := 0))
    let rEl0Acc1OneW := spmRunWord (spmState .el0 wrCr 0x1 (acc1 := 1))
    let rEl0Acc1OneR := spmRunWord (spmState .el0 rdCr 0 (acc1 := 1))
    let rEl0Acc2OneW := spmRunWord (spmState .el0 wrCr 0x1 (acc2 := 1))
    let rEl0Acc2OneR := spmRunWord (spmState .el0 rdCr 0 (acc2 := 1))
    let rEl0Acc3Zero := spmRunWord (spmState .el0 rdCr 0 (acc3 := 0))
    let rEl0Mdcr2Off := spmRunWord (spmState .el0 rdCr 0 (mdcr2 := 0))
    let rEl0Mdcr3Off := spmRunWord (spmState .el0 rdCr 0 (mdcr3 := 0))
    let rEl0FgtTrap := spmRunWord (spmState .el0 rdCr 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rEl0FgtOk := spmRunWord (spmState .el0 rdCr 0
      (scr := scrFgten2Bit) (hdfgrtr2 := (1 : UInt64) <<< 14))
    let rEl0SelAcc1Zero := spmRunWord (spmState .el0 rdSel 0 (acc1 := 0))
    let rEl1Acc2ZeroW := spmRunWord (spmState .el1 wrCr 0x1 (acc2 := 0))
    let rEl1Acc2ZeroR := spmRunWord (spmState .el1 rdCr 0 (acc2 := 0))
    let rEl1Acc3ZeroW := spmRunWord (spmState .el1 wrCr 0x1 (acc3 := 0))
    let rEl1Mdcr2Off := spmRunWord (spmState .el1 rdCr 0 (mdcr2 := 0))
    let rEl1Mdcr3Off := spmRunWord (spmState .el1 rdCr 0 (mdcr3 := 0))
    let rEl1Acc1Mdcr2Off := spmRunWord (spmState .el1 rdAcc1 0 (mdcr2 := 0))
    let rEl1Acc1Mdcr3Off := spmRunWord (spmState .el1 rdAcc1 0 (mdcr3 := 0))
    let rEl1FgtTrap := spmRunWord (spmState .el1 rdCr 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rEl2Mdcr3Off := spmRunWord (spmState .el2 rdCr 0 (mdcr3 := 0))
    let rEl2Acc3Zero := spmRunWord (spmState .el2 rdCr 0 (acc3 := 0))
    let rEl2Ok := spmRunWord (spmState .el2 rdCr 0)
    rEl0Ok.sys.currentEl = .el0 ∧ rEl0Ok.cpu.pc = 0x2004 ∧
    rEl0MdscrOff.sys.currentEl = .el1 ∧ rEl0MdscrOff.cpu.pc = 0x400400 ∧
    rEl0MdscrOff.sys.esrEl1 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0TgeMdscrOff.sys.currentEl = .el2 ∧
    rEl0TgeMdscrOff.cpu.pc = 0x800400 ∧
    rEl0TgeMdscrOff.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0Acc1Zero.sys.currentEl = .el1 ∧ rEl0Acc1Zero.cpu.pc = 0x400400 ∧
    rEl0Acc1Zero.sys.esrEl1 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0Acc1OneR.sys.currentEl = .el0 ∧ rEl0Acc1OneR.cpu.pc = 0x2004 ∧
    rEl0Acc1OneW.sys.currentEl = .el1 ∧ rEl0Acc1OneW.cpu.pc = 0x400400 ∧
    rEl0Acc1OneW.sys.esrEl1 = esrForSysRegTrap .spmcrEl0 true (x 1) ∧
    rEl0Acc2OneR.sys.currentEl = .el0 ∧ rEl0Acc2OneR.cpu.pc = 0x2004 ∧
    rEl0Acc2OneW.sys.currentEl = .el2 ∧ rEl0Acc2OneW.cpu.pc = 0x800400 ∧
    rEl0Acc2OneW.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 true (x 1) ∧
    rEl0Acc3Zero.sys.currentEl = .el3 ∧ rEl0Acc3Zero.cpu.pc = 0x600400 ∧
    rEl0Acc3Zero.sys.esrEl3 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0Mdcr2Off.sys.currentEl = .el2 ∧ rEl0Mdcr2Off.cpu.pc = 0x800400 ∧
    rEl0Mdcr2Off.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0Mdcr3Off.sys.currentEl = .el3 ∧ rEl0Mdcr3Off.cpu.pc = 0x600400 ∧
    rEl0Mdcr3Off.sys.esrEl3 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0FgtTrap.sys.currentEl = .el2 ∧ rEl0FgtTrap.cpu.pc = 0x800400 ∧
    rEl0FgtTrap.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl0FgtOk.sys.currentEl = .el0 ∧ rEl0FgtOk.cpu.pc = 0x2004 ∧
    rEl0SelAcc1Zero.sys.currentEl = .el0 ∧
    rEl0SelAcc1Zero.cpu.pc = 0x2004 ∧
    rEl1Acc2ZeroW.sys.currentEl = .el2 ∧ rEl1Acc2ZeroW.cpu.pc = 0x800400 ∧
    rEl1Acc2ZeroW.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 true (x 1) ∧
    rEl1Acc2ZeroR.sys.currentEl = .el2 ∧ rEl1Acc2ZeroR.cpu.pc = 0x800400 ∧
    rEl1Acc2ZeroR.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl1Acc3ZeroW.sys.currentEl = .el3 ∧ rEl1Acc3ZeroW.cpu.pc = 0x600400 ∧
    rEl1Acc3ZeroW.sys.esrEl3 = esrForSysRegTrap .spmcrEl0 true (x 1) ∧
    rEl1Mdcr2Off.sys.currentEl = .el2 ∧ rEl1Mdcr2Off.cpu.pc = 0x800400 ∧
    rEl1Mdcr3Off.sys.currentEl = .el3 ∧ rEl1Mdcr3Off.cpu.pc = 0x600400 ∧
    rEl1Acc1Mdcr2Off.sys.currentEl = .el2 ∧
    rEl1Acc1Mdcr2Off.sys.esrEl2 = esrForSysRegTrap .spmaccessrEl1 false (x 0) ∧
    rEl1Acc1Mdcr3Off.sys.currentEl = .el3 ∧
    rEl1Acc1Mdcr3Off.sys.esrEl3 = esrForSysRegTrap .spmaccessrEl1 false (x 0) ∧
    rEl1FgtTrap.sys.currentEl = .el2 ∧
    rEl1FgtTrap.sys.esrEl2 = esrForSysRegTrap .spmcrEl0 false (x 0) ∧
    rEl2Mdcr3Off.sys.currentEl = .el3 ∧ rEl2Mdcr3Off.cpu.pc = 0x600400 ∧
    rEl2Acc3Zero.sys.currentEl = .el3 ∧ rEl2Acc3Zero.cpu.pc = 0x600400 ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ok.cpu.getReg (x 0) = 0 := by
  native_decide

theorem spmu_undefined_nv2_el3_and_ro :
    let rdCr := encode (.mrs (x 0) .spmcrEl0)
    let rdAcc1 := encode (.mrs (x 0) .spmaccessrEl1)
    let rdAcc2 := encode (.mrs (x 0) .spmaccessrEl2)
    let wrAcc1 := encode (.msr .spmaccessrEl1 (x 1))
    let rdRoot := encode (.mrs (x 0) .spmrootcrEl3)
    let wrRoot := encode (.msr .spmrootcrEl3 (x 1))
    let rdScr := encode (.mrs (x 0) .spmscrEl1)
    let rdInt := encode (.mrs (x 0) .spmintensetEl1)
    -- EL0 undefined access to EL1/EL2/EL3-only SPM regs.
    let rEl0Acc1 := spmRunWord (spmState .el0 rdAcc1 0)
    let rEl0Scr := spmRunWord (spmState .el0 rdScr 0)
    let rEl0Int := spmRunWord (spmState .el0 rdInt 0)
    let rEl1ScrNs := spmRunWord (spmState .el1 rdScr 0
      (security := .nonSecure))
    let rEl1ScrRoot := spmRunWord (spmState .el1 rdScr 0
      (security := .root))
    let rEl1ScrOk := spmRunWord (spmState .el1 rdScr 0)
    -- SPMACCESSR_EL2 at EL1 requires NV trap or UNDEFINED.
    let rEl1Acc2NoNv := spmRunWord (spmState .el1 rdAcc2 0)
    let rEl1Acc2Nv := spmRunWord (spmState .el1 rdAcc2 0
      (hcr := hcrNvBit))
    -- SPMACCESSR_EL1 EL1 NVx=111 redirects to NVMem[0x8E8].
    let nv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let mem := Memory.zero.write64 0x1008E8 0x1122334455667788
    let mNv7 := spmState .el1 0 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let rNv7Rd := spmRunWord { mNv7 with cpu := { mNv7.cpu with
      mem := mNv7.cpu.mem.write32 0x2000 rdAcc1 } }
    let mNv7W := spmState .el1 0 0x77 (hcr := nv7)
      (vncr := 0x100000) (mem := mem)
    let rNv7Wr := spmRunWord { mNv7W with cpu := { mNv7W.cpu with
      mem := mNv7W.cpu.mem.write32 0x2000 wrAcc1 } }
    -- EL2 host SPMACCESSR_EL1 aliases SPMACCESSR_EL2.
    let mHost := spmState .el2 0 (hcr := hcrE2hBit) (acc2 := 2)
    let rHostRd := spmRunWord { mHost with cpu := { mHost.cpu with
      mem := mHost.cpu.mem.write32 0x2000 rdAcc1 } }
    -- SPMROOTCR_EL3 only at EL3, with FGWTE3 bit 17 write trap.
    let rRootEl1 := spmRunWord (spmState .el1 rdRoot 0)
    let rRootEl2 := spmRunWord (spmState .el2 rdRoot 0)
    let rRootDef := spmRunWord (spmState .el3 rdRoot 0)
    let rRootTrap := spmRunWord (spmState .el3 wrRoot 0x55
      (scr := 0))
    let mRootPrep := spmState .el3 wrRoot 0xFFFFFFFFFFFFFFFF
    let rRootWr := spmRunWord { mRootPrep with
      sys := { mRootPrep.sys with
               fgwte3El3 := (1 : UInt64) <<< 16 } }
    let rRootRdFgw := spmRunWord (spmState .el3 rdRoot 0)
    -- Read-only ID regs read values; writes ignored.
    let mIdPrep := spmState .el1 rdCr 0
    let rIdCfgr := spmRunWord { mIdPrep with cpu := { mIdPrep.cpu with
      mem := mIdPrep.cpu.mem.write32 0x2000 (encode (.mrs (x 0) .spmcfgrEl1)) } }
    let mIdSel1 := spmState .el1
      (encode (.mrs (x 0) .spmcfgrEl1)) 0 (selr := 0x10)
    let rIdSel1 := spmRunWord mIdSel1
    rEl0Acc1.sys.currentEl = .el1 ∧ rEl0Acc1.cpu.pc = 0x400400 ∧
    rEl0Acc1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Scr.sys.currentEl = .el1 ∧ rEl0Scr.cpu.pc = 0x400400 ∧
    rEl0Scr.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Int.sys.currentEl = .el1 ∧ rEl0Int.cpu.pc = 0x400400 ∧
    rEl0Int.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1ScrNs.sys.currentEl = .el1 ∧ rEl1ScrNs.cpu.pc = 0x400200 ∧
    rEl1ScrNs.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1ScrRoot.sys.currentEl = .el1 ∧ rEl1ScrRoot.cpu.pc = 0x400200 ∧
    rEl1ScrRoot.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1ScrOk.sys.currentEl = .el1 ∧ rEl1ScrOk.cpu.pc = 0x2004 ∧
    rEl1ScrOk.cpu.getReg (x 0) = 0x80000000 ∧
    rEl1Acc2NoNv.sys.currentEl = .el1 ∧
    rEl1Acc2NoNv.cpu.pc = 0x400200 ∧
    rEl1Acc2NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Acc2Nv.sys.currentEl = .el2 ∧ rEl1Acc2Nv.cpu.pc = 0x800400 ∧
    rEl1Acc2Nv.sys.esrEl2 = esrForSysRegTrap .spmaccessrEl2 false (x 0) ∧
    nv2RedirectOffset? mNv7 .spmaccessrEl1 = some 0x8E8 ∧
    nv2RedirectAddress? mNv7 .spmaccessrEl1 = some 0x1008E8 ∧
    rNv7Rd.sys.currentEl = .el1 ∧ rNv7Rd.cpu.pc = 0x2004 ∧
    rNv7Rd.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rNv7Wr.sys.currentEl = .el1 ∧ rNv7Wr.cpu.pc = 0x2004 ∧
    rNv7Wr.cpu.mem.read64 0x1008E8 = 0x77 ∧
    rNv7Wr.sys.fgt2.spmu.spmaccessrEl1 = 3 ∧
    rHostRd.sys.currentEl = .el2 ∧ rHostRd.cpu.pc = 0x2004 ∧
    rHostRd.cpu.getReg (x 0) = 2 ∧
    rRootEl1.sys.currentEl = .el1 ∧ rRootEl1.cpu.pc = 0x400200 ∧
    rRootEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRootEl2.sys.currentEl = .el2 ∧ rRootEl2.cpu.pc = 0x800200 ∧
    rRootEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rRootDef.sys.currentEl = .el3 ∧ rRootDef.cpu.pc = 0x2004 ∧
    rRootDef.cpu.getReg (x 0) = 0x80000008 ∧
    rRootWr.sys.currentEl = .el3 ∧ rRootWr.cpu.pc = 0x2004 ∧
    rRootWr.sys.fgt2.spmu.spmrootcrEl3 = 0xFFFFFFFF0000000B ∧
    rRootRdFgw.cpu.getReg (x 0) = 0x80000008 ∧
    rIdCfgr.cpu.getReg (x 0) = 0x1FB3F0F ∧
    rIdSel1.cpu.getReg (x 0) = 0 := by
  native_decide

theorem spmu_rootcr_fgwte3_write_trap :
    let wrRoot := encode (.msr .spmrootcrEl3 (x 1))
    let rdRoot := encode (.mrs (x 0) .spmrootcrEl3)
    let mTrap := spmState .el3 wrRoot 0x55 (scr := 0)
    let rTrap := spmRunWord
      { mTrap with sys := { mTrap.sys with
          fgwte3El3 := (1 : UInt64) <<< 17 } }
    let rRd := spmRunWord
      { (spmState .el3 rdRoot 0) with
        sys := { (spmState .el3 rdRoot 0).sys with
          fgwte3El3 := (1 : UInt64) <<< 17 } }
    let rWrOk := spmRunWord (spmState .el3 wrRoot 0xAA (scr := 0))
    rTrap.sys.currentEl = .el3 ∧ rTrap.cpu.pc = 0x600400 ∧
    rTrap.sys.elrEl3 = 0x2004 ∧
    rTrap.sys.esrEl3 = esrForSysRegTrap .spmrootcrEl3 true (x 1) ∧
    rTrap.sys.fgt2.spmu.spmrootcrEl3 = 0x8 ∧
    rRd.sys.currentEl = .el3 ∧ rRd.cpu.pc = 0x2004 ∧
    rRd.cpu.getReg (x 0) = 0x80000008 ∧
    rWrOk.sys.currentEl = .el3 ∧ rWrOk.cpu.pc = 0x2004 ∧
    rWrOk.sys.fgt2.spmu.spmrootcrEl3 = 0xA := by
  native_decide


theorem spmu_counters_events_zero_and_access :
    let m0 := spmWithCounters (spmState .el1 0)
    let mType := writeSysReg m0 (.spmSpec .evtyper 1) 0xABCD
    let mFilt := writeSysReg mType (.spmSpec .evfiltr 2) 0x1234
    let mFilt2 := writeSysReg mFilt (.spmSpec .evfilt2r 3) 0x5678
    let mOob := writeSysReg mFilt2 (.spmSpec .evcntr 16) 0x99
    let mBank1 := spmSetCounterValue (spmState .el1 0 (selr := 1)) 0 0x55
    let mBank1W := writeSysReg mBank1 (.spmSpec .evcntr 0) 0xAA
    let mSel1 := spmSetCounterValue (spmState .el1 0 (selr := 0x10)) 0 0x77
    let mSel1W := writeSysReg mSel1 (.spmSpec .evcntr 0) 0xAA
    let rZero5 := spmRunWord (spmPrep m0 (encode (.msr .spmzrEl0 (x 1))) 0x5)
    let mEl3Sel1 := spmSetCounterValue (spmState .el3 0 (selr := 0x10)) 0 0x77
    let rZeroSel1 := spmRunWord (spmPrep mEl3Sel1
      (encode (.msr .spmzrEl0 (x 1))) 0x1)
    let rPReset := spmRunWord (spmPrep m0
      (encode (.msr .spmcrEl0 (x 1))) 0x3)
    let rTypeWr := spmRunWord (spmPrep (spmState .el1 0)
      (encode (.msr (.spmSpec .evtyper 0) (x 1))) 0xCAFE)
    let rCntRd := spmRunWord (spmPrep m0
      (encode (.mrs (x 0) (.spmSpec .evcntr 2))))
    let rEl0CntAcc1 := spmRunWord (spmState .el0
      (encode (.mrs (x 0) (.spmSpec .evcntr 0))) 0 (acc1 := 0))
    let rEl0CntFgt := spmRunWord (spmState .el0
      (encode (.mrs (x 0) (.spmSpec .evcntr 0))) 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rEl0TyperFgtOk := spmRunWord (spmState .el0
      (encode (.mrs (x 0) (.spmSpec .evtyper 0))) 0
      (scr := scrFgten2Bit) (hdfgrtr2 := (1 : UInt64) <<< 9))
    let rEl0Cgcr := spmRunWord (spmState .el0
      (encode (.mrs (x 0) (.spmSpec .cgcr 0))) 0)
    let rEl1Cgcr := spmRunWord (spmState .el1
      (encode (.mrs (x 0) (.spmSpec .cgcr 0))) 0)
    let rEl1CgcrFgt := spmRunWord (spmState .el1
      (encode (.mrs (x 0) (.spmSpec .cgcr 0))) 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    readSysReg m0 (.spmSpec .evcntr 0) = 0x11 ∧
    readSysReg m0 (.spmSpec .evcntr 1) = 0x22 ∧
    readSysReg m0 (.spmSpec .evcntr 2) = 0x33 ∧
    readSysReg m0 (.spmSpec .evcntr 3) = 0x44 ∧
    spmCounterValue m0 0 = 0x11 ∧ spmCounterValue m0 3 = 0x44 ∧
    readSysReg mType (.spmSpec .evtyper 1) = 0xABCD ∧
    spmEvTyperValue mType 1 = 0xABCD ∧
    readSysReg mFilt (.spmSpec .evfiltr 2) = 0x1234 ∧
    spmEvFiltrValue mFilt 2 = 0x1234 ∧
    readSysReg mFilt2 (.spmSpec .evfilt2r 3) = 0x5678 ∧
    spmEvFilt2RValue mFilt2 3 = 0x5678 ∧
    readSysReg mOob (.spmSpec .evcntr 16) = 0 ∧
    (writeSysReg mFilt2 (.spmSpec .evtyper 16) 0x99).sys.fgt2.spmu ==
      mFilt2.sys.fgt2.spmu ∧
    readSysReg mBank1 (.spmSpec .evcntr 0) = 0 ∧
    spmCounterValue mBank1W 0 = 0x55 ∧
    readSysReg mBank1W (.spmSpec .evcntr 0) = 0 ∧
    readSysReg mSel1 (.spmSpec .evcntr 0) = 0 ∧
    spmCounterValue mSel1W 0 = 0x77 ∧
    readSysReg m0 (.spmSpec .cgcr 0) = 0 ∧
    readSysReg m0 (.spmSpec .cgcr 1) = 0 ∧
    readSysReg m0 .spmzrEl0 = 0 ∧
    spmCounterValue rZero5 0 = 0 ∧ spmCounterValue rZero5 1 = 0x22 ∧
    spmCounterValue rZero5 2 = 0 ∧ spmCounterValue rZero5 3 = 0x44 ∧
    readSysReg rZero5 .spmzrEl0 = 0 ∧
    spmCounterValue rZeroSel1 0 = 0x77 ∧
    spmCounterValue rPReset 0 = 0 ∧ spmCounterValue rPReset 3 = 0 ∧
    readSysReg rPReset .spmcrEl0 = 0x1 ∧
    rTypeWr.cpu.pc = 0x2004 ∧
    spmEvTyperValue rTypeWr 0 = 0xCAFE ∧
    rCntRd.cpu.pc = 0x2004 ∧ rCntRd.cpu.getReg (x 0) = 0x33 ∧
    rEl0CntAcc1.sys.currentEl = .el1 ∧ rEl0CntAcc1.cpu.pc = 0x400400 ∧
    rEl0CntAcc1.sys.esrEl1 =
      esrForSysRegTrap (.spmSpec .evcntr 0) false (x 0) ∧
    rEl0CntFgt.sys.currentEl = .el2 ∧ rEl0CntFgt.cpu.pc = 0x800400 ∧
    rEl0CntFgt.sys.esrEl2 =
      esrForSysRegTrap (.spmSpec .evcntr 0) false (x 0) ∧
    rEl0TyperFgtOk.sys.currentEl = .el0 ∧
    rEl0TyperFgtOk.cpu.pc = 0x2004 ∧
    rEl0Cgcr.sys.currentEl = .el1 ∧ rEl0Cgcr.cpu.pc = 0x400400 ∧
    rEl0Cgcr.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Cgcr.sys.currentEl = .el1 ∧ rEl1Cgcr.cpu.pc = 0x2004 ∧
    rEl1Cgcr.cpu.getReg (x 0) = 0 ∧
    rEl1CgcrFgt.sys.currentEl = .el2 ∧ rEl1CgcrFgt.cpu.pc = 0x800400 ∧
    rEl1CgcrFgt.sys.esrEl2 =
      esrForSysRegTrap (.spmSpec .cgcr 0) false (x 0) := by
  native_decide
