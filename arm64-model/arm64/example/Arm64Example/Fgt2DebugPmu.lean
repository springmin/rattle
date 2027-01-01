-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FGT2 registers/masks (HDFGRTR2/HDFGWTR2/HFGRTR2/HFGWTR2/HFGITR2_EL2,
    FGWTE3_EL3, SCR_EL3.FGTEn2) and fine-grained debug/PMU traps through
    HDFGRTR_EL2/HDFGWTR_EL2 for modeled PMU and debug system registers. -/

theorem fgt2_and_pmu_debug_encodings :
    let mrsEnc : List (SysRegId × UInt32) :=
      [ (.hdfgrtr2El2, 0xD53C3100), (.hdfgwtr2El2, 0xD53C3120)
      , (.hfgrtr2El2, 0xD53C3140), (.hfgwtr2El2, 0xD53C3160)
      , (.hfgitr2El2, 0xD53C31E0), (.fgwte3El3, 0xD53E11A0)
      , (.pmcrEl0, 0xD53B9C00), (.pmcntensetEl0, 0xD53B9C20)
      , (.pmcntenclrEl0, 0xD53B9C40), (.pmovsclrEl0, 0xD53B9C60)
      , (.pmswincEl0, 0xD53B9C80), (.pmselrEl0, 0xD53B9CA0)
      , (.pmceid0El0, 0xD53B9CC0), (.pmceid1El0, 0xD53B9CE0)
      , (.pmccntrEl0, 0xD53B9D00), (.pmccfiltrEl0, 0xD53BEFE0)
      , (.pmuserenrEl0, 0xD53B9E00), (.pmovssetEl0, 0xD53B9E60)
      , (.pmintensetEl1, 0xD5389E20), (.pmintenclrEl1, 0xD5389E40)
      , (.pmmirEl1, 0xD5389EC0), (.mdscrEl1, 0xD5300240)
      , (.oslarEl1, 0xD5301080), (.oslsrEl1, 0xD5301180)
      , (.osdlrEl1, 0xD5301380), (.dbgprcrEl1, 0xD5301480) ]
    mrsEnc.all (fun p =>
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (encode (.msr p.1 (x 0)) = (p.2 &&& 0xFFDFFFFF)) &&
      decide (decode? (p.2 &&& 0xFFDFFFFF) = some (.msr p.1 (x 0)))) = true ∧
    sysRegClass .hdfgrtr2El2 = .el2 ∧
    sysRegClass .hdfgwtr2El2 = .el2 ∧
    sysRegClass .hfgrtr2El2 = .el2 ∧
    sysRegClass .hfgwtr2El2 = .el2 ∧
    sysRegClass .hfgitr2El2 = .el2 ∧
    sysRegClass .fgwte3El3 = .el3 ∧
    sysRegClass .pmcrEl0 = .el0 ∧
    sysRegClass .pmswincEl0 = .el0 ∧
    sysRegClass .mdscrEl1 = .el1 ∧
    sysRegClass .oslarEl1 = .el1 := by
  decide +kernel

def fpBit (n : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat n

def fpMachine (el : ExceptionLevel) (w : UInt32)
    (x1 : UInt64 := 0) (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (hfgitr : UInt64 := 0) (pmuserenr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             hfgitrEl2 := hfgitr, pmuserenrEl0 := pmuserenr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fpRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem fgt2_register_masks_reset_and_fgwte3_w1s :
    let allOnes := (0xFFFFFFFFFFFFFFFF : UInt64)
    let wHdgr := fpRun (fpMachine .el3
      (encode (.msr .hdfgrtr2El2 (x 1))) allOnes)
    let wHdgw := fpRun (fpMachine .el3
      (encode (.msr .hdfgwtr2El2 (x 1))) allOnes)
    let wHgr := fpRun (fpMachine .el3
      (encode (.msr .hfgrtr2El2 (x 1))) allOnes)
    let wHgw := fpRun (fpMachine .el3
      (encode (.msr .hfgwtr2El2 (x 1))) allOnes)
    let wHgi := fpRun (fpMachine .el3
      (encode (.msr .hfgitr2El2 (x 1))) allOnes)
    let wE3a := fpRun (fpMachine .el3
      (encode (.msr .fgwte3El3 (x 1))) 0x3)
    let mE3b := { wE3a with
      cpu := { wE3a.cpu with
        pc := 0x2000, regs := wE3a.cpu.regs.set (x 1) 0x5 } }
    let wE3b := fpRun mE3b
    let wE3all := fpRun (fpMachine .el3
      (encode (.msr .fgwte3El3 (x 1))) allOnes)
    let rE3 := fpRun (fpMachine .el3
      (encode (.mrs (x 0) .fgwte3El3)) (hfgrtr := 0))
    let mE3 := { (fpMachine .el3
      (encode (.mrs (x 0) .fgwte3El3))) with
      sys := { (fpMachine .el3 (encode (.mrs (x 0) .fgwte3El3))).sys with
        fgwte3El3 := 0x7FFFFF } }
    let rE3Masked := fpRun mE3
    let rReset := fpRun (fpMachine .el3
      (encode (.mrs (x 0) .hdfgrtr2El2)))
    wHdgr.sys.hdfgrtr2El2 = 0x1DFFFFF ∧
    wHdgw.sys.hdfgwtr2El2 = 0x1F9FFBF ∧
    wHgr.sys.hfgrtr2El2 = 0x7FFF ∧
    wHgw.sys.hfgwtr2El2 = 0x7FFD ∧
    wHgi.sys.hfgitr2El2 = 0x3 ∧
    wE3a.sys.fgwte3El3 = 0x3 ∧
    wE3b.sys.fgwte3El3 = 0x7 ∧
    wE3all.sys.fgwte3El3 = 0x7FFFFF ∧
    rE3Masked.cpu.getReg (x 0) = 0x7FFFFF ∧
    rE3Masked.cpu.pc = 0x2004 ∧
    rReset.cpu.getReg (x 0) = 0 ∧ rReset.cpu.pc = 0x2004 ∧
    rE3.cpu.getReg (x 0) = 0 := by
  native_decide

theorem fgt2_access_control_and_helpers :
    let mrsHdfgr2 := encode (.mrs (x 0) .hdfgrtr2El2)
    let mrsHfgr1 := encode (.mrs (x 0) .hfgrtrEl2)
    let msrFgwte3 := encode (.msr .fgwte3El3 (x 1))
    let el2NoEn2 := fpRun (fpMachine .el2 mrsHdfgr2)
    let el2En2 := fpRun (fpMachine .el2 mrsHdfgr2
      (scr := scrFgten2Bit))
    let el2OnlyEn1 := fpRun (fpMachine .el2 mrsHdfgr2
      (scr := scrFgtenBit))
    let el2Fgt1NoEn := fpRun (fpMachine .el2 mrsHfgr1
      (scr := scrFgten2Bit))
    let el2Fgt1En := fpRun (fpMachine .el2 mrsHfgr1
      (scr := scrFgtenBit))
    let el1Read := fpRun (fpMachine .el1 mrsHdfgr2
      (scr := scrFgten2Bit))
    let el0Read := fpRun (fpMachine .el0 mrsHdfgr2
      (scr := scrFgten2Bit))
    let el1Fgwte3 := fpRun (fpMachine .el1 msrFgwte3 (x1 := 0x7)
      (scr := scrFgten2Bit))
    let el3Fgwte3 := fpRun (fpMachine .el3 msrFgwte3 (x1 := 0x7))
    el2NoEn2.sys.currentEl = .el3 ∧ el2NoEn2.cpu.pc = 0x600400 ∧
    el2NoEn2.sys.esrEl3 = esrForSysRegTrap .hdfgrtr2El2 false (x 0) ∧
    el2En2.sys.currentEl = .el2 ∧ el2En2.cpu.pc = 0x2004 ∧
    el2OnlyEn1.sys.currentEl = .el3 ∧
    el2Fgt1NoEn.sys.currentEl = .el3 ∧
    el2Fgt1En.sys.currentEl = .el2 ∧ el2Fgt1En.cpu.pc = 0x2004 ∧
    el1Read.sys.currentEl = .el2 ∧
    el1Read.sys.esrEl2 = esrForSysRegTrap .hdfgrtr2El2 false (x 0) ∧
    el0Read.sys.currentEl = .el2 ∧
    el0Read.sys.esrEl2 = esrForSysRegTrap .hdfgrtr2El2 false (x 0) ∧
    el1Fgwte3.sys.currentEl = .el3 ∧
    el1Fgwte3.sys.esrEl3 = esrForSysRegTrap .fgwte3El3 true (x 1) ∧
    el3Fgwte3.sys.fgwte3El3 = 0x7 ∧
    fgt2Active (fpMachine .el1 0 (scr := scrFgten2Bit)) = true ∧
    fgt2Active (fpMachine .el0 0 (scr := scrFgten2Bit)) = true ∧
    fgt2Active (fpMachine .el1 0 (scr := scrFgtenBit)) = false ∧
    fgt2Active (fpMachine .el0 0 (scr := scrFgten2Bit)
      (hcr := hcrE2hBit ||| hcrTgeBit)) = false ∧
    fgt2Active (fpMachine .el2 0 (scr := scrFgten2Bit)) = false ∧
    fgt2Active (fpMachine .el3 0 (scr := scrFgten2Bit)) = false ∧
    scrFgten2Bit = 0x0800000000000000 := by
  native_decide

theorem fgt2_debug_pmu_bit_maps :
    fgtDebugReadBit? .mdscrEl1 = some 4 ∧
    fgtDebugReadBit? .dbgprcrEl1 = some 7 ∧
    fgtDebugReadBit? .oslsrEl1 = some 9 ∧
    fgtDebugReadBit? .osdlrEl1 = some 11 ∧
    fgtDebugReadBit? .pmccfiltrEl0 = some 14 ∧
    fgtDebugReadBit? .pmccntrEl0 = some 15 ∧
    fgtDebugReadBit? .pmcntensetEl0 = some 16 ∧
    fgtDebugReadBit? .pmcntenclrEl0 = some 16 ∧
    fgtDebugReadBit? .pmintensetEl1 = some 17 ∧
    fgtDebugReadBit? .pmintenclrEl1 = some 17 ∧
    fgtDebugReadBit? .pmovsclrEl0 = some 18 ∧
    fgtDebugReadBit? .pmovssetEl0 = some 18 ∧
    fgtDebugReadBit? .pmselrEl0 = some 19 ∧
    fgtDebugReadBit? .pmmirEl1 = some 22 ∧
    fgtDebugReadBit? .pmuserenrEl0 = some 57 ∧
    fgtDebugReadBit? .pmceid0El0 = some 58 ∧
    fgtDebugReadBit? .pmceid1El0 = some 58 ∧
    fgtDebugReadBit? .pmcrEl0 = none ∧
    fgtDebugReadBit? .pmswincEl0 = none ∧
    fgtDebugReadBit? .oslarEl1 = none ∧
    fgtDebugWriteBit? .mdscrEl1 = some 4 ∧
    fgtDebugWriteBit? .dbgprcrEl1 = some 7 ∧
    fgtDebugWriteBit? .oslarEl1 = some 8 ∧
    fgtDebugWriteBit? .osdlrEl1 = some 11 ∧
    fgtDebugWriteBit? .pmccfiltrEl0 = some 14 ∧
    fgtDebugWriteBit? .pmccntrEl0 = some 15 ∧
    fgtDebugWriteBit? .pmcntensetEl0 = some 16 ∧
    fgtDebugWriteBit? .pmcntenclrEl0 = some 16 ∧
    fgtDebugWriteBit? .pmintensetEl1 = some 17 ∧
    fgtDebugWriteBit? .pmintenclrEl1 = some 17 ∧
    fgtDebugWriteBit? .pmovsclrEl0 = some 18 ∧
    fgtDebugWriteBit? .pmovssetEl0 = some 18 ∧
    fgtDebugWriteBit? .pmselrEl0 = some 19 ∧
    fgtDebugWriteBit? .pmswincEl0 = some 20 ∧
    fgtDebugWriteBit? .pmcrEl0 = some 21 ∧
    fgtDebugWriteBit? .pmuserenrEl0 = some 57 ∧
    fgtDebugWriteBit? .pmmirEl1 = none ∧
    fgtDebugWriteBit? .pmceid0El0 = none ∧
    fgtDebugWriteBit? .oslsrEl1 = none := by
  decide +kernel

theorem fgt_debug_pmu_register_traps :
    let mrsMdscr := encode (.mrs (x 0) .mdscrEl1)
    let msrMdscr := encode (.msr .mdscrEl1 (x 1))
    let msrPmcr := encode (.msr .pmcrEl0 (x 1))
    let mrsPmcr := encode (.mrs (x 0) .pmcrEl0)
    let msrPmswinc := encode (.msr .pmswincEl0 (x 1))
    let mrsPmselr := encode (.mrs (x 0) .pmselrEl0)
    let msrPmselr := encode (.msr .pmselrEl0 (x 1))
    let mrsPmuser := encode (.mrs (x 0) .pmuserenrEl0)
    let msrPmuser := encode (.msr .pmuserenrEl0 (x 1))
    let mrsPmmir := encode (.mrs (x 0) .pmmirEl1)
    let msrPmmir := encode (.msr .pmmirEl1 (x 1))
    let mrsOslsr := encode (.mrs (x 0) .oslsrEl1)
    let msrOsoslar := encode (.msr .oslarEl1 (x 1))
    let rMdscrReadTrap := fpRun (fpMachine .el1 mrsMdscr
      (scr := scrFgtenBit) (hdfgrtr := fpBit 4))
    let rMdscrReadOk := fpRun (fpMachine .el1 mrsMdscr
      (scr := scrFgtenBit) (hfgrtr := fpBit 29))
    let rMdscrWriteTrap := fpRun (fpMachine .el1 msrMdscr (x1 := 7)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 4))
    let rMdscrWriteOk := fpRun (fpMachine .el1 msrMdscr (x1 := 7)
      (scr := scrFgtenBit))
    let rMdscrDisabled := fpRun (fpMachine .el1 mrsMdscr
      (hdfgrtr := fpBit 4))
    let rPmcrWriteTrap := fpRun (fpMachine .el0 msrPmcr (x1 := 5)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 21) (pmuserenr := 1))
    let rPmcrWriteOk := fpRun (fpMachine .el0 msrPmcr (x1 := 5)
      (scr := scrFgtenBit) (pmuserenr := 1))
    let rPmcrReadNoTrap := fpRun (fpMachine .el0 mrsPmcr
      (scr := scrFgtenBit) (hdfgrtr := fpBit 21) (pmuserenr := 1))
    let rPmswincTrap := fpRun (fpMachine .el0 msrPmswinc (x1 := 1)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 20) (pmuserenr := 2))
    let rPmselrReadTrap := fpRun (fpMachine .el0 mrsPmselr
      (scr := scrFgtenBit) (hdfgrtr := fpBit 19) (pmuserenr := 8))
    let rPmselrWriteTrap := fpRun (fpMachine .el0 msrPmselr (x1 := 0x3F)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 19) (pmuserenr := 8))
    let rPmselrWriteOk := fpRun (fpMachine .el0 msrPmselr (x1 := 0x3F)
      (scr := scrFgtenBit) (pmuserenr := 8))
    let rPmuserReadTrap := fpRun (fpMachine .el0 mrsPmuser
      (scr := scrFgtenBit) (hdfgrtr := fpBit 57))
    let rPmuserWriteTrap := fpRun (fpMachine .el1 msrPmuser (x1 := 3)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 57))
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    let rPmuserHost := fpRun (fpMachine .el0 mrsPmuser
      (scr := scrFgtenBit) (hcr := hostHcr) (hdfgrtr := fpBit 57))
    let rPmmirReadTrap := fpRun (fpMachine .el1 mrsPmmir
      (scr := scrFgtenBit) (hdfgrtr := fpBit 22))
    let rPmmirReadOk := fpRun (fpMachine .el1 mrsPmmir
      (scr := scrFgtenBit))
    let rPmmirWriteOk := fpRun (fpMachine .el1 msrPmmir (x1 := 9)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 22))
    let rOslsrReadTrap := fpRun (fpMachine .el1 mrsOslsr
      (scr := scrFgtenBit) (hdfgrtr := fpBit 9))
    let rOsoslarWriteTrap := fpRun (fpMachine .el1 msrOsoslar (x1 := 1)
      (scr := scrFgtenBit) (hdfgwtr := fpBit 8))
    let rOsoslarWriteOk := fpRun (fpMachine .el1 msrOsoslar (x1 := 1)
      (scr := scrFgtenBit))
    rMdscrReadTrap.sys.currentEl = .el2 ∧
    rMdscrReadTrap.cpu.pc = 0x800400 ∧
    rMdscrReadTrap.sys.esrEl2 = esrForSysRegTrap .mdscrEl1 false (x 0) ∧
    rMdscrReadOk.sys.currentEl = .el1 ∧ rMdscrReadOk.cpu.pc = 0x2004 ∧
    rMdscrWriteTrap.sys.currentEl = .el2 ∧
    rMdscrWriteTrap.sys.esrEl2 = esrForSysRegTrap .mdscrEl1 true (x 1) ∧
    rMdscrWriteTrap.sys.mdscrEl1 = 0 ∧
    rMdscrWriteOk.sys.mdscrEl1 = 7 ∧
    rMdscrDisabled.sys.currentEl = .el1 ∧
    rMdscrDisabled.cpu.pc = 0x2004 ∧
    rPmcrWriteTrap.sys.currentEl = .el2 ∧
    rPmcrWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmcrEl0 true (x 1) ∧
    rPmcrWriteTrap.sys.pmcrEl0 = 0 ∧
    rPmcrWriteOk.sys.pmcrEl0 = 1 ∧
    rPmcrReadNoTrap.sys.currentEl = .el0 ∧
    rPmcrReadNoTrap.cpu.pc = 0x2004 ∧
    rPmswincTrap.sys.currentEl = .el2 ∧
    rPmswincTrap.sys.esrEl2 = esrForSysRegTrap .pmswincEl0 true (x 1) ∧
    rPmselrReadTrap.sys.currentEl = .el2 ∧
    rPmselrReadTrap.sys.esrEl2 = esrForSysRegTrap .pmselrEl0 false (x 0) ∧
    rPmselrWriteTrap.sys.currentEl = .el2 ∧
    rPmselrWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmselrEl0 true (x 1) ∧
    rPmselrWriteOk.sys.pmselrEl0 = 0x1F ∧
    rPmuserReadTrap.sys.currentEl = .el2 ∧
    rPmuserReadTrap.sys.esrEl2 = esrForSysRegTrap .pmuserenrEl0 false (x 0) ∧
    rPmuserWriteTrap.sys.currentEl = .el2 ∧
    rPmuserWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmuserenrEl0 true (x 1) ∧
    rPmuserHost.sys.currentEl = .el0 ∧ rPmuserHost.cpu.pc = 0x2004 ∧
    rPmmirReadTrap.sys.currentEl = .el2 ∧
    rPmmirReadTrap.sys.esrEl2 = esrForSysRegTrap .pmmirEl1 false (x 0) ∧
    rPmmirReadOk.sys.currentEl = .el1 ∧
    rPmmirReadOk.cpu.getReg (x 0) = 0 ∧
    rPmmirWriteOk.sys.currentEl = .el1 ∧ rPmmirWriteOk.cpu.pc = 0x2004 ∧
    rOslsrReadTrap.sys.currentEl = .el2 ∧
    rOslsrReadTrap.sys.esrEl2 = esrForSysRegTrap .oslsrEl1 false (x 0) ∧
    rOsoslarWriteTrap.sys.currentEl = .el2 ∧
    rOsoslarWriteTrap.sys.esrEl2 = esrForSysRegTrap .oslarEl1 true (x 1) ∧
    rOsoslarWriteOk.sys.oslarEl1 = 1 := by
  native_decide

theorem pmu_debug_read_write_semantics :
    let m0 := fpMachine .el0 0
    let s1 := writeSysReg m0 .pmcntensetEl0 0x5
    let s2 := writeSysReg s1 .pmcntenclrEl0 0x1
    let s3 := writeSysReg m0 .pmintensetEl1 0x9
    let s4 := writeSysReg s3 .pmintenclrEl1 0x1
    let s5 := writeSysReg m0 .pmovssetEl0 0x3
    let s6 := writeSysReg s5 .pmovsclrEl0 0x2
    let s7 := writeSysReg m0 .pmccntrEl0 0x1122334455667788
    let s8 := writeSysReg s7 .pmccfiltrEl0 0x80000000
    let s9 := writeSysReg s8 .pmuserenrEl0 0x1
    let s10 := writeSysReg s9 .pmcrEl0 0x420
    let s11 := writeSysReg s10 .mdscrEl1 0x4002
    let s12 := writeSysReg s11 .osdlrEl1 7
    let s13 := writeSysReg s12 .dbgprcrEl1 0x1235
    readSysReg s2 .pmcntensetEl0 = 4 ∧
    readSysReg s2 .pmcntenclrEl0 = 4 ∧
    readSysReg s4 .pmintensetEl1 = 8 ∧
    readSysReg s4 .pmintenclrEl1 = 8 ∧
    readSysReg s6 .pmovssetEl0 = 1 ∧
    readSysReg s6 .pmovsclrEl0 = 1 ∧
    readSysReg s13 .pmccntrEl0 = 0x1122334455667788 ∧
    readSysReg s13 .pmccfiltrEl0 = 0x80000000 ∧
    readSysReg s13 .pmuserenrEl0 = 1 ∧
    readSysReg s13 .pmcrEl0 = 0xF820 ∧
    readSysReg s13 .mdscrEl1 = 0x4002 ∧
    readSysReg s13 .osdlrEl1 = 1 ∧
    readSysReg s13 .dbgprcrEl1 = 1 ∧
    readSysReg s13 .pmceid0El0 = 0 ∧
    readSysReg s13 .pmceid1El0 = 0 ∧
    readSysReg s13 .pmmirEl1 = 0 ∧
    readSysReg s13 .oslsrEl1 = 8 ∧
    readSysReg (writeSysReg s13 .pmselrEl0 0x3F) .pmselrEl0 = 0x1F := by
  native_decide
