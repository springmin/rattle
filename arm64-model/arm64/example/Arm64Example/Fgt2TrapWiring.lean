-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FGT2 active-low bit traps wired to concrete modeled HFG2/HDFG2
    target registers (mask/alias/PFAR/ERXGSR/RCWSMASK and PMU instruction
    counter/debug registers), FGT2 NV2 redirect offsets and end-to-end
    VNCR_EL2 memory redirection. -/

def fwBit (n : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat n

theorem fgt2_target_register_encodings :
    let regs : List (SysRegId × UInt32) :=
      [ (.pfarEl1, 0xD53860A0), (.erxgsrEl1, 0xD5385340)
      , (.rcwSmaskEl1, 0xD538D060), (.rcwMaskEl1, 0xD538D0C0)
      , (.cpacrmaskEl1, 0xD5381440)
      , (.sctlrMaskEl1, 0xD5381400), (.sctlr2MaskEl1, 0xD5381460)
      , (.tcrMaskEl1, 0xD5382740), (.tcr2MaskEl1, 0xD5382760)
      , (.cpacrAliasEl1, 0xD5381480), (.sctlrAliasEl1, 0xD53814C0)
      , (.sctlr2AliasEl1, 0xD53814E0), (.tcrAliasEl1, 0xD53827C0)
      , (.tcr2AliasEl1, 0xD53827E0), (.actlrMaskEl1, 0xD5381420)
      , (.actlrAliasEl1, 0xD53814A0), (.pmecrEl1, 0xD5389EA0)
      , (.pmiarEl1, 0xD5389EE0), (.pmicntrEl0, 0xD53B9400)
      , (.pmicfiltrEl0, 0xD53B9600), (.pmuacrEl1, 0xD5389E80)
      , (.mdselrEl1, 0xD5300440), (.mdstepopEl1, 0xD5300540) ]
    regs.all (fun p =>
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (encode (.msr p.1 (x 0)) = (p.2 &&& 0xFFDFFFFF)) &&
      decide (decode? (p.2 &&& 0xFFDFFFFF) = some (.msr p.1 (x 0)))) = true := by
  decide +kernel

def fwMachine (el : ExceptionLevel) (w : UInt32)
    (x1 : UInt64 := 0) (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (hfgrtr2 : UInt64 := 0) (hfgwtr2 : UInt64 := 0)
    (hdfgrtr2 : UInt64 := 0) (hdfgwtr2 : UInt64 := 0)
    (pmuserenr : UInt64 := 0) (pmuacr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             mdcrEl3 := mdcrEl3EnPm2Bit ||| mdcrEl3EbweBit |||
               mdcrEl3EnStepopBit,
             scrEl3 := scr ||| scrPfarenBit ||| scrSrmaskenBit |||
               scrRcwmaskenBit ||| scrHxenBit,
             hcrxEl2 := hcrxSrmaskenBit, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             hfgrtr2El2 := hfgrtr2, hfgwtr2El2 := hfgwtr2,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             pmuserenrEl0 := pmuserenr,
             fgt2 := { pmuacrEl1 := pmuacr },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fwRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem fgt2_nv2_redirect_offsets :
    let m := fwMachine .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)
    let m := { m with
      sys := { m.sys with
        hcrEl2 := hcrNvBit ||| hcrNv2Bit, vncrEl2 := 0x100000 } }
    nv2RedirectOffset? m .hdfgrtr2El2 = some 0x1A0 ∧
    nv2RedirectOffset? m .hdfgwtr2El2 = some 0x1B0 ∧
    nv2RedirectOffset? m .hfgrtr2El2 = some 0x2C0 ∧
    nv2RedirectOffset? m .hfgwtr2El2 = some 0x2C8 ∧
    nv2RedirectOffset? m .hfgitr2El2 = some 0x310 ∧
    nv2RedirectOffset? m .mdscrEl1 = some 0x158 ∧
    nv2RedirectAddress? m .hfgrtr2El2 = some 0x1002C0 ∧
    nv2RedirectAddress? m .hfgitr2El2 = some 0x100310 := by
  decide +kernel

theorem fgt2_nv2_mrs_redirect_read :
    let mrsHfgr2 := encode (.mrs (x 0) .hfgrtr2El2)
    let m0 := fwMachine .el1 mrsHfgr2 (hcr := hcrNvBit ||| hcrNv2Bit)
    let m := { m0 with
      cpu := { m0.cpu with
        mem := m0.cpu.mem.write64 0x1002C0 0x1122334455667788 }
      sys := { m0.sys with vncrEl2 := 0x100000, hfgrtr2El2 := 0x1234 } }
    let r := fwRun m
    r.cpu.getReg (x 0) = 0x1122334455667788 ∧
    r.cpu.pc = 0x2004 ∧
    r.sys.currentEl = .el1 ∧
    r.sys.hfgrtr2El2 = 0x1234 := by
  native_decide

theorem fgt2_hfg_active_low_register_traps :
    let mrsMask := encode (.mrs (x 0) .sctlrMaskEl1)
    let msrMask := encode (.msr .sctlrMaskEl1 (x 1))
    let mrsPfar := encode (.mrs (x 0) .pfarEl1)
    let msrPfar := encode (.msr .pfarEl1 (x 1))
    let mrsErxgsr := encode (.mrs (x 0) .erxgsrEl1)
    let msrErxgsr := encode (.msr .erxgsrEl1 (x 1))
    let mrsTcrAlias := encode (.mrs (x 0) .tcrAliasEl1)
    -- bit 4 is nSCTLRMASK_EL1: 0 traps, 1 suppresses trap
    let rMaskRTrap := fwRun (fwMachine .el1 mrsMask
      (scr := scrFgten2Bit) (hfgrtr2 := 0))
    let rMaskROk := fwRun (fwMachine .el1 mrsMask
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 4))
    let rMaskWTrap := fwRun (fwMachine .el1 msrMask (x1 := 0x55)
      (scr := scrFgten2Bit) (hfgwtr2 := 0))
    let rMaskWOk := fwRun (fwMachine .el1 msrMask (x1 := 0x55)
      (scr := scrFgten2Bit) (hfgwtr2 := fwBit 4))
    -- FGTEn2=0 or host EL0 disables FGT2 traps
    let rNoFgt2 := fwRun (fwMachine .el1 mrsMask
      (scr := scrFgtenBit) (hfgrtr2 := 0))
    -- PFAR_EL1 bit 0 read/write traps and storage
    let rPfarRTrap := fwRun (fwMachine .el1 mrsPfar
      (scr := scrFgten2Bit) (hfgrtr2 := 0))
    let rPfarWTrap := fwRun (fwMachine .el1 msrPfar (x1 := 0x1234)
      (scr := scrFgten2Bit) (hfgwtr2 := 0))
    let rPfarWOk := fwRun (fwMachine .el1 msrPfar (x1 := 0x1234)
      (scr := scrFgten2Bit) (hfgwtr2 := fwBit 0))
    -- ERXGSR_EL1 read bit 1 traps; write has no HFGWTR2 bit and is ignored
    let rErxReadTrap := fwRun (fwMachine .el1 mrsErxgsr
      (scr := scrFgten2Bit) (hfgrtr2 := 0))
    let rErxReadOk := fwRun (fwMachine .el1 mrsErxgsr
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 1))
    let rErxWrite := fwRun (fwMachine .el1 msrErxgsr (x1 := 0x77)
      (scr := scrFgten2Bit) (hfgwtr2 := 0))
    -- TCRALIAS_EL1 bit 11
    let rTcrAliasRTrap := fwRun (fwMachine .el1 mrsTcrAlias
      (scr := scrFgten2Bit) (hfgrtr2 := 0))
    let rTcrAliasROk := fwRun (fwMachine .el1 mrsTcrAlias
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 11))
    rMaskRTrap.sys.currentEl = .el2 ∧
    rMaskRTrap.cpu.pc = 0x800400 ∧
    rMaskRTrap.sys.esrEl2 = esrForSysRegTrap .sctlrMaskEl1 false (x 0) ∧
    rMaskROk.sys.currentEl = .el1 ∧ rMaskROk.cpu.pc = 0x2004 ∧
    rMaskWTrap.sys.currentEl = .el2 ∧
    rMaskWTrap.sys.esrEl2 = esrForSysRegTrap .sctlrMaskEl1 true (x 1) ∧
    rMaskWTrap.sys.fgt2.sctlrMaskEl1 = 0 ∧
    rMaskWOk.sys.currentEl = .el1 ∧
    rMaskWOk.sys.fgt2.sctlrMaskEl1 = 0x55 ∧
    rNoFgt2.sys.currentEl = .el1 ∧ rNoFgt2.cpu.pc = 0x2004 ∧
    rPfarRTrap.sys.currentEl = .el2 ∧
    rPfarRTrap.sys.esrEl2 = esrForSysRegTrap .pfarEl1 false (x 0) ∧
    rPfarWTrap.sys.currentEl = .el2 ∧
    rPfarWTrap.sys.esrEl2 = esrForSysRegTrap .pfarEl1 true (x 1) ∧
    rPfarWOk.sys.fgt2.pfarEl1 = 0x1234 ∧
    rErxReadTrap.sys.currentEl = .el2 ∧
    rErxReadTrap.sys.esrEl2 = esrForSysRegTrap .erxgsrEl1 false (x 0) ∧
    rErxReadOk.sys.currentEl = .el1 ∧ rErxReadOk.cpu.pc = 0x2004 ∧
    rErxWrite.sys.currentEl = .el1 ∧ rErxWrite.cpu.pc = 0x2004 ∧
    rErxWrite.sys.fgt2.erxgsrEl1 = 0 ∧
    rTcrAliasRTrap.sys.currentEl = .el2 ∧
    rTcrAliasRTrap.sys.esrEl2 = esrForSysRegTrap .tcrAliasEl1 false (x 0) ∧
    rTcrAliasROk.sys.currentEl = .el1 ∧
    rTcrAliasROk.cpu.pc = 0x2004 := by
  native_decide

theorem fgt2_hdf_active_low_pmu_debug_traps :
    let mrsPmecr := encode (.mrs (x 0) .pmecrEl1)
    let msrPmecr := encode (.msr .pmecrEl1 (x 1))
    let mrsPmicntr := encode (.mrs (x 0) .pmicntrEl0)
    let msrPmicfiltr := encode (.msr .pmicfiltrEl0 (x 1))
    let mrsPmuacr := encode (.mrs (x 0) .pmuacrEl1)
    let msrPmuacr := encode (.msr .pmuacrEl1 (x 1))
    let mrsMdselr := encode (.mrs (x 0) .mdselrEl1)
    let mrsMdstepop := encode (.mrs (x 0) .mdstepopEl1)
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    let rHostPmicntr := fwRun (fwMachine .el0 mrsPmicntr
      (scr := scrFgten2Bit) (hcr := hostHcr) (hdfgrtr2 := 0)
      (pmuserenr := 0x10) (pmuacr := 0x1FFFFFFFF))
    let rPmecrRTrap := fwRun (fwMachine .el1 mrsPmecr
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rPmecrROk := fwRun (fwMachine .el1 mrsPmecr
      (scr := scrFgten2Bit) (hdfgrtr2 := fwBit 0))
    let rPmecrWTrap := fwRun (fwMachine .el1 msrPmecr (x1 := 0x21)
      (scr := scrFgten2Bit) (hdfgwtr2 := 0))
    let rPmecrWOk := fwRun (fwMachine .el1 msrPmecr (x1 := 0x21)
      (scr := scrFgten2Bit) (hdfgwtr2 := fwBit 0))
    let rPmicntrTrap := fwRun (fwMachine .el0 mrsPmicntr
      (scr := scrFgten2Bit) (hdfgrtr2 := 0)
      (pmuserenr := 0x10) (pmuacr := 0x1FFFFFFFF))
    let rPmicntrOk := fwRun (fwMachine .el0 mrsPmicntr
      (scr := scrFgten2Bit) (hdfgrtr2 := fwBit 2)
      (pmuserenr := 0x10) (pmuacr := 0x1FFFFFFFF))
    let rPmicfiltrWTrap := fwRun (fwMachine .el0 msrPmicfiltr (x1 := 0x3)
      (scr := scrFgten2Bit) (hdfgwtr2 := 0)
      (pmuserenr := 0x10) (pmuacr := 0x1FFFFFFFF))
    let rPmicfiltrWOk := fwRun (fwMachine .el0 msrPmicfiltr (x1 := 0x3)
      (scr := scrFgten2Bit) (hdfgwtr2 := fwBit 3)
      (pmuserenr := 0x10) (pmuacr := 0x1FFFFFFFF))
    let rPmuacrRTrap := fwRun (fwMachine .el1 mrsPmuacr
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rPmuacrWTrap := fwRun (fwMachine .el1 msrPmuacr (x1 := 0x11)
      (scr := scrFgten2Bit) (hdfgwtr2 := 0))
    let rPmuacrWOk := fwRun (fwMachine .el1 msrPmuacr (x1 := 0x11)
      (scr := scrFgten2Bit) (hdfgwtr2 := fwBit 4))
    let rMdselrTrap := fwRun (fwMachine .el1 mrsMdselr
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rMdselrOk := fwRun (fwMachine .el1 mrsMdselr
      (scr := scrFgten2Bit) (hdfgrtr2 := fwBit 5))
    let rMdstepTrap := fwRun (fwMachine .el1 mrsMdstepop
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rMdstepOk := fwRun (fwMachine .el1 mrsMdstepop
      (scr := scrFgten2Bit) (hdfgrtr2 := fwBit 23))
    rPmecrRTrap.sys.currentEl = .el2 ∧
    rPmecrRTrap.sys.esrEl2 = esrForSysRegTrap .pmecrEl1 false (x 0) ∧
    rPmecrROk.sys.currentEl = .el1 ∧ rPmecrROk.cpu.pc = 0x2004 ∧
    rPmecrWTrap.sys.currentEl = .el2 ∧
    rPmecrWTrap.sys.esrEl2 = esrForSysRegTrap .pmecrEl1 true (x 1) ∧
    rPmecrWOk.sys.currentEl = .el1 ∧
    rPmecrWOk.sys.fgt2.pmecrEl1 = 0x21 ∧
    rPmicntrTrap.sys.currentEl = .el2 ∧
    rPmicntrTrap.sys.esrEl2 = esrForSysRegTrap .pmicntrEl0 false (x 0) ∧
    rPmicntrOk.sys.currentEl = .el0 ∧ rPmicntrOk.cpu.pc = 0x2004 ∧
    rPmicfiltrWTrap.sys.currentEl = .el2 ∧
    rPmicfiltrWTrap.sys.esrEl2 =
      esrForSysRegTrap .pmicfiltrEl0 true (x 1) ∧
    rPmicfiltrWOk.sys.currentEl = .el0 ∧
    rPmicfiltrWOk.sys.fgt2.pmicfiltrEl0 = 0x3 ∧
    rPmuacrRTrap.sys.currentEl = .el2 ∧
    rPmuacrRTrap.sys.esrEl2 = esrForSysRegTrap .pmuacrEl1 false (x 0) ∧
    rPmuacrWTrap.sys.currentEl = .el2 ∧
    rPmuacrWTrap.sys.esrEl2 = esrForSysRegTrap .pmuacrEl1 true (x 1) ∧
    rPmuacrWOk.sys.fgt2.pmuacrEl1 = 0x11 ∧
    rMdselrTrap.sys.currentEl = .el2 ∧
    rMdselrTrap.sys.esrEl2 = esrForSysRegTrap .mdselrEl1 false (x 0) ∧
    rMdselrOk.sys.currentEl = .el1 ∧ rMdselrOk.cpu.pc = 0x2004 ∧
    rMdstepTrap.sys.currentEl = .el2 ∧
    rMdstepTrap.sys.esrEl2 = esrForSysRegTrap .mdstepopEl1 false (x 0) ∧
    rMdstepOk.sys.currentEl = .el1 ∧ rMdstepOk.cpu.pc = 0x2004 ∧
    rHostPmicntr.sys.currentEl = .el0 ∧ rHostPmicntr.cpu.pc = 0x2004 := by
  native_decide

theorem fgt2_bit_separation_and_fgt1_isolation :
    let mrsMask := encode (.mrs (x 0) .sctlrMaskEl1)
    let mrsSctlr := encode (.mrs (x 0) .sctlrEl1)
    -- FGT1 bit 29 does not trap an FGT2-only target register
    let rFgt1Only := fwRun (fwMachine .el1 mrsMask
      (scr := scrFgtenBit) (hfgrtr := fwBit 29))
    -- FGT2 bit 4 does not trap an FGT1 target register
    let rFgt2Only := fwRun (fwMachine .el1 mrsSctlr
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 4))
    -- Without FGTEn2, FGT2 active-low bit does not trap; with FGTEn2 it does
    let rNoEn2 := fwRun (fwMachine .el1 (encode (.mrs (x 0) .pfarEl1))
      (scr := scrFgtenBit) (hfgrtr2 := 0))
    let rEn2 := fwRun (fwMachine .el1 (encode (.mrs (x 0) .pfarEl1))
      (scr := scrFgten2Bit) (hfgrtr2 := 0))
    rFgt1Only.sys.currentEl = .el1 ∧ rFgt1Only.cpu.pc = 0x2004 ∧
    rFgt2Only.sys.currentEl = .el1 ∧ rFgt2Only.cpu.pc = 0x2004 ∧
    rNoEn2.sys.currentEl = .el1 ∧ rNoEn2.cpu.pc = 0x2004 ∧
    rEn2.sys.currentEl = .el2 ∧ rEn2.cpu.pc = 0x800400 ∧
    rEn2.sys.esrEl2 = esrForSysRegTrap .pfarEl1 false (x 0) := by
  native_decide

theorem fgt2_target_storage_semantics :
    let m0 := fwMachine .el1 0
    let s1 := writeSysReg m0 .pfarEl1 0x1122334455667788
    let s2 := writeSysReg s1 .sctlrMaskEl1 0xDEADBEEF
    let s3 := writeSysReg s2 .cpacrAliasEl1 0x1234
    let s4 := writeSysReg s3 .pmicntrEl0 0x99
    let s5 := writeSysReg s4 .mdstepopEl1 0x77
    let s6 := writeSysReg s5 .erxgsrEl1 0x55
    readSysReg s6 .pfarEl1 = 0x1122334455667788 ∧
    readSysReg s6 .sctlrMaskEl1 = 0xDEADBEEF ∧
    readSysReg s6 .cpacrAliasEl1 = 0x1234 ∧
    readSysReg s6 .pmicntrEl0 = 0x99 ∧
    readSysReg s6 .mdstepopEl1 = 0x77 ∧
    readSysReg s6 .erxgsrEl1 = 0 := by
  native_decide

theorem fgt2_pfaren_trap_priority :
    let mrsPfar := encode (.mrs (x 0) .pfarEl1)
    let base := fwMachine .el1 mrsPfar (scr := scrFgten2Bit)
    let pfarOff := { base with
      sys := { base.sys with scrEl3 := scrFgten2Bit } }
    let pfarOn := fwMachine .el1 mrsPfar
      (scr := scrFgten2Bit ||| scrPfarenBit) (hfgrtr2 := fwBit 0)
    let fgt2Traps := fwRun pfarOff
    let fgt2AllowsScrTraps :=
      let m := { pfarOff with
        sys := { pfarOff.sys with hfgrtr2El2 := fwBit 0 } }
      fwRun m
    let allowed := fwRun pfarOn
    fgt2Traps.sys.currentEl = .el2 ∧
    fgt2Traps.sys.esrEl2 = esrForSysRegTrap .pfarEl1 false (x 0) ∧
    fgt2AllowsScrTraps.sys.currentEl = .el3 ∧
    fgt2AllowsScrTraps.cpu.pc = 0x600400 ∧
    fgt2AllowsScrTraps.sys.esrEl3 = esrForSysRegTrap .pfarEl1 false (x 0) ∧
    allowed.sys.currentEl = .el1 ∧ allowed.cpu.pc = 0x2004 := by
  native_decide

theorem fgt2_srmasken_trap_priority :
    let mrsMask := encode (.mrs (x 0) .sctlrMaskEl1)
    let base := fwMachine .el1 mrsMask
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 4)
    let hcrxOff := { base with
      sys := { base.sys with hcrxEl2 := 0 } }
    let hcrxOffTrap := fwRun hcrxOff
    let scrOff := { base with
      sys := { base.sys with
        scrEl3 := scrFgten2Bit ||| scrPfarenBit ||| scrHxenBit } }
    let scrOffFgtAllows := fwRun scrOff
    let fgtOverridesScr :=
      let m := { scrOff with
        sys := { scrOff.sys with hfgrtr2El2 := 0 } }
      fwRun m
    let allAllow := fwRun base
    hcrxOffTrap.sys.currentEl = .el2 ∧
    hcrxOffTrap.sys.esrEl2 = esrForSysRegTrap .sctlrMaskEl1 false (x 0) ∧
    scrOffFgtAllows.sys.currentEl = .el3 ∧
    scrOffFgtAllows.cpu.pc = 0x600400 ∧
    scrOffFgtAllows.sys.esrEl3 =
      esrForSysRegTrap .sctlrMaskEl1 false (x 0) ∧
    fgtOverridesScr.sys.currentEl = .el2 ∧
    fgtOverridesScr.sys.esrEl2 =
      esrForSysRegTrap .sctlrMaskEl1 false (x 0) ∧
    allAllow.sys.currentEl = .el1 ∧ allAllow.cpu.pc = 0x2004 := by
  native_decide

theorem fgt2_rcwmasken_trap_priority :
    let mrsRcw := encode (.mrs (x 0) .rcwSmaskEl1)
    let allowBase := fwMachine .el1 mrsRcw
      (scr := scrFgten2Bit) (hfgrtr2 := fwBit 2)
    let scrOff := { allowBase with
      sys := { allowBase.sys with
        scrEl3 := scrFgten2Bit ||| scrPfarenBit ||| scrSrmaskenBit |||
          scrHxenBit } }
    let scrOffFgtAllows := fwRun scrOff
    let fgtOverridesScr := fwRun
      (fwMachine .el1 mrsRcw (scr := scrFgten2Bit) (hfgrtr2 := 0))
    let allAllow := fwRun allowBase
    scrOffFgtAllows.sys.currentEl = .el3 ∧
    scrOffFgtAllows.cpu.pc = 0x600400 ∧
    scrOffFgtAllows.sys.esrEl3 =
      esrForSysRegTrap .rcwSmaskEl1 false (x 0) ∧
    fgtOverridesScr.sys.currentEl = .el2 ∧
    fgtOverridesScr.sys.esrEl2 =
      esrForSysRegTrap .rcwSmaskEl1 false (x 0) ∧
    allAllow.sys.currentEl = .el1 ∧ allAllow.cpu.pc = 0x2004 := by
  native_decide
