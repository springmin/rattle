-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FGT fine-grained traps: HFGRTR_EL2/HFGWTR_EL2/HDFGRTR_EL2/
    HDFGWTR_EL2/HFGITR_EL2 MRS/MSR encodings, field masks, SCR_EL3.FGTEn
    access control, HFGRTR/HFGWTR system-register traps, HFGITR_EL2 traps for
    SVC/ERET/DCZVA/TLBI/cache maintenance, and NV2 redirect offsets. -/

theorem fgt_sysreg_encodings :
    encode (.mrs (x 0) .hfgrtrEl2) = 0xD53C1180 ∧
    encode (.msr .hfgrtrEl2 (x 1)) = 0xD51C1181 ∧
    encode (.mrs (x 5) .hfgwtrEl2) = 0xD53C11A5 ∧
    encode (.msr .hfgwtrEl2 (x 2)) = 0xD51C11A2 ∧
    encode (.mrs (x 3) .hdfgrtrEl2) = 0xD53C3183 ∧
    encode (.msr .hdfgrtrEl2 (x 4)) = 0xD51C3184 ∧
    encode (.mrs (x 6) .hdfgwtrEl2) = 0xD53C31A6 ∧
    encode (.msr .hdfgwtrEl2 (x 7)) = 0xD51C31A7 ∧
    encode (.mrs (x 8) .hfgitrEl2) = 0xD53C11C8 ∧
    encode (.msr .hfgitrEl2 (x 9)) = 0xD51C11C9 ∧
    decode? 0xD53C1180 = some (.mrs (x 0) .hfgrtrEl2) ∧
    decode? 0xD51C11A1 = some (.msr .hfgwtrEl2 (x 1)) ∧
    decode? 0xD53C31A0 = some (.mrs (x 0) .hdfgwtrEl2) ∧
    decode? 0xD51C11C0 = some (.msr .hfgitrEl2 (x 0)) ∧
    sysRegClass .hfgrtrEl2 = .el2 ∧
    sysRegClass .hfgwtrEl2 = .el2 ∧
    sysRegClass .hdfgrtrEl2 = .el2 ∧
    sysRegClass .hdfgwtrEl2 = .el2 ∧
    sysRegClass .hfgitrEl2 = .el2 := by
  decide +kernel

def fgtMachine (el : ExceptionLevel) (w : UInt32)
    (x1 : UInt64 := 0) (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fgtRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem fgt_registers_reset_masks_and_rw :
    let allOnes := (0xFFFFFFFFFFFFFFFF : UInt64)
    let rReset := fgtRun (fgtMachine .el3 (encode (.mrs (x 0) .hfgrtrEl2)))
    let m0 := fgtMachine .el3 0
    let wHfgr := fgtRun (fgtMachine .el3
      (encode (.msr .hfgrtrEl2 (x 1))) allOnes)
    let wHfgw := fgtRun (fgtMachine .el3
      (encode (.msr .hfgwtrEl2 (x 1))) allOnes)
    let wHdfgr := fgtRun (fgtMachine .el3
      (encode (.msr .hdfgrtrEl2 (x 1))) allOnes)
    let wHdfgw := fgtRun (fgtMachine .el3
      (encode (.msr .hdfgwtrEl2 (x 1))) allOnes)
    let wHfgi := fgtRun (fgtMachine .el3
      (encode (.msr .hfgitrEl2 (x 1))) allOnes)
    let readHfgw := readSysReg
      { m0 with sys := { m0.sys with hfgwtrEl2 := wHfgw.sys.hfgwtrEl2 } }
      .hfgwtrEl2
    rReset.cpu.getReg (x 0) = 0 ∧ rReset.cpu.pc = 0x2004 ∧
    wHfgr.sys.hfgrtrEl2 = 0xFFF7FFFFFFFFFFFF ∧
    wHfgr.cpu.pc = 0x2004 ∧
    wHfgw.sys.hfgwtrEl2 = 0xFFF7BAFFE9DB39FB ∧
    wHdfgr.sys.hdfgrtrEl2 = 0xFFFDFB3FFFCFFEFF ∧
    wHdfgw.sys.hdfgwtrEl2 = 0x73F7763BBFBFFDBF ∧
    wHfgi.sys.hfgitrEl2 = 0xDFFFFFFFFFFFFFFF ∧
    readHfgw = 0xFFF7BAFFE9DB39FB ∧
    hfgrtrEl2ValidMask = 0xFFF7FFFFFFFFFFFF ∧
    hfgwtrEl2ValidMask = 0xFFF7BAFFE9DB39FB ∧
    hdfgrtrEl2ValidMask = 0xFFFDFB3FFFCFFEFF ∧
    hdfgwtrEl2ValidMask = 0x73F7763BBFBFFDBF ∧
    hfgitrEl2ValidMask = 0xDFFFFFFFFFFFFFFF := by
  native_decide

theorem fgt_register_access_control :
    let mrsHfgr := encode (.mrs (x 0) .hfgrtrEl2)
    let msrHfgw := encode (.msr .hfgwtrEl2 (x 1))
    let mrsHfgw := encode (.mrs (x 0) .hfgwtrEl2)
    -- EL2 with SCR_EL3.FGTEn=0 traps to EL3
    let el2NoEn := fgtRun (fgtMachine .el2 mrsHfgr)
    let el2WriteNoEn := fgtRun (fgtMachine .el2 msrHfgw 0x1F9)
    -- EL2 with FGTEn=1 permits read/write
    let el2EnWrite := fgtRun (fgtMachine .el2 msrHfgw 0x1F9
      (scr := scrFgtenBit))
    let el2EnRead := fgtRun (fgtMachine .el2 mrsHfgw
      (scr := scrFgtenBit) (hfgwtr := 0x1F9))
    -- EL3 is not gated by FGTEn
    let el3Write := fgtRun (fgtMachine .el3 msrHfgw 0x1F9)
    -- EL0/EL1 accesses trap to EL2
    let el1Read := fgtRun (fgtMachine .el1 mrsHfgr
      (scr := scrFgtenBit))
    let el0Read := fgtRun (fgtMachine .el0 mrsHfgr
      (scr := scrFgtenBit))
    el2NoEn.sys.currentEl = .el3 ∧
    el2NoEn.cpu.pc = 0x600400 ∧
    el2NoEn.sys.esrEl3 = esrForSysRegTrap .hfgrtrEl2 false (x 0) ∧
    el2WriteNoEn.sys.currentEl = .el3 ∧
    el2WriteNoEn.sys.esrEl3 = esrForSysRegTrap .hfgwtrEl2 true (x 1) ∧
    el2WriteNoEn.sys.hfgwtrEl2 = 0 ∧
    el2EnWrite.sys.currentEl = .el2 ∧
    el2EnWrite.cpu.pc = 0x2004 ∧
    el2EnWrite.sys.hfgwtrEl2 = 0x1F9 ∧
    el2EnRead.cpu.getReg (x 0) = 0x1F9 ∧
    el2EnRead.cpu.pc = 0x2004 ∧
    el3Write.sys.hfgwtrEl2 = 0x1F9 ∧
    el3Write.cpu.pc = 0x2004 ∧
    el1Read.sys.currentEl = .el2 ∧
    el1Read.cpu.pc = 0x800400 ∧
    el1Read.sys.esrEl2 = esrForSysRegTrap .hfgrtrEl2 false (x 0) ∧
    el1Read.sys.spsrEl2.el = .el1 ∧
    el0Read.sys.currentEl = .el2 ∧
    el0Read.sys.esrEl2 = esrForSysRegTrap .hfgrtrEl2 false (x 0) ∧
    el0Read.sys.spsrEl2.el = .el0 := by
  native_decide

theorem fgt_hfgrtr_hfgwtr_register_traps :
    let sctlrBit := (1 : UInt64) <<< 29
    let tpidrBit := (1 : UInt64) <<< 35
    let lorBit := (1 : UInt64) <<< 23
    let mrsSctlr := encode (.mrs (x 0) .sctlrEl1)
    let msrSctlr := encode (.msr .sctlrEl1 (x 1))
    let mrsTpidr0 := encode (.mrs (x 0) .tpidrEl0)
    let msrTpidr0 := encode (.msr .tpidrEl0 (x 1))
    let mrsLor := encode (.mrs (x 0) .lorSaEl1)
    -- read trap: EL1 MRS SCTLR_EL1 to EL2
    let rReadTrap := fgtRun (fgtMachine .el1 mrsSctlr
      (scr := scrFgtenBit) (hfgrtr := sctlrBit))
    -- no trap when bit clear
    let rReadOk := fgtRun (fgtMachine .el1 mrsSctlr
      (scr := scrFgtenBit))
    -- write trap: EL1 MSR SCTLR_EL1 to EL2, no write performed
    let rWriteTrap := fgtRun (fgtMachine .el1 msrSctlr (x1 := 5)
      (scr := scrFgtenBit) (hfgwtr := sctlrBit))
    let rWriteOk := fgtRun (fgtMachine .el1 msrSctlr (x1 := 5)
      (scr := scrFgtenBit))
    -- EL0 TPIDR_EL0 read/write HFGRTR/HFGWTR bit 35 traps to EL2
    let rEl0ReadTrap := fgtRun (fgtMachine .el0 mrsTpidr0
      (scr := scrFgtenBit) (hfgrtr := tpidrBit))
    let rEl0WriteTrap := fgtRun (fgtMachine .el0 msrTpidr0 (x1 := 0x77)
      (scr := scrFgtenBit) (hfgwtr := tpidrBit))
    let rEl0WriteOk := fgtRun (fgtMachine .el0 msrTpidr0 (x1 := 0x77)
      (scr := scrFgtenBit))
    -- FGT disabled by SCR_EL3.FGTEn=0: HFGRTR bit is ignored
    let rDisabled := fgtRun (fgtMachine .el1 mrsSctlr
      (hfgrtr := sctlrBit))
    -- host EL0 (E2H&TGE) is excluded from fine-grained traps
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    let rHostEl0 := fgtRun (fgtMachine .el0 mrsTpidr0
      (scr := scrFgtenBit) (hcr := hostHcr) (hfgrtr := tpidrBit))
    -- FGT trap to EL2 takes priority over SCR_EL3.TLOR trap to EL3
    let rPriTrap := fgtRun (fgtMachine .el1 mrsLor
      (scr := scrFgtenBit ||| scrTlorBit) (hfgrtr := lorBit))
    let rPriEl3 := fgtRun (fgtMachine .el1 mrsLor
      (scr := scrFgtenBit ||| scrTlorBit))
    rReadTrap.sys.currentEl = .el2 ∧ rReadTrap.cpu.pc = 0x800400 ∧
    rReadTrap.sys.elrEl2 = 0x2004 ∧
    rReadTrap.sys.esrEl2 = esrForSysRegTrap .sctlrEl1 false (x 0) ∧
    rReadTrap.cpu.getReg (x 0) = 0 ∧
    rReadOk.sys.currentEl = .el1 ∧ rReadOk.cpu.pc = 0x2004 ∧
    rWriteTrap.sys.currentEl = .el2 ∧ rWriteTrap.cpu.pc = 0x800400 ∧
    rWriteTrap.sys.esrEl2 = esrForSysRegTrap .sctlrEl1 true (x 1) ∧
    rWriteTrap.sys.sctlrEl1 = 0 ∧
    rWriteOk.sys.sctlrEl1 = 5 ∧ rWriteOk.cpu.pc = 0x2004 ∧
    rEl0ReadTrap.sys.currentEl = .el2 ∧ rEl0ReadTrap.cpu.pc = 0x800400 ∧
    rEl0ReadTrap.sys.esrEl2 = esrForSysRegTrap .tpidrEl0 false (x 0) ∧
    rEl0WriteTrap.sys.currentEl = .el2 ∧
    rEl0WriteTrap.sys.esrEl2 = esrForSysRegTrap .tpidrEl0 true (x 1) ∧
    rEl0WriteTrap.sys.tpidrEl0 = 0 ∧
    rEl0WriteOk.sys.currentEl = .el0 ∧
    rEl0WriteOk.sys.tpidrEl0 = 0x77 ∧
    rDisabled.sys.currentEl = .el1 ∧ rDisabled.cpu.pc = 0x2004 ∧
    rHostEl0.sys.currentEl = .el0 ∧ rHostEl0.cpu.pc = 0x2004 ∧
    rPriTrap.sys.currentEl = .el2 ∧
    rPriTrap.sys.esrEl2 = esrForSysRegTrap .lorSaEl1 false (x 0) ∧
    rPriEl3.sys.currentEl = .el3 ∧
    rPriEl3.sys.esrEl3 = esrForSysRegTrap .lorSaEl1 false (x 0) := by
  native_decide

theorem fgt_hfgitr_svc_eret_traps :
    let svcBitEl1 := (1 : UInt64) <<< 53
    let svcBitEl0 := (1 : UInt64) <<< 52
    let eretBit := (1 : UInt64) <<< 51
    let svcInstr := encode (.svc 0x1234)
    let eretInstr := encode .eret
    let svcEl1Trap := fgtRun (fgtMachine .el1 svcInstr
      (scr := scrFgtenBit) (hfgitr := svcBitEl1))
    let svcEl1NoBit := fgtRun (fgtMachine .el1 svcInstr
      (scr := scrFgtenBit) (hfgitr := svcBitEl0))
    let svcEl1Disabled := fgtRun (fgtMachine .el1 svcInstr
      (hfgitr := svcBitEl1))
    let svcEl0Trap := fgtRun (fgtMachine .el0 svcInstr
      (scr := scrFgtenBit) (hfgitr := svcBitEl0))
    let eretTrap := fgtRun (fgtMachine .el1 eretInstr
      (scr := scrFgtenBit) (hfgitr := eretBit))
    let mEretOk := fgtMachine .el1 eretInstr (scr := scrFgtenBit)
    let mEretOk := { mEretOk with
      sys := { mEretOk.sys with
        spsrEl1 := { el := .el0 }, elrEl1 := 0x3000 } }
    let eretOk := fgtRun mEretOk
    svcEl1Trap.sys.currentEl = .el2 ∧ svcEl1Trap.cpu.pc = 0x800400 ∧
    svcEl1Trap.sys.elrEl2 = 0x2004 ∧
    svcEl1Trap.sys.esrEl2 = esrForSvc 0x1234 ∧
    svcEl1Trap.sys.spsrEl2.el = .el1 ∧
    svcEl1NoBit.sys.currentEl = .el1 ∧
    svcEl1NoBit.cpu.pc = 0x400000 ∧
    svcEl1NoBit.sys.esrEl1 = esrForSvc 0x1234 ∧
    svcEl1Disabled.sys.currentEl = .el1 ∧
    svcEl1Disabled.cpu.pc = 0x400000 ∧
    svcEl0Trap.sys.currentEl = .el2 ∧ svcEl0Trap.cpu.pc = 0x800400 ∧
    svcEl0Trap.sys.esrEl2 = esrForSvc 0x1234 ∧
    svcEl0Trap.sys.spsrEl2.el = .el0 ∧
    eretTrap.sys.currentEl = .el2 ∧ eretTrap.cpu.pc = 0x800400 ∧
    eretTrap.sys.elrEl2 = 0x2000 ∧
    eretTrap.sys.esrEl2 = esrForEretTrap ∧
    eretTrap.sys.spsrEl2.el = .el1 ∧
    eretOk.sys.currentEl = .el0 ∧ eretOk.cpu.pc = 0x3000 := by
  native_decide

theorem fgt_hfgitr_dczva_tlbi_cache_traps :
    let dczvaInstr := encode (.vFp (.misc (.dcZva (x 1))))
    let tlbiVmalle := encode (.vFp (.misc (.tlbi false false (x 31))))
    let tlbiVae1Is := encode (.vFp (.misc (.tlbi true true (x 1))))
    let tlbiAside1 := encode (.vFp (.misc (.tlbiOp 2 false (x 2))))
    let dcCvac := encode (.vFp (.misc (.dcSetWay 4 (x 1))))
    let dcIvsw := encode (.vFp (.misc (.dcSetWay 0 (x 1))))
    let mDczva := fgtMachine .el1 dczvaInstr (scr := scrFgtenBit)
      (hfgitr := (1 : UInt64) <<< 11)
    let mDczva := { mDczva with
      cpu := { mDczva.cpu with
        regs := mDczva.cpu.regs.set (x 1) 0x3000,
        mem := (mDczva.cpu.mem.write64 0x3000 0xAAAAAAAAAAAAAAAA).write64
          0x3038 0x5555555555555555 } }
    let rDczva := fgtRun mDczva
    let rDczvaOff := fgtRun (fgtMachine .el1 dczvaInstr
      (scr := scrFgtenBit))
    let rTlbiVmalle := fgtRun (fgtMachine .el1 tlbiVmalle
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 42))
    let rTlbiVmalleOff := fgtRun (fgtMachine .el1 tlbiVmalle
      (scr := scrFgtenBit))
    let rTlbiVaeIs := fgtRun (fgtMachine .el1 tlbiVae1Is
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 29))
    let rTlbiAside := fgtRun (fgtMachine .el1 tlbiAside1
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 44))
    let rDcCvac := fgtRun (fgtMachine .el1 dcCvac
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 54))
    let rDcIvsw := fgtRun (fgtMachine .el1 dcIvsw
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 4))
    let rDcCvacOff := fgtRun (fgtMachine .el1 dcCvac
      (scr := scrFgtenBit))
    rDczva.sys.currentEl = .el2 ∧ rDczva.cpu.pc = 0x800400 ∧
    rDczva.sys.elrEl2 = 0x2004 ∧
    rDczva.sys.esrEl2 = esrForDcZvaTrap (x 1) ∧
    rDczva.cpu.mem.read64 0x3000 = 0xAAAAAAAAAAAAAAAA ∧
    rDczva.cpu.mem.read64 0x3038 = 0x5555555555555555 ∧
    rDczvaOff.sys.currentEl = .el1 ∧ rDczvaOff.cpu.pc = 0x2004 ∧
    rDczvaOff.cpu.mem.read64 0x3000 = 0 ∧
    rTlbiVmalle.sys.currentEl = .el2 ∧
    rTlbiVmalle.sys.esrEl2 = esrForTlbiTrap false false (x 31) ∧
    rTlbiVmalleOff.sys.currentEl = .el1 ∧
    rTlbiVmalleOff.cpu.pc = 0x2004 ∧
    rTlbiVaeIs.sys.currentEl = .el2 ∧
    rTlbiVaeIs.sys.esrEl2 = esrForTlbiTrap true true (x 1) ∧
    rTlbiAside.sys.currentEl = .el2 ∧
    rTlbiAside.sys.esrEl2 = esrForTlbiOpTrap 2 false (x 2) ∧
    rDcCvac.sys.currentEl = .el2 ∧
    rDcCvac.sys.esrEl2 = esrForDcCacheTrap 4 (x 1) ∧
    rDcIvsw.sys.currentEl = .el2 ∧
    rDcIvsw.sys.esrEl2 = esrForDcSetWayTrap 0 (x 1) ∧
    rDcCvacOff.sys.currentEl = .el1 ∧ rDcCvacOff.cpu.pc = 0x2004 := by
  native_decide

theorem fgt_nv2_redirect_offsets :
    let m := { (fgtMachine .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)) with
      sys := { (fgtMachine .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)).sys with
        hcrEl2 := hcrNvBit ||| hcrNv2Bit, vncrEl2 := 0x100000 } }
    nv2RedirectOffset? m .hfgrtrEl2 = some 0x1B8 ∧
    nv2RedirectOffset? m .hfgwtrEl2 = some 0x1C0 ∧
    nv2RedirectOffset? m .hfgitrEl2 = some 0x1C8 ∧
    nv2RedirectOffset? m .hdfgrtrEl2 = some 0x1D0 ∧
    nv2RedirectOffset? m .hdfgwtrEl2 = some 0x1D8 ∧
    scrFgtenBit = 0x08000000 := by
  decide +kernel

theorem fgt_hfgitr_bit_helpers :
    tlbiFgtBit false false = 42 ∧ tlbiFgtBit true false = 43 ∧
    tlbiFgtBit false true = 28 ∧ tlbiFgtBit true true = 29 ∧
    tlbiOpFgtBit 2 false = 44 ∧ tlbiOpFgtBit 2 true = 30 ∧
    tlbiOpFgtBit 3 false = 45 ∧ tlbiOpFgtBit 3 true = 31 ∧
    tlbiOpFgtBit 5 false = 46 ∧ tlbiOpFgtBit 5 true = 32 ∧
    tlbiOpFgtBit 7 false = 47 ∧ tlbiOpFgtBit 7 true = 33 ∧
    dcCacheFgtBit 0 = 4 ∧ dcCacheFgtBit 1 = 5 ∧ dcCacheFgtBit 2 = 6 ∧
    dcCacheFgtBit 3 = 3 ∧ dcCacheFgtBit 4 = 54 ∧ dcCacheFgtBit 5 = 7 ∧
    dcCacheFgtBit 6 = 10 ∧ dcCacheFgtBit 7 = 8 ∧ dcCacheFgtBit 8 = 9 ∧
    dcCacheFgtBit 9 = 2 ∧ dcCacheFgtBit 10 = 1 ∧ dcCacheFgtBit 11 = 0 := by
  decide +kernel
