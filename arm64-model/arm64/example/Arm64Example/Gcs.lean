-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_GCS: Guarded Control Stack control/pointer registers, GCSSTR/
    GCSSTTR, GCSPUSHM/PUSHX, GCSPOPM/POPX/POPCX, GCSSS1/GCSSS2, GCSB,
    GCSFail (EC=0x2D) data-check/STR/EXLOCK syndromes, enable and FGT traps,
    VHE redirection, and PSTATE.EXLOCK exception-entry/ERET handling. -/

abbrev gcsInstr (op : GcsOp) : Instr :=
  .vFp (.misc (.smeZtOp (.gcs op)))

def gcsInstrSamples : List (Instr × UInt32) :=
  [ (gcsInstr .barrier, 0xD503227F)
  , (gcsInstr (.str false (x 0) (x 1)), 0xD91F0C20)
  , (gcsInstr (.str false (x 2) (x 3)), 0xD91F0C62)
  , (gcsInstr (.str true (x 0) (x 1)), 0xD91F1C20)
  , (gcsInstr (.str true (x 4) (x 5)), 0xD91F1CA4)
  , (gcsInstr (.pushm (x 0)), 0xD50B7700)
  , (gcsInstr (.pushm (x 1)), 0xD50B7701)
  , (gcsInstr .pushx, 0xD508779F)
  , (gcsInstr .popx, 0xD50877DF)
  , (gcsInstr .popcx, 0xD50877BF)
  , (gcsInstr (.popm (x 0)), 0xD52B7720)
  , (gcsInstr (.popm (x 1)), 0xD52B7721)
  , (gcsInstr (.ss1 (x 0)), 0xD50B7740)
  , (gcsInstr (.ss1 (x 1)), 0xD50B7741)
  , (gcsInstr (.ss2 (x 0)), 0xD52B7760)
  , (gcsInstr (.ss2 (x 1)), 0xD52B7761)
  ]

def gcsSysRegSamples : List (Instr × UInt32) :=
  [ (.mrs (x 0) .gcscre0El1, 0xD5382540)
  , (.msr .gcscre0El1 (x 1), 0xD5182541)
  , (.mrs (x 0) .gcscrEl1, 0xD5382500)
  , (.msr .gcscrEl1 (x 1), 0xD5182501)
  , (.mrs (x 0) .gcscrEl2, 0xD53C2500)
  , (.msr .gcscrEl2 (x 1), 0xD51C2501)
  , (.mrs (x 0) .gcscrEl3, 0xD53E2500)
  , (.msr .gcscrEl3 (x 1), 0xD51E2501)
  , (.mrs (x 0) .gcsprEl0, 0xD53B2520)
  , (.msr .gcsprEl0 (x 1), 0xD51B2521)
  , (.mrs (x 0) .gcsprEl1, 0xD5382520)
  , (.msr .gcsprEl1 (x 1), 0xD5182521)
  , (.mrs (x 0) .gcsprEl2, 0xD53C2520)
  , (.msr .gcsprEl2 (x 1), 0xD51C2521)
  , (.mrs (x 0) .gcsprEl3, 0xD53E2520)
  , (.msr .gcsprEl3 (x 1), 0xD51E2521)
  ]

theorem gcs_encodings :
    gcsInstrSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    gcsSysRegSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0xD503227F = some (gcsInstr .barrier) ∧
    decode? 0xD91F0C20 = some (gcsInstr (.str false (x 0) (x 1))) ∧
    decode? 0xD91F1CA4 = some (gcsInstr (.str true (x 4) (x 5))) ∧
    decode? 0xD50B7701 = some (gcsInstr (.pushm (x 1))) ∧
    decode? 0xD508779F = some (gcsInstr .pushx) ∧
    decode? 0xD50877DF = some (gcsInstr .popx) ∧
    decode? 0xD50877BF = some (gcsInstr .popcx) ∧
    decode? 0xD52B7721 = some (gcsInstr (.popm (x 1))) ∧
    decode? 0xD50B7741 = some (gcsInstr (.ss1 (x 1))) ∧
    decode? 0xD52B7761 = some (gcsInstr (.ss2 (x 1))) ∧
    SysRegId.code .gcscre0El1 = 0xD5382540 ∧
    SysRegId.code .gcscrEl1 = 0xD5382500 ∧
    SysRegId.code .gcscrEl2 = 0xD53C2500 ∧
    SysRegId.code .gcscrEl3 = 0xD53E2500 ∧
    SysRegId.code .gcsprEl0 = 0xD53B2520 ∧
    SysRegId.code .gcsprEl1 = 0xD5382520 ∧
    SysRegId.code .gcsprEl2 = 0xD53C2520 ∧
    SysRegId.code .gcsprEl3 = 0xD53E2520 ∧
    gcscrPcrselBit = 1 ∧
    gcscrRvchkenBit = (1 : UInt64) <<< 5 ∧
    gcscrExlockenBit = (1 : UInt64) <<< 6 ∧
    gcscrPushmenBit = (1 : UInt64) <<< 8 ∧
    gcscrStrenBit = (1 : UInt64) <<< 9 ∧
    gcscre0NtrBit = (1 : UInt64) <<< 10 ∧
    gcscrWritableMask = 0x361 ∧
    gcscre0WritableMask = 0x761 ∧
    scrGcsenBit = (1 : UInt64) <<< 39 ∧
    hcrxGcsenBit = (1 : UInt64) <<< 22 ∧
    spsrExlockBit = (1 : UInt64) <<< 34 := by
  decide +kernel

abbrev gcsBaseMachine (el : ExceptionLevel) (scr hcr hcrx : UInt64 := 0)
    (gcs : GcsRegs := {}) (x0 x1 x2 : UInt64 := 0)
    (pstate : PState := {}) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 0) x0).set (x 1) x1).set (x 2) x2 }
    sys := { currentEl := el
             pstate := { pstate with el := el, i := true }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx, fgt2 := { gcs := gcs } } }

abbrev gcsStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

abbrev gcsRunWord (m : MachineState) (w : UInt32) : MachineState :=
  let m0 := { m with cpu := { m.cpu with
               mem := m.cpu.mem.write32 m.cpu.pc w } }
  gcsStep m0

abbrev gcsRunInstr (m : MachineState) (i : Instr) : MachineState :=
  gcsRunWord m (encode i)

theorem gcs_register_masks_and_fields :
    let m0 : MachineState := {}
    let wC0 := writeSysReg m0 .gcscre0El1 0xFFFFFFFFFFFFFFFF
    let wC1 := writeSysReg m0 .gcscrEl1 0xFFFFFFFFFFFFFFFF
    let wSP := writeSysReg m0 .gcsprEl1 0xFFFFFFFFFFFFFFFF
    let wCfg := writeSysReg m0 .gcsprEl0 0x123456789ABCDEF7
    let pEx := { ({} : PState) with exlock := true, tco := true }
    let spsrW := writeSysReg m0 .spsrEl1 (packPState pEx)
    wC0.sys.fgt2.gcs.gcscre0El1 = 0x761 ∧
    wC1.sys.fgt2.gcs.gcscrEl1 = 0x361 ∧
    wSP.sys.fgt2.gcs.gcsprEl1 = 0xFFFFFFFFFFFFFFF8 ∧
    readSysReg wSP .gcsprEl1 = 0xFFFFFFFFFFFFFFF8 ∧
    wCfg.sys.fgt2.gcs.gcsprEl0 = 0x123456789ABCDEF0 ∧
    readSysReg wCfg .gcsprEl0 = 0x123456789ABCDEF0 ∧
    (packPState pEx &&& spsrExlockBit) != 0 ∧
    (packPState pEx &&& spsrTcoBit) != 0 ∧
    spsrW.sys.spsrEl1.exlock = true ∧
    spsrW.sys.spsrEl1.tco = true ∧
    gcscre0WritableMask = 0x761 ∧
    gcscrWritableMask = 0x361 := by
  decide +kernel

theorem gcs_sysreg_access_control :
    let enScr := scrGcsenBit ||| scrHxenBit
    let cfgL1 : GcsRegs := { gcscrEl1 := gcscrPcrselBit ||| gcscrStrenBit,
                             gcscre0El1 := gcscre0NtrBit ||| gcscrPcrselBit,
                             gcsprEl0 := 0x12340, gcsprEl1 := 0x56780 }
    -- EL0 accesses to EL1 registers are undefined.
    let el0ReadEl1 := gcsRunWord
      (gcsBaseMachine .el0 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscrEl1))
    let el0ReadC0 := gcsRunWord
      (gcsBaseMachine .el0 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscre0El1))
    let el0WriteSpr0 := gcsRunWord
      (gcsBaseMachine .el0 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.msr .gcsprEl0 (x 1)))
    -- GCSPR_EL0 at EL0 requires nTR=1 and SCR_EL3.GCSEn=1.
    let el0ReadSpr0Ok := gcsRunWord
      (gcsBaseMachine .el0 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcsprEl0))
    let el0ReadSpr0Trap := gcsRunWord
      (gcsBaseMachine .el0 enScr 0 hcrxGcsenBit
        { cfgL1 with gcscre0El1 := gcscrPcrselBit })
      (encode (.mrs (x 0) .gcsprEl0))
    let el0ReadSpr0Tge := gcsRunWord
      (gcsBaseMachine .el0 enScr hcrTgeBit hcrxGcsenBit
        { cfgL1 with gcscre0El1 := gcscrPcrselBit })
      (encode (.mrs (x 0) .gcsprEl0))
    -- EL1 read of GCSCR_EL1: FGT nGCS_EL1, then SCR_EL3.GCSEn.
    let el1Ok := gcsRunWord
      (gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscrEl1))
    let el1NoGcsEn := gcsRunWord
      (gcsBaseMachine .el1 (scrHxenBit) 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscrEl1))
    let el1FgtTrap := gcsRunWord
      (gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscrEl1))
    let el1FgtAllow := gcsRunWord
      ({ gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1 with
         sys := { (gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1).sys with
                  hfgrtrEl2 := (1 : UInt64) <<< 53 } })
      (encode (.mrs (x 0) .gcscrEl1))
    let el1C0FgtTrap := gcsRunWord
      (gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscre0El1))
    -- EL1 GCSPR_EL0 write trapped by HFGWTR nGCS_EL0.
    let el1Spr0Trap := gcsRunWord
      (gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1)
      (encode (.msr .gcsprEl0 (x 1)))
    let mSpr0Allow := gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgL1
      (x1 := 0x40000)
    let mSpr0Allow2 := { mSpr0Allow with
      sys := { mSpr0Allow.sys with hfgwtrEl2 := (1 : UInt64) <<< 52 } }
    let el1Spr0Allow := gcsRunWord mSpr0Allow2 (encode (.msr .gcsprEl0 (x 1)))
    -- EL2 host redirects GCSCR_EL1 to GCSCR_EL2; non-host accesses EL1.
    let cfgHost : GcsRegs := { gcscrEl1 := 0x111, gcscrEl2 := 0x1,
                               gcsprEl1 := 0x22220, gcsprEl2 := 0x33330 }
    let el2Host := gcsRunWord
      (gcsBaseMachine .el2 scrGcsenBit hcrE2hBit 0 cfgHost)
      (encode (.mrs (x 0) .gcscrEl1))
    let el2HostSpr := gcsRunWord
      (gcsBaseMachine .el2 scrGcsenBit hcrE2hBit 0 cfgHost)
      (encode (.mrs (x 0) .gcsprEl1))
    let el2NoHost := gcsRunWord
      (gcsBaseMachine .el2 scrGcsenBit 0 0 cfgHost)
      (encode (.mrs (x 0) .gcscrEl1))
    -- Lower-EL accesses to EL2/EL3 GCS registers are UNDEFINED.
    let el1ReadC2 := gcsRunWord
      (gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgL1)
      (encode (.mrs (x 0) .gcscrEl2))
    let el2ReadC3 := gcsRunWord
      (gcsBaseMachine .el2 scrGcsenBit 0 0 cfgHost)
      (encode (.mrs (x 0) .gcscrEl3))
    -- FGWTE3 write traps to EL3, clear permits and masks.
    let mEl3Fgt := gcsBaseMachine .el3 0 0 0 {} (x1 := 0xFFFFFFFFFFFFFFFF)
    let mEl3Fgt2 := { mEl3Fgt with
      sys := { mEl3Fgt.sys with fgwte3El3 := (1 : UInt64) <<< 5 } }
    let el3FgTrapped := gcsRunWord mEl3Fgt2 (encode (.msr .gcscrEl3 (x 1)))
    let el3WriteOk := gcsRunWord (gcsBaseMachine .el3 0 0 0 {} (x1 := 0xFFFFFFFFFFFFFFFF))
      (encode (.msr .gcscrEl3 (x 1)))
    el0ReadEl1.sys.currentEl = .el1 ∧
    el0ReadEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0ReadEl1.cpu.pc = 0x400400 ∧
    el0ReadC0.sys.currentEl = .el1 ∧
    el0ReadC0.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0WriteSpr0.sys.currentEl = .el1 ∧
    el0WriteSpr0.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0ReadSpr0Ok.cpu.pc = 0x2004 ∧
    el0ReadSpr0Ok.cpu.getReg (x 0) = 0x12340 ∧
    el0ReadSpr0Trap.sys.currentEl = .el1 ∧
    el0ReadSpr0Trap.sys.esrEl1 = esrForSysRegTrap .gcsprEl0 false (x 0) ∧
    el0ReadSpr0Trap.cpu.pc = 0x400400 ∧
    el0ReadSpr0Trap.sys.elrEl1 = 0x2004 ∧
    el0ReadSpr0Tge.sys.currentEl = .el2 ∧
    el0ReadSpr0Tge.sys.esrEl2 = esrForSysRegTrap .gcsprEl0 false (x 0) ∧
    el0ReadSpr0Tge.cpu.pc = 0x800400 ∧
    el1Ok.cpu.pc = 0x2004 ∧ el1Ok.cpu.getReg (x 0) = 0x201 ∧
    el1NoGcsEn.sys.currentEl = .el3 ∧
    el1NoGcsEn.sys.esrEl3 = esrForSysRegTrap .gcscrEl1 false (x 0) ∧
    el1NoGcsEn.cpu.pc = 0x600400 ∧
    el1FgtTrap.sys.currentEl = .el2 ∧
    el1FgtTrap.sys.esrEl2 = esrForSysRegTrap .gcscrEl1 false (x 0) ∧
    el1FgtTrap.cpu.pc = 0x800400 ∧
    el1FgtAllow.cpu.pc = 0x2004 ∧
    el1FgtAllow.cpu.getReg (x 0) = 0x201 ∧
    el1C0FgtTrap.sys.currentEl = .el2 ∧
    el1C0FgtTrap.sys.esrEl2 = esrForSysRegTrap .gcscre0El1 false (x 0) ∧
    el1Spr0Trap.sys.currentEl = .el2 ∧
    el1Spr0Trap.sys.esrEl2 = esrForSysRegTrap .gcsprEl0 true (x 1) ∧
    el1Spr0Allow.cpu.pc = 0x2004 ∧
    el1Spr0Allow.sys.fgt2.gcs.gcsprEl0 = 0x40000 ∧
    el2Host.cpu.pc = 0x2004 ∧ el2Host.cpu.getReg (x 0) = 1 ∧
    el2HostSpr.cpu.getReg (x 0) = 0x33330 ∧
    el2NoHost.cpu.getReg (x 0) = 0x101 ∧
    el1ReadC2.sys.currentEl = .el1 ∧
    el1ReadC2.sys.esrEl1 = esrForUndefinedInstruction ∧
    el1ReadC2.cpu.pc = 0x400000 ∧
    el2ReadC3.sys.currentEl = .el2 ∧
    el2ReadC3.sys.esrEl2 = esrForUndefinedInstruction ∧
    el2ReadC3.cpu.pc = 0x800000 ∧
    el3FgTrapped.sys.currentEl = .el3 ∧
    el3FgTrapped.sys.esrEl3 = esrForSysRegTrap .gcscrEl3 true (x 1) ∧
    el3FgTrapped.sys.fgt2.gcs.gcscrEl3 = 0 ∧
    el3WriteOk.cpu.pc = 0x2004 ∧
    el3WriteOk.sys.fgt2.gcs.gcscrEl3 = 0x361 := by
  native_decide

theorem gcs_exlock_and_exception_state :
    let enScr := scrGcsenBit ||| scrHxenBit
    let cfg := { gcscrEl1 := gcscrPcrselBit ||| gcscrExlockenBit,
                 gcsprEl1 := 0x10000 }
    let mEx := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfg (x1 := 0x5000)
      (pstate := { el := .el1, exlock := true })
    let elrBefore : MachineState :=
      { mEx with sys := { mEx.sys with elrEl1 := 0x3000 } }
    let msrELR := gcsRunWord elrBefore (encode (.msr .elrEl1 (x 1)))
    let msrSPSR := gcsRunWord elrBefore (encode (.msr .spsrEl1 (x 1)))
    let mrsELR := gcsRunWord elrBefore (encode (.mrs (x 0) .elrEl1))
    let cfgNoLock := { cfg with gcscrEl1 := gcscrPcrselBit }
    let mNoLock := { mEx with sys := { mEx.sys with fgt2 := { mEx.sys.fgt2 with gcs := cfgNoLock } } }
    let msrELRNoLock := gcsRunWord mNoLock (encode (.msr .elrEl1 (x 1)))
    -- exception entry sets PSTATE.EXLOCK for same-EL when EXLOCKEN=1
    let mEntry := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit
      { gcscrEl1 := gcscrPcrselBit ||| gcscrExlockenBit }
    let entered := takeException mEntry .synchronous .currentSP0 0
    let mEntryOld := { mEntry with sys := { mEntry.sys with
      pstate := { mEntry.sys.pstate with exlock := true } } }
    let enteredOld := takeException mEntryOld .synchronous .currentSP0 0
    let returned := eret enteredOld
    let mFromEl0 := gcsBaseMachine .el0 enScr 0 hcrxGcsenBit
      { gcscrEl1 := gcscrPcrselBit ||| gcscrExlockenBit }
    let enteredFromEl0 := takeException mFromEl0 .synchronous .lowerA64 0
    msrELR.sys.currentEl = .el1 ∧
    msrELR.sys.esrEl1 = esrForGcsExlock ∧
    msrELR.cpu.pc = 0x400000 ∧
    msrELR.sys.elrEl1 = 0x2004 ∧
    msrSPSR.sys.esrEl1 = esrForGcsExlock ∧
    mrsELR.cpu.pc = 0x2004 ∧ mrsELR.cpu.getReg (x 0) = 0x3000 ∧
    msrELRNoLock.cpu.pc = 0x2004 ∧
    msrELRNoLock.sys.elrEl1 = 0x5000 ∧
    entered.sys.pstate.exlock = true ∧
    entered.sys.spsrEl1.exlock = false ∧
    enteredOld.sys.pstate.exlock = true ∧
    enteredOld.sys.spsrEl1.exlock = true ∧
    returned.sys.pstate.exlock = true ∧
    returned.cpu.pc = 0x2000 ∧
    enteredFromEl0.sys.currentEl = .el1 ∧
    enteredFromEl0.sys.pstate.exlock = false ∧
    esrForGcsExlock = 0xB6100000 ∧
    esrForGcsDataCheck 1 2 = 0xB6000041 ∧
    esrForGcsDataCheck 9 31 = 0xB60003E9 ∧
    esrForGcsDataCheck 8 31 = 0xB60003E8 ∧
    esrForGcsDataCheck 4 0 = 0xB6000004 ∧
    esrForGcsDataCheck 5 1 = 0xB6000025 ∧
    esrForGcsStrtrap (x 1) (x 2) = 0xB6200440 := by
  native_decide

theorem gcs_str_and_simple_ops :
    let enScr := scrGcsenBit ||| scrHxenBit
    let cfgStr := { gcscrEl1 := gcscrPcrselBit ||| gcscrStrenBit }
    let mStr := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgStr (x1 := 0x6000) (x2 := 0xDEADBEEF)
    let rStr := gcsRunInstr mStr (gcsInstr (.str false (x 2) (x 1)))
    let cfgNoStr := { gcscrEl1 := gcscrPcrselBit }
    let mNoStr := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgNoStr (x1 := 0x6000) (x2 := 0xDEADBEEF)
    let rStrTrap := gcsRunInstr mNoStr (gcsInstr (.str false (x 2) (x 1)))
    let rUnpriv := gcsRunInstr mNoStr (gcsInstr (.str true (x 2) (x 1)))
    let mFgt := gcsBaseMachine .el1 (enScr ||| scrFgtenBit) 0 hcrxGcsenBit cfgStr
      (x1 := 0x6000) (x2 := 0xDEADBEEF)
    let rFgtTrap := gcsRunInstr mFgt (gcsInstr (.str false (x 2) (x 1)))
    let mFgtAllow := { mFgt with sys := { mFgt.sys with
      hfgitrEl2 := (1 : UInt64) <<< 58 } }
    let rFgtAllow := gcsRunInstr mFgtAllow (gcsInstr (.str false (x 2) (x 1)))
    let mEl0 := gcsBaseMachine .el0 enScr 0 hcrxGcsenBit
      { gcscre0El1 := 0 } (x1 := 0x6000) (x2 := 0xDEADBEEF)
    let rEl0Trap := gcsRunInstr mEl0 (gcsInstr (.str false (x 2) (x 1)))
    let mEl0Tge := { mEl0 with sys := { mEl0.sys with hcrEl2 := hcrTgeBit } }
    let rEl0TgeTrap := gcsRunInstr mEl0Tge (gcsInstr (.str false (x 2) (x 1)))
    let rBarrier := gcsRunInstr mStr (gcsInstr .barrier)
    rStr.cpu.pc = 0x2004 ∧
    rStr.cpu.mem.read64 0x6000 = 0xDEADBEEF ∧
    rStr.sys.esrEl1 = 0 ∧
    rStrTrap.sys.currentEl = .el1 ∧
    rStrTrap.sys.esrEl1 = esrForGcsStrtrap (x 1) (x 2) ∧
    rStrTrap.cpu.pc = 0x400000 ∧
    rStrTrap.sys.elrEl1 = 0x2004 ∧
    rStrTrap.cpu.mem.read64 0x6000 = 0 ∧
    rUnpriv.cpu.pc = 0x2004 ∧
    rUnpriv.cpu.mem.read64 0x6000 = 0xDEADBEEF ∧
    rFgtTrap.sys.currentEl = .el2 ∧
    rFgtTrap.sys.esrEl2 = esrForGcsStrtrap (x 1) (x 2) ∧
    rFgtTrap.cpu.pc = 0x800400 ∧
    rFgtTrap.sys.elrEl2 = 0x2004 ∧
    rFgtAllow.cpu.pc = 0x2004 ∧
    rFgtAllow.cpu.mem.read64 0x6000 = 0xDEADBEEF ∧
    rEl0Trap.sys.currentEl = .el1 ∧
    rEl0Trap.sys.esrEl1 = esrForGcsStrtrap (x 1) (x 2) ∧
    rEl0Trap.cpu.pc = 0x400400 ∧
    rEl0TgeTrap.sys.currentEl = .el2 ∧
    rEl0TgeTrap.sys.esrEl2 = esrForGcsStrtrap (x 1) (x 2) ∧
    rEl0TgeTrap.cpu.pc = 0x800400 ∧
    rBarrier.cpu.pc = 0x2004 ∧
    rBarrier.cpu.mem.read64 0x6000 = 0 := by
  native_decide

abbrev gcsStackSavedP : PState :=
  { n := true, z := true, el := .el1, spSel := true, exlock := true }

abbrev gcsExPtrState (enScr : UInt64) (cfg : GcsRegs) (token : UInt64) : MachineState :=
  let cfgEx := { cfg with gcscrEl1 := cfg.gcscrEl1, gcsprEl1 := 0xFFE0 }
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgEx
  { m0 with cpu := { m0.cpu with
      mem := (((m0.cpu.mem.write64 0xFFE0 token).write64 0xFFE8 0x1234).write64 0xFFF0 0x77).write64 0xFFF8 0x55AA } }

abbrev gcsPopCxState (enScr : UInt64) (cfg : GcsRegs) (savedP : PState)
    (token elr exlockBit : UInt64) : MachineState :=
  let cfgCx := { cfg with
    gcscrEl1 := gcscrPcrselBit ||| exlockBit,
    gcsprEl1 := 0xFFE0 }
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgCx
    (pstate := { el := .el1, exlock := false })
  let m1a := { m0 with
    cpu := { m0.cpu with
      regs := m0.cpu.regs.set (x 30) 0x55AA
      mem := (((m0.cpu.mem.write64 0xFFE0 token).write64 0xFFE8 elr).write64 0xFFF0 (packPState savedP)).write64 0xFFF8 0x55AA } }
  { m1a with sys := { m1a.sys with fgt2 := { m1a.sys.fgt2 with gcs := cfgCx }, elrEl1 := 0x1234, spsrEl1 := savedP } }

abbrev gcsStackCfg : GcsRegs :=
  { gcscrEl1 := gcscrPcrselBit ||| gcscrStrenBit ||| gcscrPushmenBit |||
                  gcscrExlockenBit ||| gcscrRvchkenBit,
    gcsprEl1 := 0x10000 }

abbrev gcsPushMachine (enScr : UInt64) (savedP : PState) : MachineState :=
  let cfg := gcsStackCfg
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfg (x0 := 0xCAFE)
    (pstate := { el := .el1, exlock := true })
  let m1 := { m0 with sys := { m0.sys with fgt2 := { m0.sys.fgt2 with gcs := cfg }, elrEl1 := 0x1234, spsrEl1 := savedP } }
  { m1 with cpu := { m1.cpu with
      regs := (m1.cpu.regs.set (x 0) 0xCAFE).set (x 30) 0x55AA } }

abbrev gcsPopTokMachine (enScr value : UInt64) : MachineState :=
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit gcsStackCfg (x2 := 0x99)
  { m0 with cpu := { m0.cpu with mem := m0.cpu.mem.write64 0x10000 value } }

abbrev gcsPopMOffMachine (enScr : UInt64) : MachineState :=
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit
    { gcsStackCfg with gcscrEl1 := gcscrStrenBit } (x2 := 0x99)
  { m0 with cpu := { m0.cpu with mem := m0.cpu.mem.write64 0x10000 0xABCDEF00 } }

abbrev gcsDisabledMachine (enScr : UInt64) : MachineState :=
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit
    { gcsStackCfg with gcscrEl1 := gcscrStrenBit } (x2 := 0x99)
  { m0 with cpu := { m0.cpu with mem := m0.cpu.mem.write64 0x10000 0xABCDEF00 } }

abbrev gcsSs1Machine (enScr value : UInt64) : MachineState :=
  let cfg := { gcsStackCfg with gcsprEl1 := 0x20000 }
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfg (x0 := 0x30000)
  { m0 with cpu := { m0.cpu with mem := m0.cpu.mem.write64 0x30000 value } }

abbrev gcsSs2Machine (enScr value : UInt64) : MachineState :=
  let cfg := { gcsStackCfg with gcsprEl1 := 0x30000 }
  let m0 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfg (x1 := 0x77)
  { m0 with cpu := { m0.cpu with mem := m0.cpu.mem.write64 0x30000 value } }

theorem gcs_push_pop_ops :
    let enScr := scrGcsenBit ||| scrHxenBit
    let savedP := gcsStackSavedP
    let rPushM := gcsRunInstr (gcsPushMachine enScr savedP) (gcsInstr (.pushm (x 0)))
    let rPushX := gcsRunInstr (gcsPushMachine enScr savedP) (gcsInstr .pushx)
    let rPopM := gcsRunInstr (gcsPopTokMachine enScr 0xABCDEF00) (gcsInstr (.popm (x 2)))
    let rPopMBad := gcsRunInstr (gcsPopTokMachine enScr 0xABC1) (gcsInstr (.popm (x 2)))
    let rPopMOff := gcsRunInstr (gcsPopMOffMachine enScr) (gcsInstr (.popm (x 2)))
    let rPopX := gcsRunInstr (gcsExPtrState enScr gcsStackCfg 9) (gcsInstr .popx)
    let rPopXBad := gcsRunInstr (gcsExPtrState enScr gcsStackCfg 0x123) (gcsInstr .popx)
    let rDisabledPop := gcsRunInstr (gcsDisabledMachine enScr) (gcsInstr (.popm (x 2)))
    let rDisabledPush := gcsRunInstr (gcsDisabledMachine enScr) (gcsInstr (.pushm (x 0)))
    rPushM.cpu.pc = 0x2004 ∧
    rPushM.cpu.mem.read64 0xFFF8 = 0xCAFE ∧
    rPushM.sys.fgt2.gcs.gcsprEl1 = 0xFFF8 ∧
    rPushX.cpu.pc = 0x2004 ∧
    rPushX.sys.fgt2.gcs.gcsprEl1 = 0xFFE0 ∧
    rPushX.cpu.mem.read64 0xFFE0 = 9 ∧
    rPushX.cpu.mem.read64 0xFFE8 = 0x1234 ∧
    rPushX.cpu.mem.read64 0xFFF0 = packPState savedP ∧
    rPushX.cpu.mem.read64 0xFFF8 = 0x55AA ∧
    rPushX.sys.pstate.exlock = false ∧
    rPopM.cpu.pc = 0x2004 ∧
    rPopM.cpu.getReg (x 2) = 0xABCDEF00 ∧
    rPopM.sys.fgt2.gcs.gcsprEl1 = 0x10008 ∧
    rPopMBad.sys.currentEl = .el1 ∧
    rPopMBad.sys.esrEl1 = esrForGcsDataCheck gcsItPopm 2 ∧
    rPopMBad.sys.esrEl1 = 0xB6000041 ∧
    rPopMBad.cpu.pc = 0x400000 ∧
    rPopMBad.sys.elrEl1 = 0x2004 ∧
    rPopMBad.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rPopMBad.cpu.getReg (x 2) = 0x99 ∧
    rPopMOff.cpu.pc = 0x2004 ∧
    rPopMOff.cpu.getReg (x 2) = 0x99 ∧
    rPopMOff.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rPopX.cpu.pc = 0x2004 ∧
    rPopX.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rPopXBad.sys.currentEl = .el1 ∧
    rPopXBad.sys.esrEl1 = 0xB60003E9 ∧
    rPopXBad.cpu.pc = 0x400000 ∧
    rPopXBad.sys.fgt2.gcs.gcsprEl1 = 0xFFE0 ∧
    rDisabledPop.cpu.pc = 0x2004 ∧
    rDisabledPop.cpu.getReg (x 2) = 0x99 ∧
    rDisabledPop.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rDisabledPush.cpu.pc = 0x2004 ∧
    rDisabledPush.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rDisabledPush.cpu.mem.read64 0xFFF8 = 0 := by
  native_decide

theorem gcs_popcx_ops :
    let enScr := scrGcsenBit ||| scrHxenBit
    let savedP := gcsStackSavedP
    let rPopCx := gcsRunInstr (gcsPopCxState enScr gcsStackCfg savedP 9 0x1234 gcscrExlockenBit) (gcsInstr .popcx)
    let rPopCxNoLock := gcsRunInstr (gcsPopCxState enScr gcsStackCfg savedP 9 0x1234 0) (gcsInstr .popcx)
    let rPopCxBad := gcsRunInstr (gcsPopCxState enScr gcsStackCfg savedP 9 0x9999 gcscrExlockenBit) (gcsInstr .popcx)
    rPopCx.cpu.pc = 0x2004 ∧
    rPopCx.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rPopCx.sys.pstate.exlock = true ∧
    rPopCxNoLock.cpu.pc = 0x2004 ∧
    rPopCxNoLock.sys.pstate.exlock = false ∧
    rPopCxBad.sys.currentEl = .el1 ∧
    rPopCxBad.sys.esrEl1 = 0xB60003E8 ∧
    rPopCxBad.cpu.pc = 0x400000 ∧
    rPopCxBad.sys.fgt2.gcs.gcsprEl1 = 0xFFE0 := by
  native_decide

theorem gcs_stack_switch_ops :
    let enScr := scrGcsenBit ||| scrHxenBit
    let rSs1 := gcsRunInstr (gcsSs1Machine enScr 0x30001) (gcsInstr (.ss1 (x 0)))
    let rSs1Bad := gcsRunInstr (gcsSs1Machine enScr 0x30003) (gcsInstr (.ss1 (x 0)))
    let rSs2 := gcsRunInstr (gcsSs2Machine enScr 0x20005) (gcsInstr (.ss2 (x 1)))
    let rSs2Bad := gcsRunInstr (gcsSs2Machine enScr 0x20001) (gcsInstr (.ss2 (x 1)))
    rSs1.cpu.pc = 0x2004 ∧
    rSs1.cpu.mem.read64 0x30000 = 0x20005 ∧
    rSs1.sys.fgt2.gcs.gcsprEl1 = 0x30000 ∧
    rSs1Bad.sys.currentEl = .el1 ∧
    rSs1Bad.sys.esrEl1 = 0xB6000004 ∧
    rSs1Bad.cpu.pc = 0x400000 ∧
    rSs1Bad.sys.fgt2.gcs.gcsprEl1 = 0x20000 ∧
    rSs1Bad.cpu.mem.read64 0x30000 = 0x30003 ∧
    rSs2.cpu.pc = 0x2004 ∧
    rSs2.cpu.getReg (x 1) = 0x1FFF8 ∧
    rSs2.sys.fgt2.gcs.gcsprEl1 = 0x30008 ∧
    rSs2.cpu.mem.read64 0x1FFF8 = 0x1F001 ∧
    rSs2Bad.sys.currentEl = .el1 ∧
    rSs2Bad.sys.esrEl1 = 0xB6000025 ∧
    rSs2Bad.cpu.pc = 0x400000 ∧
    rSs2Bad.sys.fgt2.gcs.gcsprEl1 = 0x30000 ∧
    rSs2Bad.cpu.getReg (x 1) = 0x77 := by
  native_decide

theorem gcs_stack_trap_ops :
    let enScr := scrGcsenBit ||| scrHxenBit
    let mPushTrap := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit
      { gcscrEl1 := gcscrPcrselBit, gcsprEl1 := 0x10000 } (x0 := 0xCAFE)
    let rPushTrap := gcsRunInstr mPushTrap (gcsInstr (.pushm (x 0)))
    let mPushFgt := { mPushTrap with
      sys := { mPushTrap.sys with
        scrEl3 := enScr ||| scrFgtenBit,
        fgt2 := { mPushTrap.sys.fgt2 with
          gcs := { mPushTrap.sys.fgt2.gcs with
            gcscrEl1 := gcscrPcrselBit ||| gcscrPushmenBit } } } }
    let rPushFgt := gcsRunInstr mPushFgt (gcsInstr (.pushm (x 0)))
    let mEppFgt := { mPushFgt with
      sys := { mPushFgt.sys with
        fgt2 := { mPushFgt.sys.fgt2 with
          gcs := { mPushFgt.sys.fgt2.gcs with
            gcscrEl1 := gcscrPcrselBit ||| gcscrPushmenBit ||| gcscrExlockenBit } } } }
    let rPushXFgt := gcsRunInstr mEppFgt (gcsInstr .pushx)
    let rPopCxFgt := gcsRunInstr mEppFgt (gcsInstr .popcx)
    rPushTrap.sys.currentEl = .el1 ∧
    rPushTrap.sys.esrEl1 = esrForGcsPushmTrap (x 0) ∧
    rPushTrap.cpu.pc = 0x400000 ∧
    rPushTrap.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rPushFgt.sys.currentEl = .el2 ∧
    rPushFgt.sys.esrEl2 = esrForGcsPushmTrap (x 0) ∧
    rPushFgt.cpu.pc = 0x800400 ∧
    rPushXFgt.sys.currentEl = .el2 ∧
    rPushXFgt.sys.esrEl2 = esrForGcsPushxTrap ∧
    rPushXFgt.cpu.pc = 0x800400 ∧
    rPopCxFgt.sys.currentEl = .el2 ∧
    rPopCxFgt.sys.esrEl2 = esrForGcsPopcxTrap ∧
    rPopCxFgt.cpu.pc = 0x800400 := by
  native_decide

theorem gcs_enable_and_data_check_targets :
    let enScr := scrGcsenBit ||| scrHxenBit
    let cfgOn := { gcscrEl1 := gcscrPcrselBit, gcscre0El1 := gcscrPcrselBit,
                   gcsprEl1 := 0x10000, gcsprEl0 := 0x10000 }
    let mOn1 := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit cfgOn
    let mOffHcrx := gcsBaseMachine .el1 enScr 0 0 cfgOn
    let mOffScr := gcsBaseMachine .el1 (scrHxenBit) 0 hcrxGcsenBit cfgOn
    let mOffPcr := gcsBaseMachine .el1 enScr 0 hcrxGcsenBit
      { cfgOn with gcscrEl1 := 0 }
    let mEl3 := gcsBaseMachine .el3 0 0 0 { cfgOn with gcscrEl3 := gcscrPcrselBit }
    -- EL0 GCS Data Check target is EL1 or EL2 under TGE.
    let mEl0 :=
      let m0 := gcsBaseMachine .el0 enScr 0 hcrxGcsenBit cfgOn (x2 := 0x55)
      { m0 with cpu := { m0.cpu with
          mem := m0.cpu.mem.write64 0x10000 0x1 } }
    let rEl0Bad := gcsRunInstr mEl0 (gcsInstr (.popm (x 2)))
    let mEl0Tge := { mEl0 with sys := { mEl0.sys with hcrEl2 := hcrTgeBit } }
    let rEl0BadTge := gcsRunInstr mEl0Tge (gcsInstr (.popm (x 2)))
    gcsEnabledAt mOn1 .el1 = true ∧
    gcsEnabledAt mOffHcrx .el1 = false ∧
    gcsEnabledAt mOffScr .el1 = false ∧
    gcsEnabledAt mOffPcr .el1 = false ∧
    gcsEnabledAt mEl3 .el3 = true ∧
    gcsEnabledAt mEl3 .el1 = false ∧
    rEl0Bad.sys.currentEl = .el1 ∧
    rEl0Bad.sys.esrEl1 = esrForGcsDataCheck gcsItPopm 2 ∧
    rEl0Bad.cpu.pc = 0x400400 ∧
    rEl0Bad.sys.elrEl1 = 0x2004 ∧
    rEl0BadTge.sys.currentEl = .el2 ∧
    rEl0BadTge.sys.esrEl2 = esrForGcsDataCheck gcsItPopm 2 ∧
    rEl0BadTge.cpu.pc = 0x800400 := by
  native_decide
