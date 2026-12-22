-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_S1PIE / FEAT_S1POE: PIR/PIRE0/POR and TCR2/ID_AA64MMFR3 encodings,
    register access/trap routing (SCR_EL3.PIEn/TCR2En, HCRX_EL2.TCR2En,
    CPACR_EL1.E0POE, FGT HFGRTR/HFGWTR, EL12 aliases), stage-1 indirect
    permissions including GCS permission encodings, permission overlays,
    WXN/PAN interactions, TLB rechecks and GCS instruction integration. -/

theorem s1pie_sysreg_encodings :
    encode (.mrs (x 0) .pirEl1) = 0xD538A260 ∧
    encode (.mrs (x 0) .pire0El1) = 0xD538A240 ∧
    encode (.mrs (x 0) .porEl0) = 0xD53BA280 ∧
    encode (.mrs (x 0) .porEl1) = 0xD538A280 ∧
    encode (.mrs (x 0) .pirEl2) = 0xD53CA260 ∧
    encode (.mrs (x 0) .pire0El2) = 0xD53CA240 ∧
    encode (.mrs (x 0) .porEl2) = 0xD53CA280 ∧
    encode (.mrs (x 0) .pirEl12) = 0xD53DA260 ∧
    encode (.mrs (x 0) .pire0El12) = 0xD53DA240 ∧
    encode (.mrs (x 0) .porEl12) = 0xD53DA280 ∧
    encode (.mrs (x 0) .pirEl3) = 0xD53EA260 ∧
    encode (.mrs (x 0) .porEl3) = 0xD53EA280 ∧
    encode (.mrs (x 0) .tcr2El1) = 0xD5382060 ∧
    encode (.mrs (x 0) .tcr2El2) = 0xD53C2060 ∧
    encode (.mrs (x 0) .tcr2El12) = 0xD53D2060 ∧
    encode (.mrs (x 0) .idAa64Mmfr3El1) = 0xD5380760 ∧
    encode (.msr .pirEl1 (x 1)) = 0xD518A261 ∧
    encode (.msr .porEl0 (x 1)) = 0xD51BA281 ∧
    encode (.msr .tcr2El1 (x 1)) = 0xD5182061 ∧
    decode? 0xD538A260 = some (.mrs (x 0) .pirEl1) ∧
    decode? 0xD538A240 = some (.mrs (x 0) .pire0El1) ∧
    decode? 0xD53BA280 = some (.mrs (x 0) .porEl0) ∧
    decode? 0xD53CA280 = some (.mrs (x 0) .porEl2) ∧
    decode? 0xD53EA260 = some (.mrs (x 0) .pirEl3) ∧
    decode? 0xD53EA280 = some (.mrs (x 0) .porEl3) ∧
    decode? 0xD5382060 = some (.mrs (x 0) .tcr2El1) ∧
    decode? 0xD5380760 = some (.mrs (x 0) .idAa64Mmfr3El1) := by
  decide +kernel

theorem s1pie_register_bits_and_helpers :
    sysRegClass .pirEl1 = .el1 ∧ sysRegClass .pire0El1 = .el1 ∧
    sysRegClass .porEl1 = .el1 ∧ sysRegClass .porEl0 = .el0 ∧
    sysRegClass .pirEl2 = .el2 ∧ sysRegClass .porEl2 = .el2 ∧
    sysRegClass .tcr2El1 = .el1 ∧ sysRegClass .tcr2El2 = .el2 ∧
    sysRegClass .pirEl3 = .el3 ∧ sysRegClass .porEl3 = .el3 ∧
    tcr2PieBit = 2 ∧ tcr2E0poeBit = 4 ∧ tcr2PoeBit = 8 ∧
    tcr2WritableMask = 0xC82E ∧ porWritableMask = 0xFFFFFFFF ∧
    tcr3PieBit = (1 : UInt64) <<< 35 ∧
    tcr3PoeBit = (1 : UInt64) <<< 36 ∧
    scrPienBit = (1 : UInt64) <<< 45 ∧
    scrTcr2enBit = (1 : UInt64) <<< 43 ∧
    hcrxTcr2enBit = (1 : UInt64) <<< 14 ∧
    cpacrE0poeBit = (1 : UInt64) <<< 29 ∧
    pieNibble 0xFEDCBA9876543210 0 = 0 ∧
    pieNibble 0xFEDCBA9876543210 15 = 0xF ∧
    (decodePiePerm 0x9).r = true ∧ (decodePiePerm 0x9).gcs = true ∧
    (decodePiePerm 0x9).overlay = false ∧
    (decodePiePerm 0x6).r = true ∧ (decodePiePerm 0x6).w = true ∧
    (decodePiePerm 0x6).x = true ∧ (decodePiePerm 0x6).wxn = true ∧
    (decodePiePerm 0xC).overlay = false ∧
    (poeRead 1 = true ∧ poeWrite 1 = false ∧ poeExecute 1 = false) ∧
    (poeExecute 2 = true ∧ poeRead 2 = false ∧ poeWrite 2 = false) ∧
    (poeWrite 4 = true ∧ poeRead 4 = false ∧ poeExecute 4 = false) ∧
    (poeRead 8 = false ∧ poeWrite 8 = false ∧ poeExecute 8 = false) := by
  decide +kernel

abbrev pieState (el : ExceptionLevel) (s : S1PieRegs := {})
    (scr hcr hcrx cpacr : UInt64 := 0) (pstate : PState := {}) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { pstate with el := el, i := true }
             vbarEl1 := 0x500000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx, cpacrEl1 := cpacr
             fgt2 := { s1pie := s } } }

abbrev pieCfgScr : UInt64 := scrHxenBit ||| scrTcr2enBit ||| scrPienBit

abbrev pieRunWord (m : MachineState) (w : UInt32) (x1 : UInt64 := 0) : MachineState :=
  let m0 := { m with
    cpu := { m.cpu with mem := m.cpu.mem.write32 m.cpu.pc w, regs := m.cpu.regs.set (x 1) x1 } }
  match stepSystemWithSysRegs m0 with
  | .running m' => m'
  | _ => {}

abbrev pieRunInstr (m : MachineState) (i : Instr) (x1 : UInt64 := 0) : MachineState :=
  pieRunWord m (encode i) x1

theorem s1pie_register_access_and_traps :
    let sBase : S1PieRegs := {}
    let mOn := pieState .el1 sBase pieCfgScr 0 hcrxTcr2enBit
    let wPir := pieRunInstr mOn (.msr .pirEl1 (x 1)) 0x123456789ABCDEF0
    let rPir := pieRunWord { wPir with cpu := { wPir.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .pirEl1))
    let wPire0 := pieRunInstr mOn (.msr .pire0El1 (x 1)) 0xFEDCBA9876543210
    let wPor1 := pieRunInstr mOn (.msr .porEl1 (x 1)) 0xFFFFFFFFFFFFFFFF
    let wPor0 := pieRunInstr mOn (.msr .porEl0 (x 1)) 0x1122334455667788
    let wTcr2 := pieRunInstr mOn (.msr .tcr2El1 (x 1)) 0xFFFFFFFFFFFFFFFF
    let rTcr2 := pieRunWord { wTcr2 with cpu := { wTcr2.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .tcr2El1))
    let rId := pieRunWord mOn (encode (.mrs (x 0) .idAa64Mmfr3El1))
    -- EL12 alias at EL2 accesses EL1 storage.
    let mEl2 := pieState .el2 { sBase with pirEl1 := 0xAA }
      pieCfgScr 0 0
    let rEl12El2 := pieRunWord mEl2 (encode (.mrs (x 0) .pirEl12))
    -- EL12 from EL1 without NV traps to EL2.
    let rEl12Trap := pieRunWord mOn (encode (.mrs (x 0) .pirEl12))
    -- SCR_EL3.PIEn=0 traps EL1 PIR access to EL3.
    let mNoPien := pieState .el1 sBase (scrHxenBit ||| scrTcr2enBit)
      0 hcrxTcr2enBit
    let rNoPien := pieRunWord mNoPien (encode (.mrs (x 0) .pirEl1))
    -- HFGRTR_EL2 bit 58 traps EL1 PIR_EL1 read to EL2.
    let mFgt := { mOn with sys := { mOn.sys with scrEl3 := pieCfgScr ||| scrFgtenBit, hfgrtrEl2 := (1 : UInt64) <<< 58 } }
    let rFgt := pieRunWord mFgt (encode (.mrs (x 0) .pirEl1))
    -- HCRX_EL2.TCR2En=0 traps TCR2_EL1 access to EL2.
    let mNoHcrx := pieState .el1 sBase pieCfgScr 0 0
    let rNoHcrx := pieRunWord mNoHcrx (encode (.mrs (x 0) .tcr2El1))
    -- SCR_EL3.TCR2En=0 traps TCR2_EL1 access to EL3.
    let mNoTcr2 := pieState .el1 sBase (scrHxenBit ||| scrPienBit) 0 hcrxTcr2enBit
    let rNoTcr2 := pieRunWord mNoTcr2 (encode (.mrs (x 0) .tcr2El1))
    -- EL0 POR_EL0 read is gated by CPACR_EL1.E0POE.
    let sPor0 : S1PieRegs := { porEl0 := 0x55AA55AA }
    let mEl0NoCap := pieState .el0 sPor0 pieCfgScr 0 hcrxTcr2enBit 0
    let rEl0Trap := pieRunWord mEl0NoCap (encode (.mrs (x 0) .porEl0))
    let mEl0Cap := pieState .el0 sPor0 pieCfgScr 0 hcrxTcr2enBit cpacrE0poeBit
    let rEl0Ok := pieRunWord mEl0Cap (encode (.mrs (x 0) .porEl0))
    rPir.cpu.getReg (x 0) = 0x123456789ABCDEF0 ∧
    rPir.cpu.pc = 0x2004 ∧
    wPire0.sys.fgt2.s1pie.pire0El1 = 0xFEDCBA9876543210 ∧
    wPor1.sys.fgt2.s1pie.porEl1 = 0xFFFFFFFF ∧
    wPor0.sys.fgt2.s1pie.porEl0 = 0x55667788 ∧
    rTcr2.cpu.getReg (x 0) = 0xC82E ∧
    rId.cpu.getReg (x 0) = 0x0000001100111100 ∧
    rEl12El2.cpu.getReg (x 0) = 0xAA ∧ rEl12El2.cpu.pc = 0x2004 ∧
    rEl12Trap.sys.currentEl = .el2 ∧ rEl12Trap.cpu.pc = 0x800400 ∧
    rEl12Trap.sys.esrEl2 = esrForSysRegTrap .pirEl12 false (x 0) ∧
    rNoPien.sys.currentEl = .el3 ∧ rNoPien.cpu.pc = 0x600400 ∧
    rNoPien.sys.esrEl3 = esrForSysRegTrap .pirEl1 false (x 0) ∧
    rFgt.sys.currentEl = .el2 ∧ rFgt.cpu.pc = 0x800400 ∧
    rFgt.sys.esrEl2 = esrForSysRegTrap .pirEl1 false (x 0) ∧
    rNoHcrx.sys.currentEl = .el2 ∧ rNoHcrx.cpu.pc = 0x800400 ∧
    rNoHcrx.sys.esrEl2 = esrForSysRegTrap .tcr2El1 false (x 0) ∧
    rNoTcr2.sys.currentEl = .el3 ∧ rNoTcr2.cpu.pc = 0x600400 ∧
    rNoTcr2.sys.esrEl3 = esrForSysRegTrap .tcr2El1 false (x 0) ∧
    rEl0Trap.sys.currentEl = .el1 ∧ rEl0Trap.cpu.pc = 0x500400 ∧
    rEl0Trap.sys.esrEl1 = esrForSysRegTrap .porEl0 false (x 0) ∧
    rEl0Ok.sys.currentEl = .el0 ∧ rEl0Ok.cpu.pc = 0x2004 ∧
    rEl0Ok.cpu.getReg (x 0) = 0x55AA55AA := by
  native_decide

def pieMmuTables (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x34003
  mem.write64 0x34080 leaf

def pieMmuState (leaf : UInt64) (s : S1PieRegs)
    (el : ExceptionLevel := .el1) (scr : UInt64 := pieCfgScr)
    (hcrx : UInt64 := hcrxTcr2enBit) (pstate : PState := {}) : MachineState :=
  { cpu := { pc := 0x400000, mem := pieMmuTables leaf }
    sys := { currentEl := el
             pstate := { pstate with el := el, spSel := el != .el0, i := true }
             vbarEl1 := 0x500000, vbarEl2 := 0x800000
             sctlrEl1 := 1, ttbr0El1 := 0x1000
             scrEl3 := scr, hcrxEl2 := hcrx
             fgt2 := { s1pie := s } } }

abbrev piePerm (m : MachineState) (access : AccessType)
    (priv : AccessPrivilege) : Bool :=
  match translateStage1For m 0x10000 access priv with
  | .ok _ _ => true
  | .fault _ => false

def pieLeaf (pi : Nat) (po : Nat := 0) : UInt64 :=
  let piBits :=
    (if (pi &&& 8) != 0 then (1 : UInt64) <<< 54 else 0) |||
    (if (pi &&& 4) != 0 then (1 : UInt64) <<< 53 else 0) |||
    (if (pi &&& 2) != 0 then (1 : UInt64) <<< 51 else 0) |||
    (if (pi &&& 1) != 0 then (1 : UInt64) <<< 6 else 0)
  let poBits := (UInt64.ofNat (po &&& 7)) <<< 60
  (0x80000 : UInt64) ||| 0x403 ||| piBits ||| poBits

abbrev pieNibbleAt (perm : Nat) (idx : Nat) : UInt64 :=
  (UInt64.ofNat (perm &&& 0xF)) <<< UInt64.ofNat (4 * idx)

theorem s1pie_indirect_permissions_and_gcs :
    let leaf0 := pieLeaf 0 0
    let pie := tcr2PieBit
    let sRW : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0xC 0 }
    let mRW := pieMmuState leaf0 sRW
    let sRX : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0xA 0 }
    let mRX := pieMmuState leaf0 sRX
    -- Index 10 uses descriptor bits [54:53] and [51]; PIR nibble 10 = RX,
    -- while nibble 0 = RW (must not be selected).
    let leaf10 := pieLeaf 10 0
    let pir10 : UInt64 := pieNibbleAt 0xA 10 ||| pieNibbleAt 0xC 0
    let mIdx10 := pieMmuState leaf10 { tcr2El1 := pie, pirEl1 := pir10 }
    -- EL0 uses PIRE0_EL1 while EL1 uses PIR_EL1.
    let sUser : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0xC 0, pire0El1 := pieNibbleAt 0x8 0 }
    let mUser := pieMmuState leaf0 sUser
    -- Conflict px with uw clears both privileged and unprivileged perms.
    let sConflict : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0x3 0, pire0El1 := pieNibbleAt 0x5 0 }
    let mConflict := pieMmuState leaf0 sConflict
    -- GCS indirect permission bit from PIE code 0x9; PIRE0 controls EL0.
    let sGcsK : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0x9 0, pire0El1 := pieNibbleAt 0x8 0 }
    let mGcsK := pieMmuState leaf0 sGcsK
    let sGcsU : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0x8 0, pire0El1 := pieNibbleAt 0x9 0 }
    let mGcsU := pieMmuState leaf0 sGcsU (el := .el0)
    -- PAN with PIE: nonzero unprivileged perms clear privileged R/W, not X.
    let sPan : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0xE 0, pire0El1 := pieNibbleAt 0x1 0 }
    let mPan := pieMmuState leaf0 sPan (pstate := { pan := true })
    let mNoPan := pieMmuState leaf0 sPan
    -- WXN (code 6) clears execute without overlay, and clears overlay write
    -- when overlay execute is present.
    let sWxn : S1PieRegs := { tcr2El1 := pie, pirEl1 := pieNibbleAt 0x6 0 }
    let mWxn := pieMmuState leaf0 sWxn
    let sWxnPoe : S1PieRegs := { tcr2El1 := pie ||| tcr2PoeBit, pirEl1 := pieNibbleAt 0x6 0, porEl1 := pieNibbleAt 0x7 0 }
    let mWxnPoe := pieMmuState leaf0 sWxnPoe
    piePerm mRW .read .kernel && piePerm mRW .write .kernel &&
    !piePerm mRW .execute .kernel &&
    piePerm mRX .read .kernel && !piePerm mRX .write .kernel &&
    piePerm mRX .execute .kernel &&
    piePerm mIdx10 .read .kernel && !piePerm mIdx10 .write .kernel &&
    piePerm mIdx10 .execute .kernel &&
    piePerm mUser .read .kernel && piePerm mUser .write .kernel &&
    !piePerm mUser .execute .kernel &&
    piePerm mUser .read .user && !piePerm mUser .write .user &&
    !piePerm mUser .execute .user &&
    !piePerm mConflict .read .kernel && !piePerm mConflict .write .kernel &&
    !piePerm mConflict .read .user && !piePerm mConflict .write .user &&
    piePerm mGcsK .read .kernel && piePerm mGcsK .gcsRead .kernel &&
    piePerm mGcsK .gcsWrite .kernel &&
    !piePerm mGcsK .gcsRead .user &&
    piePerm mGcsU .gcsRead .user && piePerm mGcsU .gcsWrite .user &&
    !piePerm mGcsU .gcsRead .kernel &&
    !piePerm mPan .read .kernel && !piePerm mPan .write .kernel &&
    piePerm mPan .execute .kernel &&
    piePerm mNoPan .read .kernel && piePerm mNoPan .write .kernel &&
    piePerm mWxn .read .kernel && piePerm mWxn .write .kernel &&
    !piePerm mWxn .execute .kernel &&
    piePerm mWxnPoe .read .kernel && !piePerm mWxnPoe .write .kernel &&
    piePerm mWxnPoe .execute .kernel := by
  native_decide

theorem s1poe_overlay_permissions :
    let leafPo2 := pieLeaf 0 2
    let poe := tcr2PoeBit
    let sZero : S1PieRegs := { tcr2El1 := poe, porEl1 := pieNibbleAt 0 2 }
    let sR : S1PieRegs := { tcr2El1 := poe, porEl1 := pieNibbleAt 1 2 }
    let sW : S1PieRegs := { tcr2El1 := poe, porEl1 := pieNibbleAt 4 2 }
    let sRWX : S1PieRegs := { tcr2El1 := poe, porEl1 := pieNibbleAt 7 2 }
    let mZero := pieMmuState leafPo2 sZero
    let mR := pieMmuState leafPo2 sR
    let mW := pieMmuState leafPo2 sW
    let mRWX := pieMmuState leafPo2 sRWX
    -- POE disabled: POR is ignored.
    let mPoeOff := pieMmuState leafPo2 { tcr2El1 := 0, porEl1 := pieNibbleAt 0 2 }
    -- PIE overlay applied (nibble bit3=0) plus POE.
    let sPiePoe : S1PieRegs := { tcr2El1 := tcr2PieBit ||| tcr2PoeBit, pirEl1 := pieNibbleAt 0x5 0, porEl1 := pieNibbleAt 1 2 }
    let mPiePoe := pieMmuState leafPo2 sPiePoe
    -- PIE permission 0xC has overlay=false, so POE zero is ignored.
    let sPieNoOv : S1PieRegs := { tcr2El1 := tcr2PieBit ||| tcr2PoeBit, pirEl1 := pieNibbleAt 0xC 0, porEl1 := pieNibbleAt 0 2 }
    let mPieNoOv := pieMmuState leafPo2 sPieNoOv
    -- Reserved POE encoding 1xxx denies access.
    let mReserved := pieMmuState leafPo2 { tcr2El1 := poe, porEl1 := pieNibbleAt 8 2 }
    -- EL0 uses E0POE and POR_EL0.
    let sUser : S1PieRegs := { tcr2El1 := tcr2PieBit ||| tcr2E0poeBit, pire0El1 := pieNibbleAt 0x5 0, porEl0 := pieNibbleAt 1 2 }
    let mUser := pieMmuState leafPo2 sUser (el := .el0)
    let mUserNoE0 := pieMmuState leafPo2
      { sUser with tcr2El1 := tcr2PieBit } (el := .el0)
    !piePerm mZero .read .kernel && !piePerm mZero .write .kernel &&
    !piePerm mZero .execute .kernel &&
    piePerm mR .read .kernel && !piePerm mR .write .kernel &&
    !piePerm mR .execute .kernel &&
    !piePerm mW .read .kernel && piePerm mW .write .kernel &&
    !piePerm mW .execute .kernel &&
    piePerm mRWX .read .kernel && piePerm mRWX .write .kernel &&
    piePerm mRWX .execute .kernel &&
    piePerm mPoeOff .read .kernel && piePerm mPoeOff .write .kernel &&
    piePerm mPiePoe .read .kernel && !piePerm mPiePoe .write .kernel &&
    piePerm mPieNoOv .read .kernel && piePerm mPieNoOv .write .kernel &&
    !piePerm mReserved .read .kernel &&
    piePerm mUser .read .user && !piePerm mUser .write .user &&
    piePerm mUserNoE0 .read .user && piePerm mUserNoE0 .write .user := by
  native_decide

theorem s1pie_gcs_execution_and_tlb_recheck :
    let leaf := pieLeaf 0 0
    let sRun : S1PieRegs := { tcr2El1 := tcr2PieBit, pirEl1 := pieNibbleAt 0x9 0 }
    -- Reuse the GCS MMU page map: VA 0x12000 -> PA 0x82000 with a leaf
    -- descriptor selected by PIE index 0 and no direct bit-55 GCS bit.
    let mem := Memory.zero
    let mem := mem.write64 0x1000 0x2003
    let mem := mem.write64 0x2000 0x3003
    let mem := mem.write64 0x3000 0x34003
    let mem := mem.write64 0x34080 leaf
    let mem := mem.write64 0x34090 0x0000000000082403
    let mem := mem.write32 0x400000 (encode (.vFp (.misc (.smeZtOp
      (.gcs (.pushm (x 0)))))))
    let mem := mem.write32 0x400004 (encode (.vFp (.misc (.smeZtOp
      (.gcs (.popm (x 2)))))))
    let gcs : GcsRegs := { gcscrEl1 := gcscrPcrselBit ||| gcscrPushmenBit, gcsprEl1 := 0x12040 }
    let sRun := { sRun with
      tcr2El1 := tcr2PieBit, pirEl1 := pieNibbleAt 0x9 0 }
    let m0 :=
      { cpu := { pc := 0x400000, mem := mem, regs := (RegFile.zero.set (x 0) 0xBEEF).set (x 2) 0x99 }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000
                 scrEl3 := pieCfgScr ||| scrGcsenBit, hcrxEl2 := hcrxTcr2enBit ||| hcrxGcsenBit
                 fgt2 := { gcs := gcs, s1pie := sRun } } }
    let m1 := pieRunWord m0 (encode (.vFp (.misc (.smeZtOp
      (.gcs (.pushm (x 0))))))) 0xBEEF
    -- On the TLB hit for POPM, change PIR to remove GCS permission; the TLB
    -- entry must be rechecked against the updated PIR_EL1.
    let sDenied := { sRun with pirEl1 := pieNibbleAt 0x8 0 }
    let m2in := { m1 with cpu := { m1.cpu with pc := 0x400004, mem := m1.cpu.mem }, sys := { m1.sys with fgt2 := { m1.sys.fgt2 with s1pie := sDenied } } }
    let m2 := pieRunWord m2in (encode (.vFp (.misc (.smeZtOp
      (.gcs (.popm (x 2)))))))
    m1.cpu.pc = 0x400004 ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x12038 ∧
    m1.cpu.mem.read64 0x82038 = 0xBEEF ∧
    m1.tlb.entries.length = 1 ∧
    m2.sys.currentEl = .el1 ∧
    m2.cpu.pc = 0x500200 ∧
    m2.sys.farEl1 = 0x12038 ∧
    m2.sys.elrEl1 = 0x400004 ∧
    m2.sys.esrEl1 = (0x9000000F : UInt32) ∧
    m2.sys.fgt2.gcs.gcsprEl1 = 0x12038 ∧
    m2.cpu.getReg (x 2) = 0x99 := by
  native_decide

theorem s1pie_el2_el3_register_access :
    let m2 := pieState .el2 {} pieCfgScr 0 0
    let wPir2 := pieRunInstr m2 (.msr .pirEl2 (x 1)) 0x1111222233334444
    let wPire02 := pieRunInstr m2 (.msr .pire0El2 (x 1)) 0x5555666677778888
    let wPor2 := pieRunInstr m2 (.msr .porEl2 (x 1)) 0xFFFFFFFFFFFFFFFF
    let wTcr2 := pieRunInstr m2 (.msr .tcr2El2 (x 1)) 0xFFFFFFFFFFFFFFFF
    let rPir2 := pieRunWord { wPir2 with cpu := { wPir2.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .pirEl2))
    let rPire02 := pieRunWord { wPire02 with cpu := { wPire02.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .pire0El2))
    let rPor2 := pieRunWord { wPor2 with cpu := { wPor2.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .porEl2))
    let rTcr2 := pieRunWord { wTcr2 with cpu := { wTcr2.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .tcr2El2))
    let wPir12 := pieRunInstr m2 (.msr .pirEl12 (x 1)) 0xAAAABBBBCCCCDDDD
    let rPir12 := pieRunWord { wPir12 with cpu := { wPir12.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .pirEl12))
    let m3 := pieState .el3 {}
    let wPir3 := pieRunInstr m3 (.msr .pirEl3 (x 1)) 0x123456789ABCDEF0
    let wPor3 := pieRunInstr m3 (.msr .porEl3 (x 1)) 0xFFFFFFFFFFFFFFFF
    let rPir3 := pieRunWord { wPir3 with cpu := { wPir3.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .pirEl3))
    let rPor3 := pieRunWord { wPor3 with cpu := { wPor3.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .porEl3))
    let m3Fg := { m3 with sys := { m3.sys with fgwte3El3 := (1 : UInt64) <<< 14 } }
    let rPir3Trap := pieRunInstr m3Fg (.msr .pirEl3 (x 1)) 0x4444
    rPir2.cpu.getReg (x 0) = 0x1111222233334444 ∧
    rPire02.cpu.getReg (x 0) = 0x5555666677778888 ∧
    rPor2.cpu.getReg (x 0) = 0xFFFFFFFF ∧
    rTcr2.cpu.getReg (x 0) = 0xC82E ∧
    rPir12.cpu.getReg (x 0) = 0xAAAABBBBCCCCDDDD ∧
    rPir3.cpu.getReg (x 0) = 0x123456789ABCDEF0 ∧
    rPor3.cpu.getReg (x 0) = 0xFFFFFFFF ∧
    rPir3Trap.sys.currentEl = .el3 ∧
    rPir3Trap.cpu.pc = 0x600400 ∧
    rPir3Trap.sys.elrEl3 = 0x2004 ∧
    rPir3Trap.sys.esrEl3 = esrForSysRegTrap .pirEl3 true (x 1) ∧
    rPir3Trap.sys.fgt2.s1pie.pirEl3 = 0 := by
  native_decide
