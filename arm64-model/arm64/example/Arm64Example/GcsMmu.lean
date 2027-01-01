-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 1200000

/-! FEAT_GCS accesses through the stage-1 and stage-2 MMU:
    GCSPUSHM/GCSPOPM/PUSHX/POPX/POPCX/SS1/SS2 and GCSSTR/GCSSTTR use
    AccessType_GCS translation, the model descriptor bit [55] GCS permission,
    GCS 8-byte alignment faults (DFSC 0x21) even when the MMU is disabled,
    WnR in GCS Data Abort ESR, and implicit BL/RET GCS linkage. Guest GCS
    accesses follow stage-1 -> stage-2, raise stage-2 Data Abort to EL2, and
    honor modeled VTCR_EL2.GCSH / AssuredOnly permission checks. -/

abbrev gcsMmuInstr (op : GcsOp) : Instr :=
  .vFp (.misc (.smeZtOp (.gcs op)))

abbrev gcsMmuBit : UInt64 := (1 : UInt64) <<< 55
abbrev gcsMmuAssured1 : UInt64 := (1 : UInt64) <<< 52
abbrev gcsMmuAssured2 : UInt64 := (1 : UInt64) <<< 58

/-- Stage-1 4K page tables for the GCS MMU tests:
    VA 0x10000 -> PA 0x80000 with model GCS permission;
    VA 0x11000 -> PA 0x81000 without GCS permission;
    VA 0x12000 -> PA 0x82000 with model GCS permission;
    VA 0x13000 unmapped. -/
def gcsMmuTables : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x34003
  let mem := mem.write64 0x34080 (0x80000 ||| 0x403 ||| gcsMmuBit)
  let mem := mem.write64 0x34088 0x81403
  mem.write64 0x34090 (0x82000 ||| 0x403 ||| gcsMmuBit)

def gcsMmuCode (w0 w1 : UInt32) : Memory :=
  (gcsMmuTables.write32 0x400000 w0).write32 0x400004 w1

abbrev gcsMmuState (mem : Memory) (el : ExceptionLevel) (gcs : GcsRegs)
    (x0 x1 x2 x30 : UInt64 := 0) (hcr : UInt64 := 0)
    (pstate : PState := {}) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem,
             regs := (((RegFile.zero.set (x 0) x0).set (x 1) x1).set (x 2) x2).set (x 30) x30 }
    sys := { currentEl := el
             pstate := { pstate with el := el, spSel := pstate.spSel || (el != .el0), i := true }
             vbarEl1 := 0x500000, vbarEl2 := 0x800000
             sctlrEl1 := 1, ttbr0El1 := 0x1000
             scrEl3 := scrGcsenBit ||| scrHxenBit
             hcrEl2 := hcr, hcrxEl2 := hcrxGcsenBit
             fgt2 := { gcs := gcs } } }

abbrev gcsMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

abbrev gcsMmuCfgOn (ptr : UInt64) : GcsRegs :=
  { gcscrEl1 := gcscrPcrselBit ||| gcscrPushmenBit ||| gcscrRvchkenBit |||
                  gcscrStrenBit,
    gcsprEl1 := ptr }

theorem gcs_mmu_pushm_popm_stage1_tlb :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.pushm (x 0))))
      (encode (gcsMmuInstr (.popm (x 2))))
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x12040) 0xCAFEBAB0 0 0x99
    let m1 := gcsMmuStep m0
    let m2 := gcsMmuStep m1
    m1.cpu.pc = 0x400004 ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x12038 ∧
    m1.cpu.mem.read64 0x82038 = 0xCAFEBAB0 ∧
    m1.tlb.entries.length = 1 ∧
    m2.cpu.pc = 0x400008 ∧
    m2.sys.fgt2.gcs.gcsprEl1 = 0x12040 ∧
    m2.cpu.getReg (x 2) = 0xCAFEBAB0 ∧
    m2.tlb.entries.length = 1 ∧
    m2.sys.esrEl1 = 0 := by
  native_decide

theorem gcs_mmu_stage1_permission_fault_write :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.pushm (x 0)))) 0
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x11008) 0x1234 0 0
    let m1 := gcsMmuStep m0
    m1.sys.currentEl = .el1 ∧
    m1.cpu.pc = 0x500200 ∧
    m1.sys.farEl1 = 0x11000 ∧
    m1.sys.elrEl1 = 0x400000 ∧
    m1.sys.esrEl1 = (0x9000004F : UInt32) ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x11008 ∧
    m1.cpu.mem.read64 0x81000 = 0 ∧
    m1.tlb.entries.length = 0 := by
  native_decide

theorem gcs_mmu_stage1_permission_fault_read :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.popm (x 2)))) 0
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x11000) 0 0 0x99
    let m1 := gcsMmuStep m0
    m1.cpu.pc = 0x500200 ∧
    m1.sys.farEl1 = 0x11000 ∧
    m1.sys.elrEl1 = 0x400000 ∧
    m1.sys.esrEl1 = (0x9000000F : UInt32) ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x11000 ∧
    m1.cpu.getReg (x 2) = 0x99 := by
  native_decide

theorem gcs_mmu_stage1_el0_and_tge_fault_routing :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.popm (x 2)))) 0
    let cfg0 : GcsRegs :=
      { gcscre0El1 := gcscrPcrselBit ||| gcscre0NtrBit, gcsprEl0 := 0x11000 }
    let mEl1 := gcsMmuState mem .el0 cfg0 0 0 0x99
    let rEl1 := gcsMmuStep mEl1
    let mTge := gcsMmuState mem .el0 cfg0 0 0 0x99 0 hcrTgeBit
    let rTge := gcsMmuStep mTge
    rEl1.sys.currentEl = .el1 ∧
    rEl1.cpu.pc = 0x500400 ∧
    rEl1.sys.farEl1 = 0x11000 ∧
    rEl1.sys.elrEl1 = 0x400000 ∧
    rEl1.sys.esrEl1 = (0x9000000F : UInt32) ∧
    rTge.sys.currentEl = .el2 ∧
    rTge.cpu.pc = 0x800400 ∧
    rTge.sys.farEl2 = 0x11000 ∧
    rTge.sys.elrEl2 = 0x400000 ∧
    rTge.sys.esrEl2 = (0x9000000F : UInt32) ∧
    rTge.cpu.getReg (x 2) = 0x99 := by
  native_decide

theorem gcs_mmu_alignment_and_unmapped_faults :
    let wStr := encode (gcsMmuInstr (.str false (x 2) (x 1)))
    let memStr := gcsMmuCode wStr 0
    let mAlign := gcsMmuState memStr .el1 (gcsMmuCfgOn 0x12040) 0 0x12004 0xDEAD
    let rAlign := gcsMmuStep mAlign
    let mUnmap := gcsMmuState memStr .el1 (gcsMmuCfgOn 0x12040) 0 0x13000 0xDEAD
    let rUnmap := gcsMmuStep mUnmap
    -- Alignment fault also applies when the MMU is disabled.
    let mNoMmu := gcsMmuState memStr .el1 (gcsMmuCfgOn 0x12040) 0 0x12004 0xDEAD
    let mNoMmu := { mNoMmu with sys := { mNoMmu.sys with sctlrEl1 := 0 } }
    let rNoMmu := gcsMmuStep mNoMmu
    let wPop := encode (gcsMmuInstr (.popm (x 2)))
    let memPop := gcsMmuCode wPop 0
    let mPop := gcsMmuState memPop .el1 (gcsMmuCfgOn 0x13000) 0 0 0x99
    let rPop := gcsMmuStep mPop
    rAlign.cpu.pc = 0x500200 ∧
    rAlign.sys.farEl1 = 0x12004 ∧
    rAlign.sys.elrEl1 = 0x400000 ∧
    rAlign.sys.esrEl1 = (0x90000061 : UInt32) ∧
    rAlign.cpu.mem.read64 0x82000 = 0 ∧
    rUnmap.cpu.pc = 0x500200 ∧
    rUnmap.sys.farEl1 = 0x13000 ∧
    rUnmap.sys.elrEl1 = 0x400000 ∧
    rUnmap.sys.esrEl1 = (0x90000044 : UInt32) ∧
    rUnmap.cpu.mem.read64 0x13000 = 0 ∧
    rNoMmu.cpu.pc = 0x500200 ∧
    rNoMmu.sys.farEl1 = 0x12004 ∧
    rNoMmu.sys.elrEl1 = 0x400000 ∧
    rNoMmu.sys.esrEl1 = (0x90000061 : UInt32) ∧
    rPop.cpu.pc = 0x500200 ∧
    rPop.sys.farEl1 = 0x13000 ∧
    rPop.sys.elrEl1 = 0x400000 ∧
    rPop.sys.esrEl1 = (0x90000004 : UInt32) ∧
    rPop.cpu.getReg (x 2) = 0x99 ∧
    rPop.sys.fgt2.gcs.gcsprEl1 = 0x13000 := by
  native_decide

theorem gcs_mmu_stack_switch_translation :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.ss1 (x 0))))
      (encode (gcsMmuInstr (.ss2 (x 1))))
    let mem := mem.write64 0x82000 0x12001
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x12080) 0x12000 0 0
    let m1 := gcsMmuStep m0
    -- SS2 starts at 0x12000 with the in-progress cap pointing back to 0x12080.
    let mem2 := gcsMmuCode (encode (gcsMmuInstr (.ss2 (x 1)))) 0
    let mem2 := mem2.write64 0x82000 0x12085
    let m2 := gcsMmuState mem2 .el1 (gcsMmuCfgOn 0x12000) 0 0x77 0
    let r2 := gcsMmuStep m2
    m1.cpu.pc = 0x400004 ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x12000 ∧
    m1.cpu.mem.read64 0x82000 = 0x12085 ∧
    m1.tlb.entries.length = 1 ∧
    r2.cpu.pc = 0x400004 ∧
    r2.sys.fgt2.gcs.gcsprEl1 = 0x12008 ∧
    r2.cpu.getReg (x 1) = 0x12078 ∧
    r2.cpu.mem.read64 0x82078 = 0x12001 ∧
    r2.tlb.entries.length = 1 := by
  native_decide

theorem gcs_mmu_ss1_permission_fault_no_write :
    let mem := gcsMmuCode (encode (gcsMmuInstr (.ss1 (x 0)))) 0
    let mem := mem.write64 0x81000 0x11001
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x12080) 0x11000 0 0
    let m1 := gcsMmuStep m0
    m1.cpu.pc = 0x500200 ∧
    m1.sys.farEl1 = 0x11000 ∧
    m1.sys.elrEl1 = 0x400000 ∧
    m1.sys.esrEl1 = (0x9000004F : UInt32) ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x12080 ∧
    m1.cpu.mem.read64 0x81000 = 0x11001 := by
  native_decide

theorem gcs_mmu_pushx_popx_translation :
    let mem := gcsMmuCode (encode (gcsMmuInstr .pushx))
      (encode (gcsMmuInstr .popx))
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x12040) 0 0 0 0x55AA
    let m0 := { m0 with sys := { m0.sys with elrEl1 := 0x1234, spsrEl1 := { el := .el1, spSel := true } } }
    let m1 := gcsMmuStep m0
    let m2 := gcsMmuStep m1
    m1.sys.fgt2.gcs.gcsprEl1 = 0x12020 ∧
    m1.cpu.mem.read64 0x82020 = 9 ∧
    m1.cpu.mem.read64 0x82028 = 0x1234 ∧
    m1.cpu.mem.read64 0x82030 = packPState { el := .el1, spSel := true } ∧
    m1.cpu.mem.read64 0x82038 = 0x55AA ∧
    m1.tlb.entries.length = 1 ∧
    m2.sys.fgt2.gcs.gcsprEl1 = 0x12040 ∧
    m2.cpu.pc = 0x400008 ∧
    m2.tlb.entries.length = 1 := by
  native_decide

theorem gcs_mmu_pushx_permission_fault_no_partial_write :
    let mem := gcsMmuCode (encode (gcsMmuInstr .pushx)) 0
    let mem := mem.write64 0x81000 0xAAAAAAAAAAAAAAAA
    let mem := mem.write64 0x81008 0xBBBBBBBBBBBBBBBB
    let m0 := gcsMmuState mem .el1 (gcsMmuCfgOn 0x11040) 0 0 0 0x55AA
    let m1 := gcsMmuStep m0
    m1.cpu.pc = 0x500200 ∧
    m1.sys.farEl1 = 0x11020 ∧
    m1.sys.elrEl1 = 0x400000 ∧
    m1.sys.esrEl1 = (0x9000004F : UInt32) ∧
    m1.sys.fgt2.gcs.gcsprEl1 = 0x11040 ∧
    m1.cpu.mem.read64 0x81000 = 0xAAAAAAAAAAAAAAAA ∧
    m1.cpu.mem.read64 0x81008 = 0xBBBBBBBBBBBBBBBB := by
  native_decide

theorem gcs_mmu_gcsstr_unpriv_privilege :
    -- GCSSTTR at EL1 with UAO=0 uses EL0 privilege; here it is untrapped and
    -- translated with GCS write permission on the mapped page.
    let w := encode (gcsMmuInstr (.str true (x 2) (x 1)))
    let mem := gcsMmuCode w 0
    let m0 := gcsMmuState mem .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrStrenBit, gcsprEl1 := 0x12000 }
      0 0x12040 0xDEAD
    let m1 := gcsMmuStep m0
    -- With UAO=1 at EL1, IsUnprivAccessPriv is true so CheckGCSSTREnabled
    -- traps because STREn=0.
    let mTrap := gcsMmuState mem .el1
      { gcscrEl1 := gcscrPcrselBit, gcsprEl1 := 0x12000 }
      0 0x12040 0xDEAD
    let mTrap := { mTrap with sys := { mTrap.sys with
      pstate := { mTrap.sys.pstate with uao := true } } }
    let rTrap := gcsMmuStep mTrap
    m1.cpu.pc = 0x400004 ∧
    m1.cpu.mem.read64 0x82040 = 0xDEAD ∧
    m1.tlb.entries.length = 1 ∧
    rTrap.sys.currentEl = .el1 ∧
    rTrap.sys.esrEl1 = esrForGcsStrtrap (x 1) (x 2) ∧
    rTrap.cpu.pc = 0x500200 ∧
    rTrap.cpu.mem.read64 0x82040 = 0 := by
  native_decide

theorem gcs_mmu_implicit_bl_ret :
    let mem := gcsMmuCode (encode (.bl 4)) (encode (.ret (x 30)))
    -- BL pushes PC+4 onto the translated GCS page.
    let mBl0 := gcsMmuState mem .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrRvchkenBit, gcsprEl1 := 0x12040 }
    let mBl := gcsMmuStep mBl0
    -- RET reads the translated record at 0x12040 and branches to 0x400100.
    let memRet := (gcsMmuCode (encode (.ret (x 30))) 0).write64 0x82040 0x400100
    let mRet0 := gcsMmuState memRet .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrRvchkenBit, gcsprEl1 := 0x12040 }
      0 0 0 0x400100
    let mRet := gcsMmuStep mRet0
    -- Wrong X30 return value triggers GCS Data Check after the translated load.
    let mBad0 := gcsMmuState memRet .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrRvchkenBit, gcsprEl1 := 0x12040 }
      0 0 0 0x400200
    let mBad := gcsMmuStep mBad0
    -- Unmapped GCS page faults the implicit access.
    let memFault := gcsMmuCode (encode (.bl 4)) 0
    let mFault0 := gcsMmuState memFault .el1
      { gcscrEl1 := gcscrPcrselBit, gcsprEl1 := 0x13040 }
    let mFault := gcsMmuStep mFault0
    mBl.cpu.getReg (x 30) = 0x400004 ∧
    mBl.cpu.pc = 0x400010 ∧
    mBl.sys.fgt2.gcs.gcsprEl1 = 0x12038 ∧
    mBl.cpu.mem.read64 0x82038 = 0x400004 ∧
    mBl.tlb.entries.length = 1 ∧
    mRet.cpu.pc = 0x400100 ∧
    mRet.sys.fgt2.gcs.gcsprEl1 = 0x12048 ∧
    mRet.cpu.mem.read64 0x82040 = 0x400100 ∧
    mRet.tlb.entries.length = 1 ∧
    mBad.sys.currentEl = .el1 ∧
    mBad.cpu.pc = 0x500200 ∧
    mBad.sys.elrEl1 = 0x400000 ∧
    mBad.sys.esrEl1 = esrForGcsDataCheck gcsItPret (x 30).val.toUInt32 ∧
    mBad.sys.fgt2.gcs.gcsprEl1 = 0x12040 ∧
    mFault.cpu.pc = 0x500200 ∧
    mFault.sys.farEl1 = 0x13038 ∧
    mFault.sys.elrEl1 = 0x400000 ∧
    mFault.sys.esrEl1 = (0x90000044 : UInt32) ∧
    mFault.sys.fgt2.gcs.gcsprEl1 = 0x13040 ∧
    mFault.cpu.getReg (x 30) = 0 := by
  native_decide

/-! Guest stage-2 tests. -/

def gcsGuestTables : Memory :=
  -- Stage-1 4K tables: VA 0x10000 -> IPA 0x50000 (GCS allowed, assured),
  -- VA 0x11000 -> IPA 0x51000 (GCS allowed, assured), VA 0x12000 -> IPA 0x52000
  -- (missing model GCS permission bit -> stage-1 permission fault).
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x34003
  let mem := mem.write64 0x34080 (0x50000 ||| 0x403 ||| gcsMmuBit ||| gcsMmuAssured1)
  let mem := mem.write64 0x34088 (0x51000 ||| 0x403 ||| gcsMmuBit ||| gcsMmuAssured1)
  let mem := mem.write64 0x34090 (0x52000 ||| 0x403)
  -- Stage-2 4K tables at 0x30000.
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  -- IPA 0x50000 -> PA 0x80000, IPA 0x51000 -> PA 0x81000 with AssuredOnly,
  -- IPA 0x52000 -> PA 0x82000.
  let mem := mem.write64 0x33280 (0x80000 ||| 0x403)
  let mem := mem.write64 0x33288 (0x81000 ||| 0x403 ||| gcsMmuAssured2)
  mem.write64 0x33290 (0x82000 ||| 0x403)

def gcsGuestCode (w0 w1 : UInt32) : Memory :=
  (gcsGuestTables.write32 0x400000 w0).write32 0x400004 w1

abbrev gcsGuestState (mem : Memory) (el : ExceptionLevel) (gcs : GcsRegs)
    (x0 x1 x2 x30 : UInt64 := 0) (vtcr : UInt64 := 0) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem,
                 regs := (((RegFile.zero.set (x 0) x0).set (x 1) x1).set (x 2) x2).set (x 30) x30 }
        sys := { currentEl := el
                 pstate := { el := el, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 1, ttbr0El1 := 0x1000
                 scrEl3 := scrGcsenBit ||| scrHxenBit ||| scrTcr2enBit
                 hcrEl2 := 1, hcrxEl2 := hcrxGcsenBit ||| hcrxTcr2enBit
                 fgt2 := { gcs := gcs,
                           s1pie := { tcr2El1 := tcr2PnchBit } } } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcr, inGuest := true }
    vgic := {}
    vtimer := {} }

abbrev gcsGuestStep (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

theorem gcs_stage2_pushm_popm_translation_tlb :
    let mem := gcsGuestCode (encode (gcsMmuInstr (.pushm (x 0))))
      (encode (gcsMmuInstr (.popm (x 2))))
    let v0 := gcsGuestState mem .el1 (gcsMmuCfgOn 0x10040) 0xDEAD0000 0 0x99
    let v1 := gcsGuestStep v0
    let v2 := gcsGuestStep v1
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.sys.fgt2.gcs.gcsprEl1 = 0x10038 ∧
    v1.host.cpu.mem.read64 0x80038 = 0xDEAD0000 ∧
    v1.vstlb.entries.length = 1 ∧
    v1.el2.inGuest = true ∧
    v2.host.cpu.pc = 0x400008 ∧
    v2.host.sys.fgt2.gcs.gcsprEl1 = 0x10040 ∧
    v2.host.cpu.getReg (x 2) = 0xDEAD0000 ∧
    v2.vstlb.entries.length = 1 ∧
    v2.el2.inGuest = true ∧
    v2.el2.esrEl2 = 0 := by
  native_decide

theorem gcs_stage2_permission_fault_to_el2 :
    -- Make stage-2 IPA 0x50000 read-only (S2AP bits [7:6] = 0b10 in this model)
    -- so GCSPUSHM's GCS write faults in stage 2.
    let mem := (gcsGuestCode (encode (gcsMmuInstr (.pushm (x 0)))) 0)
    let mem := mem.write64 0x33280 (0x80000 ||| 0x483)
    let v0 := gcsGuestState mem .el1 (gcsMmuCfgOn 0x10040) 0xDEAD
    let v1 := gcsGuestStep v0
    v1.host.sys.currentEl = .el2 ∧
    v1.host.cpu.pc = 0x800400 ∧
    v1.el2.inGuest = false ∧
    v1.el2.elrEl2 = 0x400000 ∧
    v1.el2.farEl2 = 0x10038 ∧
    v1.el2.esrEl2 = (0x9000004F : UInt32) ∧
    v1.host.cpu.mem.read64 0x80038 = 0 ∧
    v1.host.sys.fgt2.gcs.gcsprEl1 = 0x10040 := by
  native_decide

theorem gcs_stage2_stage1_permission_fault_stays_el1 :
    -- Guest VA 0x12000 lacks the model GCS permission bit; the stage-1
    -- permission fault is taken to EL1, not EL2.
    let mem := gcsGuestCode (encode (gcsMmuInstr (.pushm (x 0)))) 0
    let v0 := gcsGuestState mem .el1 (gcsMmuCfgOn 0x12040) 0xDEAD
    let v1 := gcsGuestStep v0
    v1.host.sys.currentEl = .el1 ∧
    v1.host.cpu.pc = 0x500200 ∧
    v1.host.sys.farEl1 = 0x12038 ∧
    v1.host.sys.elrEl1 = 0x400000 ∧
    v1.host.sys.esrEl1 = (0x9000004F : UInt32) ∧
    v1.el2.inGuest = true ∧
    v1.host.sys.fgt2.gcs.gcsprEl1 = 0x12040 := by
  native_decide

theorem gcs_stage2_vtcr_gcsh_assuredonly :
    -- With VTCR_EL2.AssuredOnly=1 and GCSH=1, privileged GCS access to IPA
    -- 0x51000 succeeds because its stage-2 leaf has AssuredOnly (bit [58])
    -- and the stage-1 leaf has the modeled assured marker (bit [52]).
    let cfg := gcsMmuCfgOn 0x11040
    let mem := gcsGuestCode (encode (gcsMmuInstr (.pushm (x 0)))) 0
    let vtcrOk := vtcrEl2AssuredOnlyBit ||| vtcrEl2GcshBit
    let vOk0 := gcsGuestState mem .el1 cfg 0xAAAA 0 0 0 vtcrOk
    let vOk := gcsGuestStep vOk0
    -- Without GCSH, the same assured stage-2 page also succeeds.
    let vNoGcsh0 := gcsGuestState mem .el1 cfg 0xAAAA 0 0 0 vtcrEl2AssuredOnlyBit
    let vNoGcsh := gcsGuestStep vNoGcsh0
    -- GCSH=1 with a stage-2 leaf lacking AssuredOnly faults to EL2.
    let memNoAssured := mem.write64 0x33288 (0x81000 ||| 0x403)
    let vFault0 := gcsGuestState memNoAssured .el1 cfg 0xAAAA 0 0 0
      (vtcrEl2AssuredOnlyBit ||| vtcrEl2GcshBit)
    let vFault := gcsGuestStep vFault0
    -- Clearing the modeled stage-1 assured marker makes the AssuredOnly
    -- stage-2 leaf architecturally reject the access.
    let memNoS1 := (gcsGuestCode (encode (gcsMmuInstr (.pushm (x 0)))) 0)
    let memNoS1 := memNoS1.write64 0x34088 (0x51000 ||| 0x403 ||| gcsMmuBit)
    let vNoS10 := gcsGuestState memNoS1 .el1 cfg 0xAAAA 0 0 0
      (vtcrEl2AssuredOnlyBit ||| vtcrEl2GcshBit)
    let vNoS1 := gcsGuestStep vNoS10
    -- Disabling TCR2_EL1.PnCH makes descriptor bit[52] the Contiguous bit,
    -- not the Protected bit, so the stage-1 assured marker is absent.
    let vPnchBase := gcsGuestState mem .el1 cfg 0xAAAA 0 0 0 vtcrOk
    let vPnchOff0 := { vPnchBase with host := { vPnchBase.host with
      sys := { vPnchBase.host.sys with
        fgt2 := { vPnchBase.host.sys.fgt2 with
          s1pie := { vPnchBase.host.sys.fgt2.s1pie with tcr2El1 := 0 } } } } }
    let vPnchOff := gcsGuestStep vPnchOff0
    -- At EL0 privilege is EL0, so GCSH does not require AssuredOnly; but a
    -- stage-2 AssuredOnly leaf still requires the stage-1 assured marker.
    let cfg0 : GcsRegs :=
      { gcscrEl1 := gcscrPcrselBit,
        gcscre0El1 := gcscrPcrselBit ||| gcscre0NtrBit ||| gcscrPushmenBit,
        gcsprEl0 := 0x11040 }
    let memEl0 := mem.write64 0x33288 (0x81000 ||| 0x403)
    let vEl00 := gcsGuestState memEl0 .el0 cfg0 0xAAAA 0 0 0 vtcrEl2GcshBit
    let vEl0 := gcsGuestStep vEl00
    vOk.host.sys.currentEl = .el1 ∧
    vOk.host.cpu.pc = 0x400004 ∧
    vOk.host.sys.fgt2.gcs.gcsprEl1 = 0x11038 ∧
    vOk.host.cpu.mem.read64 0x81038 = 0xAAAA ∧
    vOk.el2.inGuest = true ∧
    vNoGcsh.host.cpu.pc = 0x400004 ∧
    vNoGcsh.host.sys.fgt2.gcs.gcsprEl1 = 0x11038 ∧
    vNoGcsh.host.cpu.mem.read64 0x81038 = 0xAAAA ∧
    vFault.host.sys.currentEl = .el2 ∧
    vFault.host.cpu.pc = 0x800400 ∧
    vFault.el2.inGuest = false ∧
    vFault.el2.elrEl2 = 0x400000 ∧
    vFault.el2.farEl2 = 0x11038 ∧
    vFault.el2.esrEl2 = (0x9000004F : UInt32) ∧
    vNoS1.host.sys.currentEl = .el2 ∧
    vNoS1.el2.esrEl2 = (0x9000004F : UInt32) ∧
    vPnchOff.host.sys.currentEl = .el2 ∧
    vPnchOff.host.cpu.pc = 0x800400 ∧
    vPnchOff.el2.inGuest = false ∧
    vPnchOff.el2.esrEl2 = (0x9000004F : UInt32) ∧
    vEl0.host.sys.currentEl = .el0 ∧
    vEl0.host.cpu.pc = 0x400004 ∧
    vEl0.host.cpu.mem.read64 0x81038 = 0xAAAA ∧
    vEl0.el2.inGuest = true := by
  native_decide

theorem gcs_stage2_implicit_bl_ret :
    let mem := gcsGuestCode (encode (.bl 4)) 0
    let v0 := gcsGuestState mem .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrRvchkenBit, gcsprEl1 := 0x10040 }
    let v1 := gcsGuestStep v0
    -- RET reads the guest stack through stage-1+stage-2 and branches to the
    -- recorded target; an unmapped stage-2 target faults to EL2.
    let memRet := (gcsGuestCode (encode (.ret (x 30))) 0).write64 0x80040 0x400100
    let mRet0 := gcsGuestState memRet .el1
      { gcscrEl1 := gcscrPcrselBit ||| gcscrRvchkenBit, gcsprEl1 := 0x10040 }
      0 0 0 0x400100
    let mRet := gcsGuestStep mRet0
    -- Remove the stage-2 mapping for IPA 0x50000 to force a stage-2 fault.
    let memFault := (gcsGuestCode (encode (.bl 4)) 0)
    let memFault := memFault.write64 0x33280 0
    let mFault0 := gcsGuestState memFault .el1
      { gcscrEl1 := gcscrPcrselBit, gcsprEl1 := 0x10040 }
    let mFault := gcsGuestStep mFault0
    v1.host.cpu.pc = 0x400010 ∧
    v1.host.cpu.getReg (x 30) = 0x400004 ∧
    v1.host.sys.fgt2.gcs.gcsprEl1 = 0x10038 ∧
    v1.host.cpu.mem.read64 0x80038 = 0x400004 ∧
    v1.vstlb.entries.length = 1 ∧
    v1.el2.inGuest = true ∧
    mRet.host.cpu.pc = 0x400100 ∧
    mRet.host.sys.fgt2.gcs.gcsprEl1 = 0x10048 ∧
    mRet.el2.inGuest = true ∧
    mFault.host.sys.currentEl = .el2 ∧
    mFault.host.cpu.pc = 0x800400 ∧
    mFault.el2.inGuest = false ∧
    mFault.el2.elrEl2 = 0x400000 ∧
    mFault.el2.farEl2 = 0x10038 ∧
    mFault.el2.esrEl2 = (0x90000044 : UInt32) ∧
    mFault.host.sys.fgt2.gcs.gcsprEl1 = 0x10040 ∧
    mFault.host.cpu.getReg (x 30) = 0 := by
  native_decide

theorem s1_perm_config_pnch_routing :
    let el1On : MachineState :=
      { sys := { currentEl := .el1,
                 scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit,
                 fgt2 := { s1pie := { tcr2El1 := tcr2PnchBit } } } }
    let el2On : MachineState :=
      { sys := { currentEl := .el2, scrEl3 := scrTcr2enBit,
                 fgt2 := { s1pie := { tcr2El2 := tcr2PnchBit } } } }
    let el3On : MachineState :=
      { sys := { currentEl := .el3, tcrEl3 := tcr3PnchBit } }
    let el1D128 : MachineState :=
      { sys := { currentEl := .el1,
                 scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit,
                 fgt2 := { s1pie :=
                   { tcr2El1 := tcr2D128Bit ||| tcr2PnchBit } } } }
    let mem := Memory.zero.write64 0x1000 0x2003
    let mem := mem.write64 0x2000 0x3003
    let mem := mem.write64 0x3000 0x34003
    let mem := mem.write64 0x34080
      ((0x80000 : UInt64) ||| (0x403 : UInt64) ||| ((1 : UInt64) <<< 52))
    let cfgOn : S1PermConfig := { pnch := true }
    let cfgOff : S1PermConfig := {}
    let attrsOf : TranslationResult → UInt64
      | .ok _ a => a
      | .fault _ => 0
    (s1PermConfig el1On).pnch = true ∧
    (s1PermConfig el2On).pnch = true ∧
    (s1PermConfig el3On).pnch = true ∧
    (s1PermConfig el1D128).pnch = false ∧
    ((attrsOf (translateAccessWithConfig .g4k 0x1000 mem 0x10000
      .read .kernel false false false cfgOn) &&& stage1AssuredBit) != 0) ∧
    ((attrsOf (translateAccessWithConfig .g4k 0x1000 mem 0x10000
      .read .kernel false false false cfgOff) &&& stage1AssuredBit) == 0) := by
  native_decide
