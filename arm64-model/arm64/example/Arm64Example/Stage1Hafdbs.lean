-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Stage-1 hardware Access Flag and dirty-state updates for 64-bit and
    VMSAv9-128 translation regimes: TCR_EL1/EL2/EL3 HA/HD, TCR2 HAFT,
    leaf/table AF writes, direct-mode DBM/HD AP[2] clearing, S1PIE/D128
    nDirty clearing and dirty Permission faults, MMU load/store descriptor
    writeback, TLB bypass while updates are active, and guest stage-1 walk
    integration. -/

def s1HwTables (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x11003
  let mem := mem.write64 0x11000 0x12003
  let mem := mem.write64 0x12000 0x13003
  mem.write64 0x13008 leaf

def s1HwPa? (r : TranslationResult) : Option UInt64 :=
  match r with
  | .ok pa _ => some pa
  | .fault _ => none

def s1HwDesc (mem : Memory) (addr lo hi : UInt64) : Memory :=
  (mem.write64 addr lo).write64 (addr + 8) hi

/-- D128 stage-1 4 KiB tree mapping VA 0x1000 -> PA 0x8000. -/
def s1HwD128Trees (leafLo leafHi : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := s1HwDesc mem 0x10000 0x11001 0
  let mem := s1HwDesc mem 0x11000 0x12001 0
  let mem := s1HwDesc mem 0x12000 0x13001 0
  let mem := s1HwDesc mem 0x13000 0x14001 0
  s1HwDesc mem 0x14010 leafLo leafHi

def s1HwD128Walk : D128WalkConfig :=
  { startLevel := -1, disch := false, iaBits := 48, paBits := 48 }

def s1HwPieCfg : S1PermConfig := { pir := 0xC, pire0 := 0xC }

theorem stage1_hafdbs_constants :
    tcrHaBit = (1 : UInt64) <<< 39 ∧
    tcrHdBit = (1 : UInt64) <<< 40 ∧
    tcrSingleRangeHaBit = (1 : UInt64) <<< 21 ∧
    tcrSingleRangeHdBit = (1 : UInt64) <<< 22 ∧
    tcrEl3HaftBit = (1 : UInt64) <<< 42 ∧
    tcr2HaftBit = (1 : UInt64) <<< 11 ∧
    stage1DirtyStateBit = 0x80 ∧
    tcr2WritableMask = 0xC82E ∧
    tcrHaBit = 0x8000000000 ∧
    tcrHdBit = 0x10000000000 ∧
    tcr2HaftBit = 0x800 := by
  decide +kernel

theorem stage1_hafdbs_af_update :
    let t0 := s1HwTables 0x8003
    let rNo := translateAccessWithConfigHwUpdate .g4k 0x1000 t0 0x1000
      .read .kernel false false false {} false false false
    let rHa := translateAccessWithConfigHwUpdate .g4k 0x1000 t0 0x1000
      .read .kernel false false false {} true false false
    let rHaft := translateAccessWithConfigHwUpdate .g4k 0x1000 t0 0x1000
      .read .kernel false false false {} true false true
    rNo.1 = .fault .accessFlag ∧
    rNo.2.read64 0x13008 = 0x8003 ∧
    s1HwPa? rHa.1 = some 0x8000 ∧
    rHa.2.read64 0x13008 = 0x8403 ∧
    rHa.2.read64 0x1000 = 0x11003 ∧
    rHa.2.read64 0x11000 = 0x12003 ∧
    rHa.2.read64 0x12000 = 0x13003 ∧
    s1HwPa? rHaft.1 = some 0x8000 ∧
    rHaft.2.read64 0x13008 = 0x8403 ∧
    rHaft.2.read64 0x1000 = 0x11403 ∧
    rHaft.2.read64 0x11000 = 0x12403 ∧
    rHaft.2.read64 0x12000 = 0x13403 := by
  native_decide

theorem stage1_hafdbs_direct_dirty :
    let dbm : UInt64 := (1 : UInt64) <<< 51
    let tRO := s1HwTables 0x8483
    let tDbm := s1HwTables (0x8483 ||| dbm)
    let rNoDbm := translateAccessWithConfigHwUpdate .g4k 0x1000 tRO 0x1000
      .write .kernel false false false {} true true false
    let rHdNoHa := translateAccessWithConfigHwUpdate .g4k 0x1000 tDbm 0x1000
      .write .kernel false false false {} false true false
    let rRead := translateAccessWithConfigHwUpdate .g4k 0x1000 tDbm 0x1000
      .read .kernel false false false {} true true false
    let rWrite := translateAccessWithConfigHwUpdate .g4k 0x1000 tDbm 0x1000
      .write .kernel false false false {} true true false
    rNoDbm.1 = .fault .permission ∧
    rNoDbm.2.read64 0x13008 = 0x8483 ∧
    rHdNoHa.1 = .fault .permission ∧
    rHdNoHa.2.read64 0x13008 = (0x8483 ||| dbm) ∧
    s1HwPa? rRead.1 = some 0x8000 ∧
    rRead.2.read64 0x13008 = (0x8483 ||| dbm) ∧
    s1HwPa? rWrite.1 = some 0x8000 ∧
    rWrite.2.read64 0x13008 = (0x8403 ||| dbm) := by
  native_decide

theorem stage1_hafdbs_s1pie_dirty :
    let cfg : S1PermConfig := { pie := true, pir := 0xC, pire0 := 0xC }
    let tClean := s1HwTables 0x8483
    let tDirty := s1HwTables 0x8403
    let rReadClean := translateAccessWithConfigHwUpdate .g4k 0x1000 tClean
      0x1000 .read .kernel false false false cfg true false false
    let rWriteHd := translateAccessWithConfigHwUpdate .g4k 0x1000 tClean
      0x1000 .write .kernel false false false cfg true true false
    let rWriteNoHd := translateAccessWithConfigHwUpdate .g4k 0x1000 tClean
      0x1000 .write .kernel false false false cfg true false false
    let rWriteDirty := translateAccessWithConfigHwUpdate .g4k 0x1000 tDirty
      0x1000 .write .kernel false false false cfg true false false
    s1HwPa? rReadClean.1 = some 0x8000 ∧
    rReadClean.2.read64 0x13008 = 0x8483 ∧
    s1HwPa? rWriteHd.1 = some 0x8000 ∧
    rWriteHd.2.read64 0x13008 = 0x8403 ∧
    rWriteNoHd.1 = .fault .permission ∧
    rWriteNoHd.2.read64 0x13008 = 0x8483 ∧
    s1HwPa? rWriteDirty.1 = some 0x8000 ∧
    rWriteDirty.2.read64 0x13008 = 0x8403 := by
  native_decide

theorem stage1_hafdbs_d128_af_update :
    let t0 := s1HwD128Trees 0x8001 0
    let rNo := translateAccessD128WithHwUpdate .g4k 0x10000 t0 0x1000
      .read .kernel false false false s1HwPieCfg s1HwD128Walk false false false
    let rHa := translateAccessD128WithHwUpdate .g4k 0x10000 t0 0x1000
      .read .kernel false false false s1HwPieCfg s1HwD128Walk true false false
    let rHaft := translateAccessD128WithHwUpdate .g4k 0x10000 t0 0x1000
      .read .kernel false false false s1HwPieCfg s1HwD128Walk true false true
    rNo.1 = .fault (.accessFlagAt 3) ∧
    rNo.2.read64 0x14010 = 0x8001 ∧
    s1HwPa? rHa.1 = some 0x8000 ∧
    rHa.2.read64 0x14010 = 0x8401 ∧
    rHa.2.read64 0x14018 = 0 ∧
    rHa.2.read64 0x10000 = 0x11001 ∧
    rHa.2.read64 0x11000 = 0x12001 ∧
    rHa.2.read64 0x12000 = 0x13001 ∧
    rHa.2.read64 0x13000 = 0x14001 ∧
    s1HwPa? rHaft.1 = some 0x8000 ∧
    rHaft.2.read64 0x14010 = 0x8401 ∧
    rHaft.2.read64 0x10000 = 0x11401 ∧
    rHaft.2.read64 0x11000 = 0x12401 ∧
    rHaft.2.read64 0x12000 = 0x13401 ∧
    rHaft.2.read64 0x13000 = 0x14401 := by
  native_decide

theorem stage1_hafdbs_d128_dirty :
    let tClean := s1HwD128Trees 0x8481 0
    let tDirty := s1HwD128Trees 0x8401 0
    let rRead := translateAccessD128WithHwUpdate .g4k 0x10000 tClean 0x1000
      .read .kernel false false false s1HwPieCfg s1HwD128Walk true false false
    let rWriteHd := translateAccessD128WithHwUpdate .g4k 0x10000 tClean 0x1000
      .write .kernel false false false s1HwPieCfg s1HwD128Walk true true false
    let rWriteNoHd := translateAccessD128WithHwUpdate .g4k 0x10000 tClean 0x1000
      .write .kernel false false false s1HwPieCfg s1HwD128Walk true false false
    let rWriteDirty := translateAccessD128WithHwUpdate .g4k 0x10000 tDirty 0x1000
      .write .kernel false false false s1HwPieCfg s1HwD128Walk true false false
    s1HwPa? rRead.1 = some 0x8000 ∧
    rRead.2.read64 0x14010 = 0x8481 ∧
    s1HwPa? rWriteHd.1 = some 0x8000 ∧
    rWriteHd.2.read64 0x14010 = 0x8401 ∧
    rWriteNoHd.1 = .fault (.permissionAt 3) ∧
    rWriteNoHd.2.read64 0x14010 = 0x8481 ∧
    s1HwPa? rWriteDirty.1 = some 0x8000 ∧
    rWriteDirty.2.read64 0x14010 = 0x8401 := by
  native_decide

def s1HwState (mem : Memory) (tcrEl1 : UInt64) (tcr2El1 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := 0x400000, mem := mem }
    sys := { currentEl := .el1
             pstate := { el := .el1, spSel := true, i := true }
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000
             tcrEl1 := tcrEl1
             scrEl3 := scrTcr2enBit ||| scrHxenBit
             hcrxEl2 := hcrxTcr2enBit
             fgt2 := { s1pie := { tcr2El1 := tcr2El1 } } } }

theorem stage1_hafdbs_mmu_load_store_writeback :
    let dbm : UInt64 := (1 : UInt64) <<< 51
    let memAF0 := (s1HwTables 0x8003).write64 0x8000 0xCAFEBABE12345678
    let mLoad0 := s1HwState memAF0 tcrHaBit
    let rLoad := mmuLoad64Cached mLoad0 0x1000
    let loadOk : Bool :=
      match rLoad with
      | .ok v m1 =>
          v == 0xCAFEBABE12345678 &&
            m1.cpu.mem.read64 0x13008 == 0x8403 &&
            m1.tlb.entries.length == 1
      | _ => false
    let memDbm := (s1HwTables (0x8483 ||| dbm)).write64 0x8000 0
    let mStore0 := s1HwState memDbm (tcrHaBit ||| tcrHdBit)
    let rStore := mmuStore64Cached mStore0 0x1000 0x1122334455667788
    let storeOk : Bool :=
      match rStore with
      | .ok _ m1 =>
          m1.cpu.mem.read64 0x8000 == 0x1122334455667788 &&
            m1.cpu.mem.read64 0x13008 == (0x8403 ||| dbm)
      | _ => false
    loadOk && storeOk := by
  native_decide

theorem stage1_hafdbs_tcr2_haft_wiring :
    let mem := (s1HwTables 0x8003).write64 0x8000 0x55
    let m0 := s1HwState mem tcrHaBit tcr2HaftBit
    let w := writeSysReg m0 .tcr2El1 0xFFFFFFFFFFFFFFFF
    let (tr, mem') := translateStage1ForUpdate m0 0x1000 .read .kernel
    readSysReg w .tcr2El1 = 0xC82E ∧
    s1HwPa? tr = some 0x8000 ∧
    mem'.read64 0x13008 = 0x8403 ∧
    mem'.read64 0x1000 = 0x11403 ∧
    mem'.read64 0x11000 = 0x12403 ∧
    mem'.read64 0x12000 = 0x13403 := by
  native_decide

theorem stage1_hafdbs_d128_system_writeback :
    let mem := s1HwD128Trees 0x8481 0
    let m0 : MachineState :=
      { cpu := { pc := 0x400000, mem := mem }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x10000
                 tcrEl1 := 0x50010 ||| tcrHaBit ||| tcrHdBit
                 scrEl3 := scrTcr2enBit ||| scrHxenBit ||| scrPienBit
                 hcrxEl2 := hcrxTcr2enBit
                 fgt2 := { s1pie :=
                   { tcr2El1 := tcr2D128Bit, pirEl1 := 0xC, pire0El1 := 0xC } } } }
    let (tr, mem') := translateStage1ForUpdate m0 0x1000 .write .kernel
    s1HwPa? tr = some 0x8000 ∧
    mem'.read64 0x14010 = 0x8401 ∧
    mem'.read64 0x14018 = 0 := by
  native_decide

def s1HwGuestVirt : VirtMachineState :=
  let mem := Memory.zero.write64 0x1000 0x11003
  let mem := mem.write64 0x11000 0x12003
  let mem := mem.write64 0x12010 0x13003
  let mem := mem.write64 0x13000 0x600003
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32018 0x33003
  let mem := mem.write64 0x33000 0x900403
  let mem := mem.write32 0x900000 (encode (.movz (x 1) 0x2468 0))
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 1, ttbr0El1 := 0x1000, tcrEl1 := tcrHaBit } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := 0, inGuest := true }
    vgic := {}
    vtimer := {}
    guestFetchTranslate := true }

theorem stage1_hafdbs_guest_fetch_and_data_translation :
    let v0 := s1HwGuestVirt
    let v1 :=
      match vstep v0 with
      | .running v => v
      | _ => {}
    let dataOk : Bool :=
      match v0.guestTranslatePriv 0x400000 .read .kernel with
      | .ok pa vD =>
          pa == 0x900000 &&
            vD.host.cpu.mem.read64 0x13000 == 0x600403
      | _ => false
    v1.host.sys.currentEl = .el1 ∧
    v1.el2.inGuest = true ∧
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.cpu.getReg (x 1) = 0x2468 ∧
    v1.host.cpu.fetchedInstr = none ∧
    v1.host.cpu.mem.read64 0x13000 = 0x600403 ∧
    dataOk = true := by
  native_decide
