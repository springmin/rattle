-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Stage-2 hardware Access Flag and dirty-state updates:
    VTCR_EL2.HA/HD/HAFT (FEAT_HAF, FEAT_HAFDBS, FEAT_HAFT), descriptor AF
    writes on leaf and table descriptors, DBM dirty transitions in direct mode,
    S2PIE dirty-bit updates and dirty permission faults, guest stage-2 walks
    preserving updated descriptor memory, and TLB bypass while updates are
    enabled. -/

def stage2HwTables (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  mem.write64 0x33028 leaf

def stage2HwPa? (r : TranslationResult) : Option UInt64 :=
  match r with
  | .ok pa _ => some pa
  | .fault _ => none

theorem stage2_hafdbs_constants :
    vtcrEl2HaBit = (1 : UInt64) <<< 21 ∧
    vtcrEl2HdBit = (1 : UInt64) <<< 22 ∧
    vtcrEl2HaftBit = (1 : UInt64) <<< 44 ∧
    vtcrEl2HaBit = 0x200000 ∧
    vtcrEl2HdBit = 0x400000 ∧
    vtcrEl2HaftBit = 0x100000000000 := by
  decide +kernel

theorem stage2_hafdbs_af_update :
    let t0 := stage2HwTables 0x9003
    let rNoHa := translateStage2AccessWithHwUpdate .g4k 0x30000 t0 0
      0x5000 .read .kernel {}
    let rHa := translateStage2AccessWithHwUpdate .g4k 0x30000 t0 vtcrEl2HaBit
      0x5000 .read .kernel {}
    let rHaft := translateStage2AccessWithHwUpdate .g4k 0x30000 t0
      (vtcrEl2HaBit ||| vtcrEl2HaftBit) 0x5000 .read .kernel {}
    rNoHa.1 = .fault .accessFlag ∧
    stage2HwPa? rNoHa.1 = none ∧
    rNoHa.2.read64 0x33028 = 0x9003 ∧
    rNoHa.2.read64 0x30000 = 0x31003 ∧
    stage2HwPa? rHa.1 = some 0x9000 ∧
    rHa.2.read64 0x33028 = 0x9403 ∧
    rHa.2.read64 0x30000 = 0x31003 ∧
    rHa.2.read64 0x31000 = 0x32003 ∧
    rHa.2.read64 0x32000 = 0x33003 ∧
    stage2HwPa? rHaft.1 = some 0x9000 ∧
    rHaft.2.read64 0x33028 = 0x9403 ∧
    rHaft.2.read64 0x30000 = 0x31403 ∧
    rHaft.2.read64 0x31000 = 0x32403 ∧
    rHaft.2.read64 0x32000 = 0x33403 := by
  native_decide

theorem stage2_hafdbs_dirty_direct :
    let dbm : UInt64 := (1 : UInt64) <<< 51
    let vtcrHaHd := vtcrEl2HaBit ||| vtcrEl2HdBit
    let tRO := stage2HwTables 0x9483
    let tDbm := stage2HwTables (0x9483 ||| dbm)
    let rNoDbm := translateStage2AccessWithHwUpdate .g4k 0x30000 tRO vtcrHaHd
      0x5000 .write .kernel {}
    let rHdNoHa := translateStage2AccessWithHwUpdate .g4k 0x30000 tDbm
      vtcrEl2HdBit 0x5000 .write .kernel {}
    let rRead := translateStage2AccessWithHwUpdate .g4k 0x30000 tDbm vtcrHaHd
      0x5000 .read .kernel {}
    let rWrite := translateStage2AccessWithHwUpdate .g4k 0x30000 tDbm vtcrHaHd
      0x5000 .write .kernel {}
    rNoDbm.1 = .fault .permission ∧
    rNoDbm.2.read64 0x33028 = 0x9483 ∧
    rHdNoHa.1 = .fault .permission ∧
    rHdNoHa.2.read64 0x33028 = (0x9483 ||| dbm) ∧
    stage2HwPa? rRead.1 = some 0x9000 ∧
    rRead.2.read64 0x33028 = (0x9483 ||| dbm) ∧
    stage2HwPa? rWrite.1 = some 0x9000 ∧
    rWrite.2.read64 0x33028 = (0x9403 ||| dbm) := by
  native_decide

theorem stage2_hafdbs_dirty_s2pie :
    let vtcrHd := vtcrEl2S2pieBit ||| vtcrEl2HaBit ||| vtcrEl2HdBit
    let vtcrNoHd := vtcrEl2S2pieBit ||| vtcrEl2HaBit
    let cfgHd := S2PermConfig.make true vtcrHd 0xC 0
    let cfgNoHd := S2PermConfig.make true vtcrNoHd 0xC 0
    let tClean := stage2HwTables 0x9403
    let tDirty := stage2HwTables 0x9483
    let rReadHd := translateStage2AccessWithHwUpdate .g4k 0x30000 tClean vtcrHd
      0x5000 .read .kernel cfgHd
    let rWriteHd := translateStage2AccessWithHwUpdate .g4k 0x30000 tClean vtcrHd
      0x5000 .write .kernel cfgHd
    let rWriteNoHd := translateStage2AccessWithHwUpdate .g4k 0x30000 tClean
      vtcrNoHd 0x5000 .write .kernel cfgNoHd
    let rWriteDirtyNoHd := translateStage2AccessWithHwUpdate .g4k 0x30000 tDirty
      vtcrNoHd 0x5000 .write .kernel cfgNoHd
    stage2HwPa? rReadHd.1 = some 0x9000 ∧
    rReadHd.2.read64 0x33028 = 0x9403 ∧
    stage2HwPa? rWriteHd.1 = some 0x9000 ∧
    rWriteHd.2.read64 0x33028 = 0x9483 ∧
    rWriteNoHd.1 = .fault .permission ∧
    rWriteNoHd.2.read64 0x33028 = 0x9403 ∧
    stage2HwPa? rWriteDirtyNoHd.1 = some 0x9000 ∧
    rWriteDirtyNoHd.2.read64 0x33028 = 0x9483 := by
  native_decide

def stage2HwGuestMem (leaf : UInt64) : Memory :=
  let mem := stage2HwTables leaf
  let mem := mem.write64 0x9000 0xCAFEBABE12345678
  mem.write32 0x400000 (encode (.str64 (x 2) (x 1) 0))

def stage2HwGuest (leaf vtcr : UInt64) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
                 mem := stage2HwGuestMem leaf,
                 regs := (RegFile.zero.set (x 1) 0x5000).set
                   (x 2) 0x1122334455667788 }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcr, inGuest := true }
    vgic := {}
    vtimer := {} }

theorem stage2_hafdbs_guest_str_updates_descriptors :
    let dbm : UInt64 := (1 : UInt64) <<< 51
    let v0 := stage2HwGuest (0x9083 ||| dbm)
      (vtcrEl2HaBit ||| vtcrEl2HdBit ||| vtcrEl2HaftBit)
    let v1 :=
      match vstep v0 with
      | .running v => v
      | _ => {}
    v1.host.sys.currentEl = .el1 ∧
    v1.el2.inGuest = true ∧
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.cpu.mem.read64 0x9000 = 0x1122334455667788 ∧
    v1.host.cpu.mem.read64 0x33028 = (0x9403 ||| dbm) ∧
    v1.host.cpu.mem.read64 0x30000 = 0x31403 ∧
    v1.host.cpu.mem.read64 0x31000 = 0x32403 ∧
    v1.host.cpu.mem.read64 0x32000 = 0x33403 ∧
    v1.vstlb.entries.length = 1 := by
  native_decide

theorem stage2_hafdbs_guest_tlb_and_permission_fault :
    let dbm : UInt64 := (1 : UInt64) <<< 51
    let v0 := stage2HwGuest (0x9483 ||| dbm)
      (vtcrEl2HaBit ||| vtcrEl2HdBit)
    let rRead := v0.guestTranslatePriv 0x5000 .read .kernel
    let okRead : Bool :=
      match rRead with
      | .ok pa v1 =>
          pa == 0x9000 && v1.vstlb.entries.length == 1 &&
            v1.host.cpu.mem.read64 0x33028 == (0x9483 ||| dbm)
      | _ => false
    let wrote : Bool :=
      match rRead with
      | .ok _ v1 =>
          match v1.guestTranslatePriv 0x5000 .write .kernel with
          | .ok pa v2 =>
              pa == 0x9000 && v2.vstlb.entries.length == 1 &&
                v2.host.cpu.mem.read64 0x33028 == (0x9403 ||| dbm)
          | _ => false
      | _ => false
    let vRO := stage2HwGuest 0x9483 (vtcrEl2HaBit ||| vtcrEl2HdBit)
    let faulted : Bool :=
      match vRO.guestTranslatePriv 0x5000 .write .kernel with
      | .fault2 vF f =>
          f == .permission && !vF.el2.inGuest &&
            vF.el2.farEl2 == 0x5000 &&
            vF.el2.esrEl2 == (0x9000000F : UInt32) &&
            vF.host.cpu.mem.read64 0x33028 == 0x9483
      | _ => false
    okRead && wrote && faulted := by
  native_decide
