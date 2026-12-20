-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- Basic GICv3 LPI configuration/pending table model test fixture. -/
def lpiFixture : GicState :=
  (({} : GicState).setLpiConfig 8192 true 0x80)
    |>.setLpiConfig 8193 true 0x40
    |>.raiseLpi 8192
    |>.raiseLpi 8193

def lpiAfterAck : GicState :=
  (lpiFixture.acknowledgeLpi 8193).2

theorem lpi_priority_ack_eoi :
    lpiFixture.pendingLpi? = some 8193 ∧
    lpiAfterAck.pendingLpi? = some 8192 ∧
    (lpiAfterAck.lpiEntry? 8193).map (fun e => e.active) = some true ∧
    (lpiAfterAck.eoiLpi 8193).pendingLpi? = some 8192 ∧
    ((lpiAfterAck.eoiLpi 8193).lpiEntry? 8193).map (fun e => e.active) = some false := by
  native_decide

def lpiItsFixture : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := g.mapIts 0x1234 5 8192
  let g := g.setItsEnabled true
  g

def lpiItsDoorbell := lpiItsFixture.itsDoorbell 0x1234 5
def lpiItsMiss := lpiItsDoorbell.itsDoorbell 0x1234 6

theorem its_map_doorbell_and_miss :
    lpiItsDoorbell.pendingLpi? = some 8192 ∧
    lpiItsMiss.pendingLpi? = some 8192 ∧
    (lpiItsMiss.lpiEntry? 8192).map (fun e => e.pending) = some true := by
  native_decide

def itsRegsFixture : GicState :=
  ({} : GicState).gicrWrite 0x70 0x12340000
    |>.gicrWrite 0x78 0x56780000
    |>.itsWrite 0x80 0x20000000
    |>.itsWrite 0x88 0x40
    |>.itsWrite 0x90 0x10
    |>.itsWrite 0x0 1

theorem gicr_lpi_tables_and_its_registers :
    itsRegsFixture.gicrRead 0x70 = 0x12340000 ∧
    itsRegsFixture.gicrRead 0x78 = 0x56780000 ∧
    itsRegsFixture.itsRead 0x0 = 1 ∧
    itsRegsFixture.itsRead 0x80 = 0x20000000 ∧
    itsRegsFixture.itsRead 0x88 = 0x40 ∧
    itsRegsFixture.itsRead 0x90 = 0x10 ∧
    itsRegsFixture.itsEnabled = true := by
  native_decide

def itsQueueFixture : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := g.setLpiConfig 8193 true 0x80
  let g := g.setItsEnabled true
  let g := g.itsSubmit (.mapd 0x1234)
  let g := g.itsSubmit (.mapti 0x1234 5 8192)
  g.itsDoorbell 0x1234 5

def itsQueueAfterMovi := itsQueueFixture.itsSubmit (.movi 0x1234 5 8193)
def itsQueueAfterClear := itsQueueAfterMovi.itsSubmit (.clearLpiAt 0x1234 5)
def itsQueueAfterDiscard := itsQueueAfterClear.itsSubmit (.discard 0x1234 5)

theorem its_command_queue_movi_clear_discard :
    itsQueueFixture.pendingLpi? = some 8192 ∧
    itsQueueAfterMovi.pendingLpi? = some 8192 ∧
    (itsQueueAfterMovi.itsMapping? 0x1234 5).map (fun m => m.icid) = some 8193 ∧
    (itsQueueAfterMovi.lpiEntry? 8192).map (fun e => e.pending) = some true ∧
    itsQueueAfterClear.pendingLpi? = none ∧
    itsQueueAfterDiscard.itsMappings = [] ∧
    (itsQueueAfterDiscard.itsTranslate 0x1234 5).1 = none ∧
    itsQueueAfterDiscard.itsCwriter = 32 * 5 ∧
    itsQueueAfterDiscard.itsCreadr = 32 * 5 := by
  native_decide

def lpiMemState : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := g.setLpiConfig 8201 true 0x40
  let g := g.setLpiConfig 8202 false 0x80
  let g := g.raiseLpi 8192
  let g := g.raiseLpi 8201
  { g with gicrPropbaser := 0x500000, gicrPendbaser := 0x501000 }

def lpiMemWritten : Memory :=
  let m := lpiMemState.writeLpiConfigTable Memory.zero
  lpiMemState.writeLpiPendingTable m

def lpiMemReloaded : GicState :=
  let g0 : GicState := { gicrPropbaser := 0x500000, gicrPendbaser := 0x501000 }
  let g1 := (g0.loadLpiConfig lpiMemWritten 8192).loadLpiConfig lpiMemWritten 8201
    |>.loadLpiConfig lpiMemWritten 8202
  (g1.loadLpiPending lpiMemWritten 8192).loadLpiPending lpiMemWritten 8201
    |>.loadLpiPending lpiMemWritten 8202

theorem lpi_config_pending_memory_table_roundtrip :
    lpiMemWritten.read8 0x500000 = 0x81 ∧
    lpiMemWritten.read8 0x500009 = 0x41 ∧
    lpiMemWritten.read8 0x50000A = 0x80 ∧
    lpiMemWritten.read8 0x501000 = 0x01 ∧
    lpiMemWritten.read8 0x501001 = 0x02 ∧
    (lpiMemReloaded.lpiEntry? 8192).map (fun e => (e.enabled, e.priority, e.pending)) =
      some (true, 0x80, true) ∧
    (lpiMemReloaded.lpiEntry? 8201).map (fun e => (e.enabled, e.priority, e.pending)) =
      some (true, 0x40, true) ∧
    (lpiMemReloaded.lpiEntry? 8202).map (fun e => e.enabled) = some false := by
  native_decide

def itsMemBase : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := g.setLpiConfig 8193 true 0x80
  let g := g.setItsEnabled true
  { g with itsCbaser := 0x600000 }

def itsMemStep1 := itsMemBase.itsMemorySubmit Memory.zero (.mapd 0x1234)
def itsMemStep2 := itsMemStep1.2.itsMemorySubmit itsMemStep1.1 (.mapti 0x1234 5 8192)
def itsMemAfterDoorbell := itsMemStep2.2.itsDoorbell 0x1234 5
def itsMemStep3 := itsMemAfterDoorbell.itsMemorySubmit itsMemStep2.1 (.movi 0x1234 5 8193)
def itsMemStep4 := itsMemStep3.2.itsMemorySubmit itsMemStep3.1 (.discard 0x1234 5)

theorem its_memory_command_queue_flow :
    itsMemStep3.2.itsCwriter = 96 ∧
    itsMemStep3.2.itsCreadr = 96 ∧
    itsMemStep3.2.pendingLpi? = some 8192 ∧
    (itsMemStep3.2.itsMapping? 0x1234 5).map (fun m => m.icid) = some 8193 ∧
    (itsMemStep3.2.lpiEntry? 8192).map (fun e => e.pending) = some true ∧
    readItsCommand itsMemStep3.1 0x600040 = some (.movi 0x1234 5 8193) ∧
    itsMemStep4.2.itsCreadr = 128 ∧
    itsMemStep4.2.itsMappings = [] ∧
    (itsMemStep4.2.itsTranslate 0x1234 5).1 = none := by
  native_decide

/-! Multi-level ITS Device Table / ITT memory semantics. -/

def itsMlBaser : UInt64 := 0xC107000000700000

def itsMlMem : Memory :=
  Memory.zero.write64 0x700048 0x8000000000710000  -- L1[9] valid -> L2 at 0x710000

def itsMlGic : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := g.setLpiConfig 8193 true 0x80
  let g := { g with itsCbaser := 0x600000, itsDeviceBaser := itsMlBaser }
  g.setItsEnabled true

def itsMlMapd := itsMlGic.itsMemorySubmitTables itsMlMem (.mapdAt 0x1234 0x720000 4)
def itsMlMapti := itsMlMapd.2.itsMemorySubmitTables itsMlMapd.1 (.mapti 0x1234 5 8192)
def itsMlPending := itsMlMapti.2.raiseLpi 8192
def itsMlMovi := itsMlPending.itsMemorySubmitTables itsMlMapti.1 (.movi 0x1234 5 8193)
def itsMlDiscard := itsMlMovi.2.itsMemorySubmitTables itsMlMovi.1 (.discard 0x1234 5)

theorem its_multilevel_device_itt_tables :
    itsMlMapd.1.read64 0x7101A0 = 0x1C8007 ∧
    itsMlMapti.1.read64 0x72003C = 0x8003 ∧
    itsMlMapti.2.itsMemoryLookup itsMlMapti.1 0x1234 5 = some 8192 ∧
    itsMlPending.pendingLpi? = some 8192 ∧
    itsMlMovi.1.read64 0x72003C = 0x200100008003 ∧
    itsMlMovi.2.itsMemoryLookup itsMlMovi.1 0x1234 5 = some 8192 ∧
    itsMlMovi.2.pendingLpi? = some 8192 ∧
    (itsMlMovi.2.lpiEntry? 8192).map (fun e => e.pending) = some true ∧
    itsMlDiscard.1.read64 0x72003C = 0 ∧
    itsMlDiscard.2.itsMemoryLookup itsMlDiscard.1 0x1234 5 = none ∧
    itsMlDiscard.2.pendingLpi? = none := by
  native_decide

theorem its_multilevel_requires_valid_l1_entry :
    let g := { itsMlGic with itsCbaser := 0x600000 }
    let p := g.itsMemorySubmitTables Memory.zero (.mapdAt 0x1234 0x720000 4)
    p.2.itsReadDeviceEntry p.1 0x1234 = none ∧
    p.2.itsMemoryLookup p.1 0x1234 5 = none := by
  native_decide

def itsDirectBaser : UInt64 := 0x8107000000700000

theorem its_direct_device_table :
    let g0 := { itsMlGic with itsDeviceBaser := itsDirectBaser, itsCbaser := 0x600000 }
    let p := g0.itsMemorySubmitTables Memory.zero (.mapdAt 0x12 0x720000 4)
    let q := p.2.itsMemorySubmitTables p.1 (.mapti 0x12 3 8192)
    p.1.read64 (0x700000 + 0x12 * 8) = 0x1C8007 ∧
    q.2.itsMemoryLookup q.1 0x12 3 = some 8192 := by
  native_decide

/-! Official ARM GICv3 ITS command word layouts. -/

theorem its_official_command_word_layouts :
    let mapd := encodeItsCommand (.mapdAt 0x1234 0x720000 4)
    let mapc := encodeItsCommand (.mapc 1 3)
    let mapti := encodeItsCommand (.maptiIcid 0x1234 5 8192 1)
    let movi := encodeItsCommand (.movi 0x1234 5 2)
    let discard := encodeItsCommand (.discard 0x1234 5)
    let clear := encodeItsCommand (.clearLpiAt 0x1234 5)
    mapd.w0 = 0x0000123400000008 ∧ mapd.w1 = 3 ∧
    mapd.w2 = 0x8000000000720000 ∧ mapd.w3 = 0 ∧
    mapc.w0 = 9 ∧ mapc.w1 = 0 ∧
    mapc.w2 = 0x8000000000030001 ∧ mapc.w3 = 0 ∧
    mapti.w0 = 0x000012340000000A ∧
    mapti.w1 = 0x0000200000000005 ∧ mapti.w2 = 1 ∧ mapti.w3 = 0 ∧
    movi.w0 = 0x0000123400000001 ∧ movi.w1 = 5 ∧
    movi.w2 = 2 ∧ movi.w3 = 0 ∧
    discard.w0 = 0x000012340000000F ∧ discard.w1 = 5 ∧
    clear.w0 = 0x0000123400000004 ∧ clear.w1 = 5 := by
  native_decide

theorem its_official_command_roundtrip :
    let mem0 := writeItsCommand Memory.zero 0x600000 (.mapdAt 0x1234 0x720000 4)
    let mem1 := writeItsCommand mem0 0x600020 (.mapc 1 3)
    let mem2 := writeItsCommand mem1 0x600040 (.maptiIcid 0x1234 5 8192 1)
    let mem3 := writeItsCommand mem2 0x600060 (.movi 0x1234 5 2)
    let mem4 := writeItsCommand mem3 0x600080 (.discard 0x1234 5)
    let mem5 := writeItsCommand mem4 0x6000A0 (.clearLpiAt 0x1234 5)
    let mem6 := writeItsCommand mem5 0x6000C0 (.mapcInvalid 7)
    readItsCommand mem0 0x600000 = some (.mapdAt 0x1234 0x720000 4) ∧
    readItsCommand mem1 0x600020 = some (.mapc 1 3) ∧
    readItsCommand mem2 0x600040 = some (.maptiIcid 0x1234 5 8192 1) ∧
    readItsCommand mem3 0x600060 = some (.movi 0x1234 5 2) ∧
    readItsCommand mem4 0x600080 = some (.discard 0x1234 5) ∧
    readItsCommand mem5 0x6000A0 = some (.clearLpiAt 0x1234 5) ∧
    readItsCommand mem6 0x6000C0 = some (.mapcInvalid 7) := by
  native_decide

/-! Strict ARM Device/Collection/vPE tables and official command semantics. -/

def itsStrictDevBaser : UInt64 := 0xC107000000700000
def itsStrictColBaser : UInt64 := 0x8407000000730000
def itsStrictVpeBaser : UInt64 := 0x8207000000740000

def itsStrictMem : Memory :=
  Memory.zero.write64 0x700048 0x8000000000710000  -- L1[9] valid -> L2 at 0x710000

def itsStrictGic : GicState :=
  let g := ({ } : GicState).setLpiConfig 8192 true 0x80
  let g := g.setLpiConfig 8193 true 0x80
  let g := { g with itsCbaser := 0x600000, itsDeviceBaser := itsStrictDevBaser,
                     itsCollectionBaser := itsStrictColBaser,
                     itsVpeBaser := itsStrictVpeBaser,
                     gicrPropbaser := 0x500000, gicrPendbaser := 0x501000 }
  g.setItsEnabled true

def itsStrictMapd := itsStrictGic.itsMemorySubmitTables itsStrictMem (.mapdAt 0x1234 0x720000 4)
def itsStrictBadMapti := itsStrictMapd.2.itsMemorySubmitTables itsStrictMapd.1
  (.maptiIcid 0x1234 5 8192 1)
def itsStrictMapc1 := itsStrictMapd.2.itsMemorySubmitTables itsStrictMapd.1 (.mapc 1 3)
def itsStrictMapc2 := itsStrictMapc1.2.itsMemorySubmitTables itsStrictMapc1.1 (.mapc 2 4)
def itsStrictMapti := itsStrictMapc1.2.itsMemorySubmitTables itsStrictMapc1.1
  (.maptiIcid 0x1234 5 8192 1)
def itsStrictPending := itsStrictMapti.2.raiseLpi 8192
def itsStrictMaptiPendingMem := itsStrictPending.writeLpiPendingTable itsStrictMapti.1
def itsStrictMapc2AfterMapti := itsStrictMapti.2.itsMemorySubmitTables
  itsStrictMapti.1 (.mapc 2 4)
def itsStrictBadMovi := itsStrictPending.itsMemorySubmitTables itsStrictMapti.1
  (.movi 0x1234 5 2)
def itsStrictMovi := itsStrictPending.itsMemorySubmitTables
  itsStrictMapc2AfterMapti.1 (.movi 0x1234 5 2)
def itsStrictClear := itsStrictPending.itsMemorySubmitTables itsStrictMaptiPendingMem
  (.clearLpiAt 0x1234 5)
def itsStrictDiscard := itsStrictPending.itsMemorySubmitTables itsStrictMapti.1
  (.discard 0x1234 5)

theorem its_strict_collection_device_itt_flow :
    itsStrictMapd.1.read64 0x7101A0 = 0x1C8007 ∧
    itsStrictBadMapti.1.read64 0x72003C = 0 ∧
    itsStrictBadMapti.2.itsMemoryLookup itsStrictBadMapti.1 0x1234 5 = none ∧
    itsStrictMapc1.1.read64 0x730008 = 7 ∧
    (itsStrictMapc1.2.itsCollection? 1).map (fun c => c.rdbase) = some 3 ∧
    itsStrictMapti.1.read64 0x72003C = 0x100008003 ∧
    itsStrictMapti.1.read32 0x720044 = 0x3FF ∧
    itsStrictMapti.2.itsMemoryLookup itsStrictMapti.1 0x1234 5 = some 8192 ∧
    itsStrictMapti.2.itsMemoryLookupFull itsStrictMapti.1 0x1234 5 = some (8192, 1) ∧
    itsStrictBadMovi.1.read64 0x72003C = 0x100008003 ∧
    itsStrictMapc2.1.read64 0x730010 = 9 ∧
    itsStrictMovi.1.read64 0x72003C = 0x200008003 ∧
    itsStrictMovi.2.itsMemoryLookupFull itsStrictMovi.1 0x1234 5 = some (8192, 2) ∧
    itsStrictMovi.2.pendingLpi? = some 8192 ∧
    itsStrictClear.2.pendingLpi? = none ∧
    (itsStrictClear.1.read8 0x501000 &&& 1) = 0 ∧
    itsStrictDiscard.2.itsMemoryLookup itsStrictDiscard.1 0x1234 5 = none ∧
    itsStrictDiscard.1.read64 0x72003C = 0 ∧
    itsStrictDiscard.2.pendingLpi? = none := by
  native_decide

def itsStrictVpeMem : Memory :=
  match itsStrictGic.itsWriteVpe Memory.zero 3 0x800000 16 5 with
  | some m => m
  | none => Memory.zero

def itsStrictVpeIndBaser : UInt64 := 0xC207000000750000

def itsStrictVpeIndMem : Memory :=
  ((Memory.zero.write64 0x750000 0x8000000000760000).write64 0x700048
    0x8000000000710000)

def itsStrictVpeIndGic : GicState :=
  { itsStrictGic with itsDeviceBaser := itsStrictDevBaser,
                      itsVpeBaser := itsStrictVpeIndBaser }

def itsStrictVpeIndWritten : Memory :=
  match itsStrictVpeIndGic.itsWriteVpe itsStrictVpeIndMem 3 0x800000 16 5 with
  | some m => m
  | none => Memory.zero

theorem its_strict_vpe_table_layout :
    itsStrictVpeMem.read64 0x740018 = 0x14000000201F ∧
    itsStrictGic.itsReadVpe itsStrictVpeMem 3 = some (0x800000, 16, 5) ∧
    itsStrictVpeIndWritten.read64 0x760018 = 0x14000000201F ∧
    itsStrictVpeIndGic.itsReadVpe itsStrictVpeIndWritten 3 = some (0x800000, 16, 5) ∧
    itsStrictGic.itsReadVpe itsStrictVpeMem 4 = none := by
  native_decide

/-! GICv4 vPE/vLPI command word layouts and strict table flow. -/

theorem gicv4_command_word_layouts :
    let vmapp := encodeItsCommand
      (.vmapp 3 0x800000 16 5 true false false 0x900000 1023)
    let vmapti := encodeItsCommand (.vmapti 0x1234 5 3 8192 1023)
    let vmovi := encodeItsCommand (.vmovi 0x1234 5 3 true 9000)
    let vmovp := encodeItsCommand (.vmovp 3 5 0x12 0x34 true 1023)
    let vinv := encodeItsCommand (.vinvall 3)
    let vsgi := encodeItsCommand (.vsgi 3 2 0xA true true true)
    vmapp.w0 = 0x00900029 ∧ vmapp.w1 = 0x00000003000003FF ∧
    vmapp.w2 = 0x8000000000050000 ∧ vmapp.w3 = 0x0080000F ∧
    vmapti.w0 = 0x000012340000002A ∧ vmapti.w1 = 0x0000000300000005 ∧
    vmapti.w2 = 0x000003FF00002000 ∧ vmapti.w3 = 0 ∧
    vmovi.w0 = 0x0000123400000021 ∧ vmovi.w1 = 0x0000000300000005 ∧
    vmovi.w2 = 0x0000232800000001 ∧ vmovi.w3 = 0 ∧
    vmovp.w0 = 0x0000001200000022 ∧ vmovp.w1 = 0x0000000300000034 ∧
    vmovp.w2 = 0x8000000000050000 ∧ vmovp.w3 = 1023 ∧
    vinv.w0 = 0x2D ∧ vinv.w1 = 0x0000000300000000 ∧
    vinv.w2 = 0 ∧ vinv.w3 = 0 ∧
    vsgi.w0 = 0x0000000200A00723 ∧ vsgi.w1 = 0x0000000300000000 ∧
    vsgi.w2 = 0 ∧ vsgi.w3 = 0 := by
  native_decide

theorem gicv4_command_roundtrip :
    let m0 := writeItsCommand Memory.zero 0x600000
      (.vmapp 3 0x800000 16 5 true false false 0x900000 1023)
    let m1 := writeItsCommand m0 0x600020 (.vmapti 0x1234 5 3 8192 1023)
    let m2 := writeItsCommand m1 0x600040 (.vmovi 0x1234 5 3 true 9000)
    let m3 := writeItsCommand m2 0x600060 (.vmovp 3 5 0x12 0x34 true 1023)
    let m4 := writeItsCommand m3 0x600080 (.vinvall 3)
    let m5 := writeItsCommand m4 0x6000A0 (.vsgi 3 2 0xA true true true)
    readItsCommand m0 0x600000 =
      some (.vmapp 3 0x800000 16 5 true false false 0x900000 1023) ∧
    readItsCommand m1 0x600020 = some (.vmapti 0x1234 5 3 8192 1023) ∧
    readItsCommand m2 0x600040 = some (.vmovi 0x1234 5 3 true 9000) ∧
    readItsCommand m3 0x600060 = some (.vmovp 3 5 0x12 0x34 true 1023) ∧
    readItsCommand m4 0x600080 = some (.vinvall 3) ∧
    readItsCommand m5 0x6000A0 = some (.vsgi 3 2 0xA true true true) := by
  native_decide

def itsV4Gic : GicState := itsStrictGic
def itsV4Mem0 : Memory := itsStrictMem

def itsV4Mapd := itsV4Gic.itsMemorySubmitTables itsV4Mem0 (.mapdAt 0x1234 0x720000 4)
def itsV4Mapc := itsV4Mapd.2.itsMemorySubmitTables itsV4Mapd.1 (.mapc 1 3)
def itsV4Vmapp := itsV4Mapc.2.itsMemorySubmitTables itsV4Mapc.1
  (.vmapp 3 0x800000 16 5 true false false 0x900000 1023)
def itsV4Mapti := itsV4Vmapp.2.itsMemorySubmitTables itsV4Vmapp.1
  (.vmapti 0x1234 5 3 8192 1023)
def itsV4BadMapti := itsV4Mapti.2.itsMemorySubmitTables itsV4Mapti.1
  (.vmapti 0x1234 6 4 8192 1023)
def itsV4Vmapp4 := itsV4Mapti.2.itsMemorySubmitTables itsV4Mapti.1
  (.vmapp 4 0x810000 16 6 true false false 0 1023)
def itsV4Pending := itsV4Vmapp4.2.raiseVlpi 3 8192
def itsV4Vmovi := itsV4Pending.itsMemorySubmitTables itsV4Vmapp4.1
  (.vmovi 0x1234 5 4 true 9000)
def itsV4Vmovp := itsV4Vmapp4.2.itsMemorySubmitTables itsV4Vmapp4.1
  (.vmovp 3 7 0x12 0x34 true 1023)
def itsV4Vinval := itsV4Vmapp4.2.itsMemorySubmitTables itsV4Vmapp4.1
  (.vinvall 3)
def itsV4VinvalBad := itsV4Vmapp4.2.itsMemorySubmitTables itsV4Vmapp4.1
  (.vinvall 9)
def itsV4Vsgi := itsV4Vmapp4.2.itsMemorySubmitTables itsV4Vmapp4.1
  (.vsgi 3 2 0xA true true true)
def itsV4VsgiClear := itsV4Vsgi.2.itsMemorySubmitTables itsV4Vsgi.1
  (.vsgi 3 2 0xA false true false)
def itsV4VmappRemove := itsV4Vmapp4.2.itsMemorySubmitTables itsV4Vmapp4.1
  (.vmapp 4 0 1 0 false false false 0 0)
def itsV4NoVpeGic : GicState := { itsStrictGic with itsVpeBaser := 0 }
def itsV4NoVpe := itsV4NoVpeGic.itsMemorySubmitTables itsV4Mem0
  (.vmapp 3 0x800000 16 5 true false false 0 1023)

theorem gicv4_vpe_vlpi_flow :
    itsV4Vmapp.1.read64 0x740018 = 0x14000000201F ∧
    itsV4Vmapp.2.itsReadVpe itsV4Vmapp.1 3 = some (0x800000, 16, 5) ∧
    itsV4Mapti.1.read64 0x72003C = 0x0003000000008001 ∧
    itsV4Mapti.1.read32 0x720044 = 0x3FF ∧
    itsV4Mapti.2.itsMemoryLookupVirtual itsV4Mapti.1 0x1234 5 =
      some (8192, 3, 1023) ∧
    itsV4Mapti.2.itsMemoryLookup itsV4Mapti.1 0x1234 5 = none ∧
    (itsV4Mapti.2.itsMapping? 0x1234 5).map
      (fun m => (m.virtual, m.vpeId, m.doorbell)) = some (true, 3, 1023) ∧
    itsV4BadMapti.1.read64 0x720048 = 0 ∧
    itsV4BadMapti.2.itsMemoryLookupVirtual itsV4BadMapti.1 0x1234 6 = none ∧
    itsV4Pending.pendingVlpi? = some (3, 8192) ∧
    itsV4Vmovi.1.read64 0x72003C = 0x0004000000008001 ∧
    itsV4Vmovi.1.read32 0x720044 = 9000 ∧
    itsV4Vmovi.2.itsMemoryLookupVirtual itsV4Vmovi.1 0x1234 5 =
      some (8192, 4, 9000) ∧
    itsV4Vmovi.2.pendingVlpi? = some (4, 8192) ∧
    itsV4Vmovi.2.pendingVlpi? ≠ some (3, 8192) ∧
    itsV4Vmovp.1.read64 0x740018 = 0x1C000000201F ∧
    itsV4Vmovp.2.itsReadVpe itsV4Vmovp.1 3 = some (0x800000, 16, 7) ∧
    itsV4Vinval.2.itsVInvCount = 1 ∧
    itsV4VinvalBad.2.itsVInvCount = 0 ∧
    itsV4Vsgi.2.pendingVsgi? 3 = some 2 ∧
    itsV4VsgiClear.2.pendingVsgi? 3 = none ∧
    itsV4VmappRemove.1.read64 0x740020 = 0 ∧
    itsV4VmappRemove.2.itsReadVpe itsV4VmappRemove.1 4 = none ∧
    (itsV4VmappRemove.2.itsVpe? 4) = none ∧
    itsV4NoVpe.2.itsVpe? 3 = none ∧
    itsV4NoVpe.1.read64 0x740018 = 0 := by
  native_decide

theorem gicv4_vlpi_guest_ack_eoi :
    let g := ({} : GicState).raiseVlpi 3 8192 |>.raiseVlpi 3 8193
    let (irq1, g1) := g.guestAcknowledge
    let (irq2, g2) := g1.guestAcknowledge
    g.pendingVlpi? = some (3, 8192) ∧
    irq1 = some 8192 ∧
    g1.activeVlpi? = some (3, 8192) ∧
    g1.pendingVlpi? = some (3, 8193) ∧
    g1.guestHppir1? = some 8193 ∧
    irq2 = some 8193 ∧
    (g1.guestEoi 8192).activeVlpi? = none ∧
    (g1.guestEoi 8192).pendingVlpi? = some (3, 8193) ∧
    ((g2.guestEoi 8193).guestEoi 8192).activeVlpi? = none := by
  native_decide

/-! GICv4.1 VPROPBASER/VPENDBASER virtual LPI tables and VPT integration. -/

def gicv4VpropBaser : UInt64 := 0x520000 ||| 15
def gicv4VpendBaser : UInt64 := 0x8000000000530000

def gicv4VptGic : GicState :=
  { itsStrictGic with gicrVpropbaser := gicv4VpropBaser,
                       gicrVpendbaser := gicv4VpendBaser }

def gicv4VptMemCfg : Memory :=
  let m := Memory.zero.write8 0x520000 0x41
  m.write8 0x520001 0x80

theorem gicv4_vprop_vpend_register_fields :
    let g0 := ({} : GicState).gicrWrite 0x20070 gicv4VpropBaser
    let g1 := g0.gicrWrite 0x20078 gicv4VpendBaser
    let g2 := g1.gicrWrite 0x20078 0x0000000000530000
    g1.gicrRead 0x20070 = gicv4VpropBaser ∧
    g1.gicrRead 0x20078 = gicv4VpendBaser ∧
    g1.gicrVpropbaser = gicv4VpropBaser ∧
    g1.gicrVpendbaser = gicv4VpendBaser ∧
    g1.vpropIdBits = 15 ∧
    g1.vlpiConfigBase = 0x520000 ∧
    g1.vlpiPendingBase = 0x530000 ∧
    g1.vpeActive = true ∧
    g2.vpeActive = false ∧
    (g1.descheduleVpe).vpeActive = false ∧
    (g1.descheduleVpe).gicrVpendbaser = 0x530000 := by
  native_decide

theorem gicv4_vlpi_config_pending_tables :
    let g0 := gicv4VptGic.loadVlpiConfig gicv4VptMemCfg 3 8192
      |>.loadVlpiConfig gicv4VptMemCfg 3 8193
    let g1 := g0.raiseVlpi 3 8192 |>.raiseVlpi 3 8193
    let memCfg := g1.writeVlpiConfigTable Memory.zero
    let memPend := g1.writeVlpiPendingTable Memory.zero
    let memPendReload := memPend.write8 0x530000 0x01
    let g2 := g0.loadVlpiPending memPendReload 3 8192
      |>.loadVlpiPending memPendReload 3 8193
    (g0.vlpiEntry? 3 8192).map (fun e => (e.enabled, e.priority)) = some (true, 0x40) ∧
    (g0.vlpiEntry? 3 8193).map (fun e => (e.enabled, e.priority)) = some (false, 0x80) ∧
    memCfg.read8 0x520000 = 0x41 ∧
    memCfg.read8 0x520001 = 0x80 ∧
    memPend.read8 0x530000 = 0x03 ∧
    (g2.vlpiEntry? 3 8192).map (fun e => e.pending) = some true ∧
    (g2.vlpiEntry? 3 8193).map (fun e => e.pending) = some false ∧
    (g2.pendingVlpi? = some (3, 8192)) := by
  native_decide

def itsV4TblGic : GicState :=
  { itsV4Gic with gicrVpropbaser := gicv4VpropBaser }

def itsV4TblMapd := itsV4TblGic.itsMemorySubmitTables itsStrictMem
  (.mapdAt 0x1234 0x720000 4)
def itsV4TblMapc := itsV4TblMapd.2.itsMemorySubmitTables itsV4TblMapd.1 (.mapc 1 3)
def itsV4TblVmapp3 := itsV4TblMapc.2.itsMemorySubmitTables itsV4TblMapc.1
  (.vmapp 3 0x800000 16 5 true false false 0 1023)
def itsV4TblScheduled := itsV4TblVmapp3.2.scheduleVpe 3
def itsV4TblVmappUpdate := itsV4TblScheduled.itsMemorySubmitTables
  itsV4TblVmapp3.1 (.vmapp 3 0x820000 16 7 true false false 0 1023)
def itsV4TblVmapp4 := itsV4TblVmapp3.2.itsMemorySubmitTables itsV4TblVmapp3.1
  (.vmapp 4 0x810000 16 6 true false false 0 1023)
def itsV4TblMapti := itsV4TblVmapp4.2.itsMemorySubmitTables itsV4TblVmapp4.1
  (.vmapti 0x1234 5 3 8192 1023)
def itsV4TblPendingMem := itsV4TblMapti.1.write8 0x800000 0x01
def itsV4TblPendingState := itsV4TblMapti.2.raiseVlpi 3 8192
def itsV4TblVmovi := itsV4TblPendingState.itsMemorySubmitTables itsV4TblPendingMem
  (.vmovi 0x1234 5 4 true 9000)

theorem gicv4_vpe_schedule_and_vpt_migration :
    itsV4TblScheduled.runningVpe = 3 ∧
    itsV4TblScheduled.vpeActive = true ∧
    itsV4TblScheduled.gicrVpendbaser = 0x8000000000800000 ∧
    itsV4TblVmappUpdate.2.itsReadVpe itsV4TblVmappUpdate.1 3 =
      some (0x820000, 16, 7) ∧
    itsV4TblVmappUpdate.2.gicrVpendbaser = 0x8000000000820000 ∧
    itsV4TblVmappUpdate.2.runningVpe = 3 ∧
    itsV4TblVmappUpdate.2.vpeActive = true ∧
    itsV4TblVmovi.1.read8 0x800000 = 0 ∧
    itsV4TblVmovi.1.read8 0x810000 = 1 ∧
    itsV4TblVmovi.2.pendingVlpi? = some (4, 8192) ∧
    itsV4TblVmovi.2.itsMemoryLookupVirtual itsV4TblVmovi.1 0x1234 5 =
      some (8192, 4, 9000) := by
  native_decide

/-! Remaining ITS commands INT/SYNC/INVALL/MOVALL/VMAPI and GICv4.1 VPT status. -/

theorem its_remaining_command_word_layouts :
    let intc := encodeItsCommand (.int 0x1234 5)
    let sync := encodeItsCommand (.sync 3)
    let invall := encodeItsCommand (.invall 1)
    let movall := encodeItsCommand (.movall 3 5)
    let vmapi := encodeItsCommand (.vmapi 0x1234 8192 3 9000)
    intc.w0 = 0x0000123400000003 ∧ intc.w1 = 5 ∧ intc.w2 = 0 ∧ intc.w3 = 0 ∧
    sync.w0 = 5 ∧ sync.w1 = 0 ∧ sync.w2 = 0x0000000000030000 ∧ sync.w3 = 0 ∧
    invall.w0 = 0x0D ∧ invall.w1 = 0 ∧ invall.w2 = 1 ∧ invall.w3 = 0 ∧
    movall.w0 = 0x0E ∧ movall.w1 = 0 ∧
    movall.w2 = 0x0000000000030000 ∧ movall.w3 = 0x0000000000050000 ∧
    vmapi.w0 = 0x000012340000002B ∧
    vmapi.w1 = 0x0000000300002000 ∧
    vmapi.w2 = 0x0000232800000000 ∧ vmapi.w3 = 0 := by
  native_decide

theorem its_remaining_command_roundtrip :
    let m0 := writeItsCommand Memory.zero 0x600000 (.int 0x1234 5)
    let m1 := writeItsCommand m0 0x600020 (.sync 3)
    let m2 := writeItsCommand m1 0x600040 (.invall 1)
    let m3 := writeItsCommand m2 0x600060 (.movall 3 5)
    let m4 := writeItsCommand m3 0x600080 (.vmapi 0x1234 8192 3 9000)
    readItsCommand m0 0x600000 = some (.int 0x1234 5) ∧
    readItsCommand m1 0x600020 = some (.sync 3) ∧
    readItsCommand m2 0x600040 = some (.invall 1) ∧
    readItsCommand m3 0x600060 = some (.movall 3 5) ∧
    readItsCommand m4 0x600080 = some (.vmapi 0x1234 8192 3 9000) := by
  native_decide

theorem its_sync_invall_movall_state :
    let g0 : GicState :=
      { (({} : GicState).setItsEnabled true) with
          itsCollections := [{ icid := 1, rdbase := 3 }, { icid := 2, rdbase := 5 }] }
    let g1 := g0.itsSubmit (.sync 3)
    let g2 := g1.itsSubmit (.invall 1)
    let g3 := g2.itsSubmit (.movall 3 5)
    let g4 := g3.itsSubmit (.movall 5 5)
    g3.itsSyncCount = 1 ∧ g3.itsInvAllCount = 1 ∧
    (g3.itsCollections.map (fun c => c.rdbase)) = [5, 5] ∧
    g4.itsCollections = g3.itsCollections ∧
    g4.itsSyncCount = 1 ∧ g4.itsInvAllCount = 1 := by
  native_decide

def itsV4ApiGic : GicState := itsStrictGic

def itsV4ApiMapd := itsV4ApiGic.itsMemorySubmitTables itsStrictMem
  (.mapdAt 0x1234 0x720000 16)
def itsV4ApiMapc := itsV4ApiMapd.2.itsMemorySubmitTables itsV4ApiMapd.1 (.mapc 1 3)
def itsV4ApiVmapp := itsV4ApiMapc.2.itsMemorySubmitTables itsV4ApiMapc.1
  (.vmapp 3 0x800000 16 5 true false false 0 1023)
def itsV4ApiApi := itsV4ApiVmapp.2.itsMemorySubmitTables itsV4ApiVmapp.1
  (.vmapi 0x1234 8192 3 9000)
def itsV4ApiInt := itsV4ApiApi.2.itsMemorySubmitTables itsV4ApiApi.1
  (.int 0x1234 8192)
def itsV4ApiClear := itsV4ApiInt.2.itsMemorySubmitTables itsV4ApiInt.1
  (.clearLpiAt 0x1234 8192)
def itsV4ApiBadVpe := itsV4ApiVmapp.2.itsMemorySubmitTables itsV4ApiVmapp.1
  (.vmapi 0x1234 8193 9 9000)

theorem its_vmapi_int_clear_virtual_lpi :
    itsV4ApiApi.1.read64 0x738000 = 0x0003000000008001 ∧
    itsV4ApiApi.1.read32 0x738008 = 9000 ∧
    itsV4ApiApi.2.itsMemoryLookupVirtual itsV4ApiApi.1 0x1234 8192 =
      some (8192, 3, 9000) ∧
    (itsV4ApiApi.2.itsMapping? 0x1234 8192).map
      (fun m => (m.virtual, m.vpeId, m.intid)) = some (true, 3, 8192) ∧
    itsV4ApiBadVpe.1.read64 (0x720000 + 8193 * 12) = 0 ∧
    itsV4ApiBadVpe.2.itsMemoryLookupVirtual itsV4ApiBadVpe.1 0x1234 8193 = none ∧
    itsV4ApiInt.2.pendingVlpi? = some (3, 8192) ∧
    itsV4ApiInt.1.read8 0x800000 = 1 ∧
    itsV4ApiClear.2.pendingVlpi? = none ∧
    itsV4ApiClear.1.read8 0x800000 = 0 := by
  native_decide

theorem gicv4_vpt_status_bits :
    let g0 := gicv4VptGic.raiseVlpi 3 8192
    g0.gicrVpendbaser = 0xB000000000530000 ∧
    (g0.gicrVpendbaser &&& vptDirtyBit) != 0 ∧
    (g0.gicrVpendbaser &&& vptPendingLastBit) != 0 ∧
    let g1 := g0.clearVlpiPending 3 8192
    (g1.gicrVpendbaser &&& vptDirtyBit) != 0 ∧
    (g1.gicrVpendbaser &&& vptPendingLastBit) = 0 ∧
    let s := itsV4TblScheduled.raiseVlpi 3 8192
    s.gicrVpendbaser = 0xB000000000800000 ∧
    s.descheduleVpe.gicrVpendbaser = 0x7000000000800000 ∧
    s.descheduleVpe.vpeActive = false := by
  native_decide

/-! GICv4.1 VSGI priority/group delivery, VPT dirty/IDAI cycle, ITS stall/error. -/

theorem gicv4_vsgi_priority_group_delivery :
    let g0 := itsV4TblVmapp4.2.raiseVsgiConfigured 3 2 0xA false false true
    let g1 := g0.raiseVsgiConfigured 3 5 0x4 true false true
    let g2 := g1.raiseVsgiConfigured 3 5 0x4 true true false
    g1.pendingVsgi? 3 = some 5 ∧
    (g1.vsgiEntry? 3 2).map (fun e => (e.priority, e.group, e.pending)) =
      some (0xA0, false, true) ∧
    (g1.vsgiEntry? 3 5).map (fun e => (e.priority, e.group, e.pending)) =
      some (0x40, true, true) ∧
    g2.pendingVsgi? 3 = some 2 ∧
    (g2.vsgiEntry? 3 5).map (fun e => e.pending) = some false ∧
    let (ack, gAck) := g1.acknowledgeVsgi 3 5
    ack = some 5 ∧
    gAck.activeVsgi? 3 = some 5 ∧
    gAck.pendingVsgi? 3 = some 2 ∧
    (gAck.eoiVsgi 5).activeVsgi? 3 = none := by
  native_decide

theorem gicv4_vpt_dirty_idai_cycle :
    let s := itsV4TblScheduled.raiseVlpi 3 8192
    s.gicrVpendbaser = 0xB000000000800000 ∧
    s.finishVptWriteback.gicrVpendbaser = 0xA000000000800000 ∧
    (s.finishVptWriteback.gicrVpendbaser &&& vptDirtyBit) = 0 ∧
    (s.finishVptWriteback.gicrVpendbaser &&& vptPendingLastBit) != 0 ∧
    s.descheduleVpe.gicrVpendbaser = 0x7000000000800000 ∧
    (s.descheduleVpe.gicrVpendbaser &&& vptIdaiBit) != 0 ∧
    let d := s.descheduleVpe
    (d.scheduleVpe 3).gicrVpendbaser = 0xA000000000800000 ∧
    (d.scheduleVpe 3).vpeActive = true := by
  native_decide

def itsStallGic : GicState :=
  let g := ({} : GicState).setItsEnabled true
  { g with itsCbaser := 0x600000, itsCwriter := 32 }

def itsStallProc := itsStallGic.itsProcessQueueMemoryTables Memory.zero

theorem its_stall_and_error_semantics :
    itsStallProc.2.itsStalled = true ∧
    itsStallProc.2.itsCreadr = 0 ∧
    itsStallProc.2.itsRead 0x90 = 1 ∧
    itsStallProc.2.clearItsStall.itsStalled = false ∧
    itsStallProc.2.clearItsStall.itsRead 0x90 = 0 ∧
    (itsStallProc.2.itsWrite 0x88 32).itsStalled = false ∧
    itsV4ApiBadVpe.2.itsErrorCount = 1 ∧
    itsV4ApiApi.2.itsErrorCount = 0 ∧
    itsV4NoVpe.2.itsErrorCount = 1 := by
  native_decide
