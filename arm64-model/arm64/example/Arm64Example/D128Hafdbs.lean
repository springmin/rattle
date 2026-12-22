-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! VMSAv9-128 (FEAT_D128) stage-2 hardware AF and dirty-state updates:
    VTCR_EL2.HA/HD/HAFT descriptor writes on 128-bit table and leaf
    descriptors, forced S2PIE dirty-bit[7] transitions and dirty Permission
    faults, high-word preservation, guest-stage-2 AF writeback, and D128
    guest instruction fetch through a hardware-updated stage-2 table. -/

def d128HwWriteDesc (mem : Memory) (addr lo hi : UInt64) : Memory :=
  (mem.write64 addr lo).write64 (addr + 8) hi

/-- D128 4 KiB 128-bit stage-2 tree mapping IPA 0x5000 -> PA 0x9000. -/
def d128HwTrees (leafLo leafHi : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := d128HwWriteDesc mem 0x30000 0x31001 0
  let mem := d128HwWriteDesc mem 0x31000 0x32001 0
  let mem := d128HwWriteDesc mem 0x32000 0x33001 0
  let mem := d128HwWriteDesc mem 0x33000 0x34001 0
  d128HwWriteDesc mem (0x34000 + 0x50) leafLo leafHi

def d128HwWalk : D128WalkConfig :=
  { startLevel := -1, disch := false, iaBits := 48, paBits := 48 }

def d128HwPa? (r : TranslationResult) : Option UInt64 :=
  match r with
  | .ok pa _ => some pa
  | .fault _ => none

theorem d128_hafdbs_constants :
    vtcrEl2HaBit = (1 : UInt64) <<< 21 ∧
    vtcrEl2HdBit = (1 : UInt64) <<< 22 ∧
    vtcrEl2HaftBit = (1 : UInt64) <<< 44 ∧
    descriptorAccessFlagBit = (1 : UInt64) <<< 10 ∧
    stage2DirtyStateBit = (1 : UInt64) <<< 7 ∧
    descriptorAccessFlagBit = 0x400 ∧
    stage2DirtyStateBit = 0x80 := by
  decide +kernel

theorem d128_stage2_hafdbs_af_update :
    let vtcrNoHa := vtcrEl2D128Bit ||| 0x50010
    let vtcrHa := vtcrNoHa ||| vtcrEl2HaBit
    let vtcrHaft := vtcrHa ||| vtcrEl2HaftBit
    let cfgHa := S2PermConfig.make true vtcrHa 0xC 0
    let cfgHaft := S2PermConfig.make true vtcrHaft 0xC 0
    let t0 := d128HwTrees 0x9001 0
    let rNoHa := translateStage2AccessD128WithHwUpdate .g4k 0x30000 t0
      vtcrNoHa 0x5000 .read .kernel cfgHa d128HwWalk
    let rHa := translateStage2AccessD128WithHwUpdate .g4k 0x30000 t0
      vtcrHa 0x5000 .read .kernel cfgHa d128HwWalk
    let rHaft := translateStage2AccessD128WithHwUpdate .g4k 0x30000 t0
      vtcrHaft 0x5000 .read .kernel cfgHaft d128HwWalk
    rNoHa.1 = .fault (.accessFlagAt 3) ∧
    rNoHa.2.read64 0x34050 = 0x9001 ∧
    d128HwPa? rHa.1 = some 0x9000 ∧
    rHa.2.read64 0x34050 = 0x9401 ∧
    rHa.2.read64 0x34058 = 0 ∧
    rHa.2.read64 0x30000 = 0x31001 ∧
    rHa.2.read64 0x31000 = 0x32001 ∧
    rHa.2.read64 0x32000 = 0x33001 ∧
    rHa.2.read64 0x33000 = 0x34001 ∧
    d128HwPa? rHaft.1 = some 0x9000 ∧
    rHaft.2.read64 0x34050 = 0x9401 ∧
    rHaft.2.read64 0x30000 = 0x31401 ∧
    rHaft.2.read64 0x31000 = 0x32401 ∧
    rHaft.2.read64 0x32000 = 0x33401 ∧
    rHaft.2.read64 0x33000 = 0x34401 := by
  native_decide

theorem d128_stage2_hafdbs_high_word_preserved :
    let vtcrHa := vtcrEl2D128Bit ||| 0x50010 ||| vtcrEl2HaBit
    let cfg := S2PermConfig.make true vtcrHa 0xC 0
    let leafHi : UInt64 := (3 : UInt64) <<< 57
    let t0 := d128HwTrees 0x9001 leafHi
    let r := translateStage2AccessD128WithHwUpdate .g4k 0x30000 t0 vtcrHa
      0x5000 .read .kernel cfg d128HwWalk
    d128HwPa? r.1 = some 0x9000 ∧
    r.2.read64 0x34050 = 0x9401 ∧
    r.2.read64 0x34058 = leafHi := by
  native_decide

theorem d128_stage2_hafdbs_dirty_update_and_fault :
    let vtcrHd := vtcrEl2D128Bit ||| 0x50010 ||| vtcrEl2HaBit ||| vtcrEl2HdBit
    let vtcrNoHd := vtcrEl2D128Bit ||| 0x50010 ||| vtcrEl2HaBit
    let cfgHd := S2PermConfig.make true vtcrHd 0xC 0
    let cfgNoHd := S2PermConfig.make true vtcrNoHd 0xC 0
    let cfgRo := S2PermConfig.make true vtcrHd 0x8 0
    let tClean := d128HwTrees 0x9001 0
    let tDirty := d128HwTrees 0x9481 0
    let rRead := translateStage2AccessD128WithHwUpdate .g4k 0x30000 tClean
      vtcrHd 0x5000 .read .kernel cfgHd d128HwWalk
    let rWrite := translateStage2AccessD128WithHwUpdate .g4k 0x30000 tClean
      vtcrHd 0x5000 .write .kernel cfgHd d128HwWalk
    let rWriteNoHd := translateStage2AccessD128WithHwUpdate .g4k 0x30000 tClean
      vtcrNoHd 0x5000 .write .kernel cfgNoHd d128HwWalk
    let rWriteDirtyNoHd := translateStage2AccessD128WithHwUpdate .g4k 0x30000
      tDirty vtcrNoHd 0x5000 .write .kernel cfgNoHd d128HwWalk
    let rWriteRo := translateStage2AccessD128WithHwUpdate .g4k 0x30000 tDirty
      vtcrHd 0x5000 .write .kernel cfgRo d128HwWalk
    d128HwPa? rRead.1 = some 0x9000 ∧
    rRead.2.read64 0x34050 = 0x9401 ∧
    d128HwPa? rWrite.1 = some 0x9000 ∧
    rWrite.2.read64 0x34050 = 0x9481 ∧
    rWriteNoHd.1 = .fault (.permissionAt 3) ∧
    rWriteNoHd.2.read64 0x34050 = 0x9401 ∧
    d128HwPa? rWriteDirtyNoHd.1 = some 0x9000 ∧
    rWriteDirtyNoHd.2.read64 0x34050 = 0x9481 ∧
    rWriteRo.1 = .fault (.permissionAt 3) ∧
    rWriteRo.2.read64 0x34050 = 0x9481 := by
  native_decide

def d128HwGuestVirt (leafLo : UInt64) (s2pir : UInt64) : VirtMachineState :=
  let mem := (d128HwTrees leafLo 0).write32 0x9000
    (encode (.movz (x 1) 0x2468 0))
  { host :=
      { cpu := { pc := 0x5000, sp := 0x7FFF_F000, mem := mem }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 scrEl3 := scrPienBit
                 fgt2 := { s1pie := { s2pirEl2 := s2pir } } } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcrEl2D128Bit ||| 0x50010 ||| vtcrEl2HaBit,
             inGuest := true }
    vgic := {}
    vtimer := {}
    guestFetchTranslate := true }

theorem d128_hafdbs_guest_fetch_and_writeback :
    let v0 := d128HwGuestVirt 0x9001 0xF
    let v1 :=
      match vstep v0 with
      | .running v => v
      | _ => {}
    v1.host.sys.currentEl = .el1 ∧
    v1.el2.inGuest = true ∧
    v1.host.cpu.pc = 0x5004 ∧
    v1.host.cpu.getReg (x 1) = 0x2468 ∧
    v1.host.cpu.fetchedInstr = none ∧
    v1.host.cpu.mem.read64 0x34050 = 0x9401 ∧
    v1.host.cpu.mem.read64 0x34058 = 0 := by
  native_decide

theorem d128_hafdbs_guest_fetch_permission_abort :
    let v0 := d128HwGuestVirt 0x9001 0x8
    let v1 :=
      match vstep v0 with
      | .running v => v
      | _ => {}
    v1.host.sys.currentEl = .el2 ∧
    v1.host.cpu.pc = 0x800400 ∧
    v1.el2.inGuest = false ∧
    v1.el2.elrEl2 = 0x5000 ∧
    v1.el2.farEl2 = 0x5000 ∧
    v1.el2.esrEl2 = 0x8000000F ∧
    v1.host.cpu.mem.read64 0x34050 = 0x9401 ∧
    v1.host.cpu.getReg (x 1) = 0 := by
  native_decide
