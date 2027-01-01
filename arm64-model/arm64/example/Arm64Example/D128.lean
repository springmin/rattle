-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 1600000

/-! FEAT_D128 / VMSAv9-128: 128-bit translation table descriptors,
    TCR2_EL1/EL2.D128, TCR_EL3.D128, VTCR_EL2.D128, TTBR SKL/DisCH model
    controls, level -2 and -1 walk geometry and FSC encodings, 4K/16K/64K page and
    block translations, forced PIE/S2PIE permissions, TLB rechecks and cache
    invalidation, system-register integration, and guest D128 stage-2 walks. -/

/-- Pack the D128 high descriptor word fields: SKL[110:109], PI index
    [118:115], and PO index [124:121]. -/
def d128HiBits (skl piIdx poIdx : Nat := 0) : UInt64 :=
  (UInt64.ofNat (skl &&& 3) <<< 45) |||
  (UInt64.ofNat (piIdx &&& 0xF) <<< 51) |||
  (UInt64.ofNat (poIdx &&& 0xF) <<< 57)

def d128GuardBit : UInt64 := (1 : UInt64) <<< 49

def writeDesc128 (mem : Memory) (addr lo hi : UInt64) : Memory :=
  (mem.write64 addr lo).write64 (addr + 8) hi

def d128LeafLo (pa : UInt64) : UInt64 :=
  (pa &&& 0x00FFFFFFFFFFFFFF) ||| 0x401

/-- 4 KiB D128 tables for VA 0x1000 -> leaf PA (IA48, start level -1). -/
def d128Tree4k (leafHi : UInt64) (leafPa : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := writeDesc128 mem 0x10000 0x11001 0
  let mem := writeDesc128 mem 0x11000 0x12001 0
  let mem := writeDesc128 mem 0x12000 0x13001 0
  let mem := writeDesc128 mem 0x13000 0x14001 0
  writeDesc128 mem (0x14000 + 16) (d128LeafLo leafPa) leafHi

/-- 4 KiB D128 tables for a 56-bit IA starting at level -2; VA has bit 52 set. -/
def d128Tree4k56 (leafHi : UInt64) (leafPa : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := writeDesc128 mem (0x10000 + 16) 0x20001 0
  let mem := writeDesc128 mem 0x20000 0x30001 0
  let mem := writeDesc128 mem 0x30000 0x40001 0
  let mem := writeDesc128 mem 0x40000 0x50001 0
  let mem := writeDesc128 mem 0x50000 0x60001 0
  writeDesc128 mem (0x60000 + 16) (d128LeafLo leafPa) leafHi

def d128Pa? (g : TranslationGranule) (ttbr : UInt64) (mem : Memory)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (cfg : S1PermConfig) (w : D128WalkConfig) : Option UInt64 :=
  match translateAccessD128 g ttbr mem va access priv false false false cfg w with
  | .ok pa _ => some pa
  | .fault _ => none

def d128Fault? (g : TranslationGranule) (ttbr : UInt64) (mem : Memory)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (cfg : S1PermConfig) (w : D128WalkConfig) : Option TranslationFault :=
  match translateAccessD128 g ttbr mem va access priv false false false cfg w with
  | .ok _ _ => none
  | .fault f => some f

def d128Guarded? (g : TranslationGranule) (ttbr : UInt64) (mem : Memory)
    (va : UInt64) (cfg : S1PermConfig) (w : D128WalkConfig) : Bool :=
  match translateAccessD128 g ttbr mem va .read .kernel false false false cfg w with
  | .ok _ attrs => isGuardedAttrs attrs
  | .fault _ => false

abbrev d128NibbleAt (perm idx : Nat) : UInt64 :=
  (UInt64.ofNat (perm &&& 0xF)) <<< UInt64.ofNat (4 * idx)

def d128CfgRW : S1PermConfig := { pir := 0xC, pire0 := 0xC }

def d128Walk48 : D128WalkConfig :=
  { startLevel := -1, disch := false, iaBits := 48, paBits := 48 }

theorem d128_constants_and_geometry :
    tcr2D128Bit = 0x20 ∧
    tcr2DisCH0Bit = 0x4000 ∧
    tcr2DisCH1Bit = 0x8000 ∧
    tcr2WritableMask = 0xC83F ∧
    tcr3D128Bit = (1 : UInt64) <<< 38 ∧
    tcr3DisCH0Bit = (1 : UInt64) <<< 43 ∧
    vtcrEl2D128Bit = (1 : UInt64) <<< 38 ∧
    scrD128enBit = (1 : UInt64) <<< 47 ∧
    d128StartLevel .g4k 48 0 = -1 ∧
    d128StartLevel .g4k 56 0 = -2 ∧
    d128StartLevel .g4k 48 2 = 1 ∧
    d128StartLevel .g16k 48 0 = 0 ∧
    d128StartLevel .g64k 48 0 = 1 ∧
    d128TranslationSize .g4k (-2) = 52 ∧
    d128TranslationSize .g4k 3 = 12 ∧
    d128TranslationSize .g16k 3 = 14 ∧
    d128TranslationSize .g64k 3 = 16 ∧
    decodeTcrGranule 0 = some .g4k ∧
    decodeTcrGranule ((1 : UInt64) <<< 14) = some .g16k ∧
    decodeTcrGranule ((2 : UInt64) <<< 14) = some .g64k ∧
    decodeTcrGranule ((3 : UInt64) <<< 14) = none ∧
    paBitsFromPs 5 = 48 ∧ paBitsFromPs 7 = 56 ∧
    ttbrPrimarySkl (ttbrSklBits 2) = 2 ∧
    ttbrSklMask = 0x6 ∧
    (0x0000000000111100 : UInt64) |||
      ((1 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 36) |||
      ((1 : UInt64) <<< 24) ||| ((1 : UInt64) <<< 28) =
      0x0000001111111100 := by
  decide +kernel

theorem d128_4k_page_and_offset :
    d128Pa? .g4k 0x10000 (d128Tree4k 0 0x8000) 0x1000 .read .kernel
      d128CfgRW d128Walk48 = some 0x8000 ∧
    d128Pa? .g4k 0x10000 (d128Tree4k 0 0x8000) 0x1123 .read .kernel
      d128CfgRW d128Walk48 = some 0x8123 ∧
    d128Pa? .g4k 0x10000 (d128Tree4k 0 0x8000) 0x8000 .read .kernel
      d128CfgRW d128Walk48 = none := by
  decide +kernel

theorem d128_4k_level_minus2_high_oa :
    let w : D128WalkConfig :=
      { startLevel := d128StartLevel .g4k 56 0, iaBits := 56, paBits := 56 }
    let pa : UInt64 := ((0xAB : UInt64) <<< 48) ||| 0x8000
    let va : UInt64 := ((1 : UInt64) <<< 52) ||| 0x1123
    d128Pa? .g4k 0x10000 (d128Tree4k56 (d128HiBits 0 0 0) pa) 0x1123
      .read .kernel d128CfgRW w = none ∧
    d128Pa? .g4k 0x10000 (d128Tree4k56 (d128HiBits 0 0 0) pa) va
      .read .kernel d128CfgRW w = some (pa ||| 0x123) := by
  native_decide

theorem d128_level_minus2_minus1_faults_and_fsc :
    dataAbortEsr (.translationAt (-2)) = 0x9000002A ∧
    dataAbortEsr (.translationAt (-1)) = 0x9000002B ∧
    dataAbortEsr (.addressSizeAt (-2)) = 0x9000002C ∧
    dataAbortEsr (.addressSizeAt (-1)) = 0x90000029 ∧
    dataAbortEsr (.accessFlagAt 3) = 0x9000000B ∧
    dataAbortEsr (.permissionAt 3) = 0x9000000F := by
  decide +kernel

theorem d128_level_minus2_minus1_walk_faults :
    let w56 : D128WalkConfig :=
      { startLevel := -2, iaBits := 56, paBits := 56 }
    let va : UInt64 := (1 : UInt64) <<< 52
    d128Fault? .g4k 0x10000 Memory.zero va .read .kernel d128CfgRW w56 =
      some (.translationAt (-2)) ∧
    let memMinus1 : Memory :=
      writeDesc128 Memory.zero (0x10000 + 16) 0x20001 0
    d128Fault? .g4k 0x10000 memMinus1 va .read .kernel d128CfgRW w56 =
      some (.translationAt (-1)) ∧
    let w48 : D128WalkConfig :=
      { startLevel := -2, iaBits := 56, paBits := 48 }
    let memRange : Memory :=
      writeDesc128 Memory.zero (0x10000 + 16)
        (((0xAB : UInt64) <<< 48) ||| 0x20001) 0
    d128Fault? .g4k 0x10000 memRange va .read .kernel d128CfgRW w48 =
      some (.addressSizeAt (-2)) := by
  native_decide

theorem d128_skl_table_skip_and_offset :
    let w : D128WalkConfig := d128Walk48
    let mem := Memory.zero
    let mem := writeDesc128 mem 0x10000 0x100001 ((1 : UInt64) <<< 45)
    let mem := writeDesc128 mem (0x100000 + 16) 0x110001 0
    let mem := writeDesc128 mem 0x110000 0x120001 0
    let mem := writeDesc128 mem (0x120000 + 16) (d128LeafLo 0x9000) 0
    let va : UInt64 := ((1 : UInt64) <<< 28) ||| 0x1123
    d128Pa? .g4k 0x10000 mem va .read .kernel d128CfgRW w = some 0x9123 ∧
    -- 16 KiB/64 KiB descriptors reject SKL == 3.
    let badHi : UInt64 := d128HiBits 3 0 0
    let mem16 := writeDesc128 Memory.zero 0x40000 0x44001 badHi
    let w16 : D128WalkConfig :=
      { startLevel := d128StartLevel .g16k 48 0, iaBits := 48, paBits := 48 }
    d128Fault? .g16k 0x40000 mem16 0x4000 .read .kernel d128CfgRW w16 =
      some (.translationAt 0) := by
  native_decide

theorem d128_16k_page_and_block :
    let cfg := d128CfgRW
    let w : D128WalkConfig :=
      { startLevel := d128StartLevel .g16k 48 0, iaBits := 48, paBits := 48 }
    let memPage := Memory.zero
    let memPage := writeDesc128 memPage 0x40000 0x44001 0
    let memPage := writeDesc128 memPage 0x44000 0x48001 0
    let memPage := writeDesc128 memPage 0x48000 0x4C001 0
    let memPage := writeDesc128 memPage 0x4C010 (d128LeafLo 0x8000) 0
    let memBlock := Memory.zero
    let memBlock := writeDesc128 memBlock 0x40000 0x44001 0
    let memBlock := writeDesc128 memBlock 0x44000 0x48001 0
    let memBlock := writeDesc128 memBlock 0x48000 (d128LeafLo 0x1000000)
      (d128HiBits 1 0 0)
    d128Pa? .g16k 0x40000 memPage 0x4000 .read .kernel cfg w = some 0x8000 ∧
    d128Pa? .g16k 0x40000 memBlock 0x4123 .read .kernel cfg w =
      some 0x1004123 := by
  native_decide

theorem d128_64k_page_and_block :
    let cfg := d128CfgRW
    let w : D128WalkConfig :=
      { startLevel := d128StartLevel .g64k 48 0, iaBits := 48, paBits := 48 }
    let memPage := Memory.zero
    let memPage := writeDesc128 memPage 0x100000 0x110001 0
    let memPage := writeDesc128 memPage 0x110000 0x120001 0
    let memPage := writeDesc128 memPage 0x120010 (d128LeafLo 0x20000) 0
    let memBlock := Memory.zero
    let memBlock := writeDesc128 memBlock 0x100000 0x110001 0
    let memBlock := writeDesc128 memBlock 0x110000 (d128LeafLo 0x10000000)
      (d128HiBits 1 0 0)
    d128Pa? .g64k 0x100000 memPage 0x10000 .read .kernel cfg w =
      some 0x20000 ∧
    d128Pa? .g64k 0x100000 memBlock 0x10000 .read .kernel cfg w =
      some 0x10010000 := by
  native_decide

theorem d128_forced_pie_permissions_and_guarded :
    let leafPi10 := d128HiBits 0 10 0
    let cfgIdx10 : S1PermConfig :=
      { pir := d128NibbleAt 0xC 10, pire0 := d128NibbleAt 0xC 10 }
    let cfgWrong : S1PermConfig :=
      { pir := d128NibbleAt 0xC 0, pire0 := d128NibbleAt 0xC 0 }
    d128Pa? .g4k 0x10000 (d128Tree4k leafPi10 0x8000) 0x1000 .read .kernel
      cfgIdx10 d128Walk48 = some 0x8000 ∧
    d128Pa? .g4k 0x10000 (d128Tree4k leafPi10 0x8000) 0x1000 .write .kernel
      cfgIdx10 d128Walk48 = some 0x8000 ∧
    d128Fault? .g4k 0x10000 (d128Tree4k leafPi10 0x8000) 0x1000 .execute .kernel
      cfgIdx10 d128Walk48 = some (.permissionAt 3) ∧
    d128Fault? .g4k 0x10000 (d128Tree4k leafPi10 0x8000) 0x1000 .read .kernel
      cfgWrong d128Walk48 = some (.permissionAt 3) ∧
    -- Guarded-page bit descriptor[113] maps into the model guarded attr bit.
    d128Guarded? .g4k 0x10000 (d128Tree4k d128GuardBit 0x8000) 0x1000
      d128CfgRW d128Walk48 = true ∧
    let leafPo12 := d128HiBits 0 0 12
    let cfgPoe : S1PermConfig :=
      { pir := d128NibbleAt 0x5 0, poePriv := true, porPriv := d128NibbleAt 1 12 }
    d128Pa? .g4k 0x10000 (d128Tree4k leafPo12 0x8000) 0x1000 .read .kernel
      cfgPoe d128Walk48 = some 0x8000 ∧
    d128Fault? .g4k 0x10000 (d128Tree4k leafPo12 0x8000) 0x1000 .write .kernel
      cfgPoe d128Walk48 = some (.permissionAt 3) := by
  native_decide

theorem d128_leaf_faults_and_large_pa :
    let cfgZero : S1PermConfig := {}
    let memNoAf := writeDesc128 (d128Tree4k 0 0x8000) (0x14000 + 16) 0x8001 0
    let memHigh := d128Tree4k 0 (((0xAB : UInt64) <<< 48) ||| 0x8000)
    d128Fault? .g4k 0x10000 memNoAf 0x1000 .read .kernel d128CfgRW d128Walk48 =
      some (.accessFlagAt 3) ∧
    d128Fault? .g4k 0x10000 (d128Tree4k 0 0x8000) 0x1000 .read .kernel
      cfgZero d128Walk48 = some (.permissionAt 3) ∧
    d128Fault? .g4k 0x10000 memHigh 0x1000 .read .kernel d128CfgRW d128Walk48 =
      some (.addressSizeAt 3) ∧
    let w56 : D128WalkConfig :=
      { startLevel := -1, iaBits := 48, paBits := 56 }
    d128Pa? .g4k 0x10000 memHigh 0x1000 .read .kernel d128CfgRW w56 =
      some 0x00AB000000008000 := by
  native_decide

theorem d128_sysreg_controls_and_tlb_invalidation :
    let tlbi := (({} : TlbState).insert 0x1000 0x8000 0x403)
    let m1 :=
      { cpu := { pc := 0x2000 }
        tlb := tlbi
        sys := { currentEl := .el1, scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit } }
    let w1 := writeSysReg m1 .tcr2El1 0xFFFFFFFFFFFFFFFF
    let m12 :=
      { cpu := { pc := 0x2000 }
        tlb := tlbi
        sys := { currentEl := .el2, scrEl3 := scrTcr2enBit,
                 hcrxEl2 := hcrxTcr2enBit } }
    let w2 := writeSysReg m12 .tcr2El2 0xFFFFFFFFFFFFFFFF
    let m3 :=
      { cpu := { pc := 0x2000 }, tlb := tlbi,
        sys := { currentEl := .el3 } }
    let w3 := writeSysReg m3 .tcrEl3 (tcr3D128Bit ||| tcr3DisCH0Bit)
    let m4 :=
      { cpu := { pc := 0x2000 }, tlb := tlbi,
        sys := { currentEl := .el2 } }
    let w4 := writeSysReg m4 .vtcrEl2 (vtcrEl2D128Bit ||| 0x50010)
    let w5 := writeSysReg m4 .ttbr0El2 0x30000
    let w6 := writeSysReg m3 .ttbr0El3 0x40000
    let w7 := writeSysReg m12 .tcrEl2 0x50010
    readSysReg w1 .tcr2El1 = 0xC83E ∧ w1.tlb.entries.length = 0 ∧
    readSysReg w2 .tcr2El2 = 0xF83E ∧ w2.tlb.entries.length = 0 ∧
    readSysReg w3 .tcrEl3 = (tcr3D128Bit ||| tcr3DisCH0Bit ||| tcr3PieBit) ∧
    w3.tlb.entries.length = 0 ∧
    readSysReg w4 .vtcrEl2 = (vtcrEl2D128Bit ||| 0x50010) ∧
    w4.tlb.entries.length = 0 ∧
    w5.tlb.entries.length = 0 ∧ w6.tlb.entries.length = 0 ∧
    w7.tlb.entries.length = 0 := by
  native_decide

theorem d128_enabled_predicate :
    let base : SystemRegs :=
      { currentEl := .el1, scrEl3 := scrTcr2enBit ||| scrHxenBit,
        hcrxEl2 := hcrxTcr2enBit }
    isD128EnabledAt { sys := base } .el1 = false ∧
    isD128EnabledAt
      { sys := { base with fgt2 := { s1pie := { tcr2El1 := tcr2D128Bit } } } }
      .el1 = true ∧
    isD128EnabledAt
      { sys := { base with
          scrEl3 := scrHxenBit
          fgt2 := { s1pie := { tcr2El1 := tcr2D128Bit } } } } .el1 = false ∧
    isD128EnabledAt
      { sys := { base with
          hcrxEl2 := 0
          fgt2 := { s1pie := { tcr2El1 := tcr2D128Bit } } } } .el1 = false ∧
    isD128EnabledAt
      { sys := { base with currentEl := .el3, tcrEl3 := tcr3D128Bit } } .el3 = true ∧
    isD128EnabledAt
      { sys := { base with
          currentEl := .el2
          hcrEl2 := hcrE2hBit
          fgt2 := { s1pie := { tcr2El2 := tcr2D128Bit } } } } .el2 = true ∧
    isD128EnabledAt
      { sys := { base with
          currentEl := .el2
          hcrEl2 := 0
          fgt2 := { s1pie := { tcr2El2 := tcr2D128Bit } } } } .el2 = false ∧
    isD128EnabledAt
      { sys := { base with
          currentEl := .el0
          hcrEl2 := hcrE2hBit ||| hcrTgeBit
          fgt2 := { s1pie := { tcr2El2 := tcr2D128Bit } } } } .el0 = true := by
  decide +kernel

def d128SysStateEl1 (leafHi : UInt64) (tcr2El1 : UInt64) : MachineState :=
  { cpu := { pc := 0x400000, mem := d128Tree4k leafHi 0x8000 }
    sys := { currentEl := .el1
             pstate := { el := .el1, spSel := true, i := true }
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x10000
             tcrEl1 := 0x50010
             scrEl3 := scrTcr2enBit ||| scrHxenBit ||| scrPienBit
             hcrxEl2 := hcrxTcr2enBit
             fgt2 := { s1pie :=
               { tcr2El1 := tcr2El1, pirEl1 := 0xC, pire0El1 := 0xC } } } }

def d128SystemStage1Scenario : Bool :=
  let m0 := d128SysStateEl1 0 tcr2D128Bit
  let r1 : Bool :=
    match translateStage1For m0 0x1000 .read .kernel with
    | .ok pa _ => pa == 0x8000
    | .fault _ => false
  let r2 : Bool :=
    match translateStage1For m0 0x1000 .execute .kernel with
    | .ok _ _ => false
    | .fault f => f == .permissionAt 3
  let m2 : MachineState :=
    { m0 with
      sys := { m0.sys with
        currentEl := .el2
        hcrEl2 := hcrE2hBit
        tcrEl2 := 0x50010
        ttbr0El2 := 0x10000
        scrEl3 := scrTcr2enBit ||| scrPienBit
        fgt2 := { m0.sys.fgt2 with
          s1pie := { tcr2El2 := tcr2D128Bit, pirEl2 := 0xC } } } }
  let r3 : Bool :=
    match translateStage1For m2 0x1000 .read .kernel with
    | .ok pa _ => pa == 0x8000
    | .fault _ => false
  let m3 : MachineState :=
    { m0 with
      sys := { m0.sys with
        currentEl := .el3
        tcrEl3 := tcr3D128Bit ||| 0x50010
        ttbr0El3 := 0x10000
        fgt2 := { m0.sys.fgt2 with s1pie := { pirEl3 := 0xC } } } }
  let r4 : Bool :=
    match translateStage1For m3 0x1000 .read .kernel with
    | .ok pa _ => pa == 0x8000
    | .fault _ => false
  r1 && r2 && r3 && r4

theorem d128_system_stage1_forced_pie :
    d128SystemStage1Scenario = true := by
  native_decide

def d128Load64Value (m : MachineState) (va : UInt64) : UInt64 :=
  match mmuLoad64Cached m va with
  | .ok v _ => v
  | .fault _ _ => 0

def d128TlbLenAfterLoad (m : MachineState) (va : UInt64) : Nat :=
  match mmuLoad64Cached m va with
  | .ok _ m' => m'.tlb.entries.length
  | .fault _ _ => 0

def d128SystemTlbScenario : Bool :=
  let base := d128SysStateEl1 0 tcr2D128Bit
  let m0 :=
    { base with
      cpu := { base.cpu with
        mem := (d128Tree4k 0 0x8000).write64 0x8000 0x1122334455667788 } }
  let mLoad : MachineState :=
    match mmuLoad64Cached m0 0x1000 with
    | .ok _ m1 => m1
    | .fault _ _ => {}
  let mRevoke : MachineState :=
    { mLoad with
      cpu := { mLoad.cpu with pc := 0x400004 }
      sys := { mLoad.sys with
        fgt2 := { mLoad.sys.fgt2 with
          s1pie := { mLoad.sys.fgt2.s1pie with pirEl1 := 0x1 } } } }
  let storeOk : Bool :=
    match mmuStore64Cached mRevoke 0x1000 0xDEADBEEF with
    | .fault mF f =>
        f == .permission && mF.sys.esrEl1 == (0x9000000F : UInt32) &&
          mF.cpu.mem.read64 0x8000 == 0x1122334455667788
    | .ok _ _ => false
  let mTcr := writeSysReg m0 .tcr2El1 (tcr2D128Bit ||| tcr2PieBit)
  d128Load64Value m0 0x1000 == 0x1122334455667788 &&
    d128TlbLenAfterLoad m0 0x1000 == 1 &&
    mLoad.tlb.entries.length == 1 &&
    storeOk && mTcr.tlb.entries.length == 0

theorem d128_system_tlb_recheck_and_invalidation :
    d128SystemTlbScenario = true := by
  native_decide

/-- D128 4 KiB stage-2 table mapping IPA 0x5000 -> PA 0x9000. -/
def d128S2Tree4k (leafHi : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := writeDesc128 mem 0x30000 0x31001 0
  let mem := writeDesc128 mem 0x31000 0x32001 0
  let mem := writeDesc128 mem 0x32000 0x33001 0
  let mem := writeDesc128 mem 0x33000 0x34001 0
  writeDesc128 mem (0x34000 + 0x50) (d128LeafLo 0x9000) leafHi

def d128GuestStage2Virt (leafHi : UInt64) (s : S1PieRegs) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, mem := d128S2Tree4k leafHi }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 0, scrEl3 := scrPienBit
                 fgt2 := { s1pie := s } } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcrEl2D128Bit ||| 0x50010, inGuest := true }
    vgic := {}
    vtimer := {} }

def d128GuestStage2Ok (v : VirtMachineState) (va : UInt64)
    (access : AccessType) : Option UInt64 :=
  match v.guestTranslatePriv va access .kernel with
  | .ok pa _ => some pa
  | _ => none

def d128GuestStage2WriteFaultOk (v : VirtMachineState) (va : UInt64) : Bool :=
  match v.guestTranslatePriv va .write .kernel with
  | .fault2 v' f =>
      f == .permissionAt 3 && v'.el2.inGuest == false &&
        v'.el2.farEl2 == va && v'.el2.esrEl2 == (0x9000000F : UInt32)
  | _ => false

theorem d128_guest_stage2_only :
    let sRW : S1PieRegs := { s2pirEl2 := d128NibbleAt 0xC 0 }
    let vOK := d128GuestStage2Virt 0 sRW
    let sR : S1PieRegs := { s2pirEl2 := d128NibbleAt 0x1 0 }
    let vRO := d128GuestStage2Virt 0 sR
    d128GuestStage2Ok vOK 0x5000 .read = some 0x9000 ∧
    d128GuestStage2Ok vOK 0x5000 .write = some 0x9000 ∧
    d128GuestStage2WriteFaultOk vRO 0x5000 = true := by
  native_decide

/-- Combined D128 stage-1 (VA 0x1000 -> IPA 0x5000) and D128 stage-2
    (IPA 0x5000 -> PA 0x9000) memory. -/
def d128CombinedMem (stage1LeafHi : UInt64) : Memory :=
  let mem := d128Tree4k stage1LeafHi 0x5000
  let mem := writeDesc128 mem 0x30000 0x31001 0
  let mem := writeDesc128 mem 0x31000 0x32001 0
  let mem := writeDesc128 mem 0x32000 0x33001 0
  let mem := writeDesc128 mem 0x33000 0x34001 0
  writeDesc128 mem (0x34000 + 0x50) (d128LeafLo 0x9000) 0

def d128CombinedVirt (stage1LeafHi : UInt64) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, mem := d128CombinedMem stage1LeafHi }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 1, ttbr0El1 := 0x10000, tcrEl1 := 0x50010
                 scrEl3 := scrPienBit ||| scrTcr2enBit ||| scrHxenBit
                 hcrxEl2 := hcrxTcr2enBit
                 fgt2 := { s1pie :=
                   { tcr2El1 := tcr2D128Bit, pirEl1 := 0xC,
                     s2pirEl2 := 0xC } } } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcrEl2D128Bit ||| 0x50010, inGuest := true }
    vgic := {}
    vtimer := {} }

def d128CombinedScenario : Bool :=
  let v := d128CombinedVirt 0
  let r1 : Bool :=
    match v.guestTranslatePriv 0x1000 .read .kernel with
    | .ok pa v' => pa == 0x9000 && v'.vstlb.entries.length == 1
    | _ => false
  r1

theorem d128_guest_stage1_stage2_combined :
    d128CombinedScenario = true := by
  native_decide

def d128GuestTlbRecheckScenario : Bool :=
  let v0 := d128GuestStage2Virt 0 { s2pirEl2 := d128NibbleAt 0xC 0 }
  match v0.guestTranslatePriv 0x5000 .read .kernel with
  | .ok _ v1 =>
      let vRevoke :=
        { v1 with
          host := { v1.host with
            sys := { v1.host.sys with
              fgt2 := { v1.host.sys.fgt2 with
                s1pie := { v1.host.sys.fgt2.s1pie with s2pirEl2 := 0x1 } } } } }
      match vRevoke.guestTranslatePriv 0x5000 .write .kernel with
      | .fault2 v' f =>
          f == .permission && v'.el2.inGuest == false &&
            v'.el2.farEl2 == 0x5000 &&
            v'.el2.esrEl2 == (0x9000000F : UInt32) &&
            v1.vstlb.entries.length == 1
      | _ => false
  | _ => false

theorem d128_guest_stage2_tlb_recheck :
    d128GuestTlbRecheckScenario = true := by
  native_decide

def d128SystemGuardScenario : Bool :=
  let base := d128SysStateEl1 d128GuardBit tcr2D128Bit
  let m :=
    { base with
      sys := { base.sys with
        fgt2 := { base.sys.fgt2 with
          s1pie := { base.sys.fgt2.s1pie with pirEl1 := 0x7, pire0El1 := 0x8 } } } }
  guardedPageAt m 0x1000 &&
    match translateStage1For m 0x1000 .read .kernel with
    | .ok _ attrs => isGuardedAttrs attrs
    | .fault _ => false

theorem d128_system_guarded_page :
    d128SystemGuardScenario = true := by
  native_decide

theorem d128_contiguous_bit_and_disch :
    d128ContiguousHiBit = (1 : UInt64) <<< 47 ∧
    d128DischHiBit = (1 : UInt64) <<< 48 ∧
    d128ContiguousSize .g4k 1 = 2 ∧
    d128ContiguousSize .g4k 3 = 4 ∧
    d128ContiguousSize .g16k 1 = 2 ∧
    d128ContiguousSize .g16k 2 = 4 ∧
    d128ContiguousSize .g16k 3 = 6 ∧
    d128ContiguousSize .g64k 2 = 6 ∧
    d128ContiguousSize .g64k 3 = 4 ∧
    d128ContiguousBit .g4k 0 false d128ContiguousHiBit = false ∧
    d128ContiguousBit .g64k 1 false d128ContiguousHiBit = false ∧
    let cfg := d128CfgRW
    let memPage := d128Tree4k d128ContiguousHiBit 0x80000
    d128Pa? .g4k 0x10000 memPage 0x1234 .read .kernel cfg d128Walk48 =
      some 0x81234 ∧
    -- DisCH0 suppresses contiguous on a leaf in the start table.
    let wStartLeaf : D128WalkConfig :=
      { startLevel := 2, disch := false, iaBits := 28, paBits := 48 }
    let wStartLeafDisch : D128WalkConfig := { wStartLeaf with disch := true }
    let memStartLeaf := writeDesc128 Memory.zero (0x10000 + 16)
      (d128LeafLo 0x1000000) (d128HiBits 1 0 0 ||| d128ContiguousHiBit)
    d128Pa? .g4k 0x10000 memStartLeaf 0x101234 .read .kernel cfg wStartLeaf =
      some 0x1101234 ∧
    d128Pa? .g4k 0x10000 memStartLeaf 0x101234 .read .kernel cfg
      wStartLeafDisch = some 0x1001234 ∧
    let memDisch := Memory.zero
    let memDisch := writeDesc128 memDisch 0x10000 0x11001 d128DischHiBit
    let memDisch := writeDesc128 memDisch 0x11000 0x12001 d128DischHiBit
    let memDisch := writeDesc128 memDisch 0x12000 0x13001 d128DischHiBit
    let memDisch := writeDesc128 memDisch 0x13000 0x14001 d128DischHiBit
    let memDisch := writeDesc128 memDisch (0x14000 + 16)
      (d128LeafLo 0x80000) d128ContiguousHiBit
    d128Pa? .g4k 0x10000 memDisch 0x1234 .read .kernel cfg d128Walk48 =
      some 0x80234 ∧
    let memBlock := Memory.zero
    let memBlock := writeDesc128 memBlock 0x10000 0x11001 0
    let memBlock := writeDesc128 memBlock 0x11000 0x12001 0
    let memBlock := writeDesc128 memBlock 0x12000 0x13001 0
    let memBlock := writeDesc128 memBlock (0x13000 + 16)
      (d128LeafLo 0x1000000) (d128HiBits 1 0 0 ||| d128ContiguousHiBit)
    d128Pa? .g4k 0x10000 memBlock 0x101234 .read .kernel cfg d128Walk48 =
      some 0x1101234 := by
  native_decide
