-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State

namespace Arm64

/-- Translation granule configured in TCR_EL1. -/
inductive TranslationGranule where
  | g4k | g16k | g64k
deriving DecidableEq, Repr, Inhabited

inductive TranslationFault where
  | invalidDescriptor
  | accessFlag
  | permission
  | addressSize
  | externalAbort
  | tagCheck
  | alignment
  /-- VMSAv9-128 faults carrying the lookup level, including levels -2 and -1
      whose long-descriptor FSC encodings are distinct from levels 0..3. -/
  | translationAt (level : Int)
  | addressSizeAt (level : Int)
  | accessFlagAt (level : Int)
  | permissionAt (level : Int)
deriving DecidableEq, Repr, Inhabited

inductive AccessType where
  | read | write | execute
  | gcsRead | gcsWrite
deriving DecidableEq, Repr, Inhabited

inductive AccessPrivilege where
  | user | kernel
deriving DecidableEq, Repr, Inhabited

inductive TranslationResult where
  | ok (pa : UInt64) (attrs : UInt64)
  | fault (f : TranslationFault)
deriving DecidableEq, Repr, Inhabited

structure MemAttributes where
  attrIndx : UInt64
  shareability : UInt64
  accessFlag : Bool
  privilegedRW : Bool
  userAccessible : Bool
  writable : Bool
  pxn : Bool
  uxn : Bool
  /-- Model extension for FEAT_GCS stage-1 GCS permission. The reference
      architecture derives this from FEAT_S1PIE indirect permissions; this
      model uses leaf descriptor bit [55] as the single GCS read/write
      permission bit (0 denies, 1 permits). -/
  gcsAccessible : Bool
deriving DecidableEq, Repr, Inhabited

def u64Bits (v : UInt64) (lo len : Nat) : UInt64 :=
  (v >>> UInt64.ofNat lo) &&& (((1 : UInt64) <<< UInt64.ofNat len) - 1)

/-- Granule geometry: (offset bits, index bits, level shift list from root to page). -/
def granuleGeometry : TranslationGranule → Nat × Nat × List Nat
  | .g4k => (12, 9, [39, 30, 21, 12])
  | .g16k => (14, 11, [47, 36, 25, 14])
  | .g64k => (16, 13, [42, 29, 16])

/-- FEAT_LPA2 DS field bit positions and descriptor address packing. -/
def tcrDsBit : UInt64 := (1 : UInt64) <<< 59
def tcrEl2DsBit : UInt64 := (1 : UInt64) <<< 32
def vtcrEl2DsBit : UInt64 := (1 : UInt64) <<< 32
def lpa2DsMinT0sz : Nat := 12
def lpa2DsDescHighShift : Nat := 42
def lpa2DsDescHighMask : UInt64 := 0x300
def lpa2DsDesc49Mask : UInt64 := 0x0003000000000000

private def outputAddrMask (shift : Nat) : UInt64 :=
  (0x0000FFFFFFFFFFFF : UInt64) &&&
    ~~~(((1 : UInt64) <<< UInt64.ofNat shift) - 1)

private def descTableAddr (d : UInt64) (offsetBits : Nat) : UInt64 :=
  d &&& outputAddrMask offsetBits

private def descValid (d : UInt64) : Bool := (d &&& 1) != 0

private def descIsTable (d : UInt64) : Bool := (d &&& 2) != 0

private def descAccessFlag (d : UInt64) : Bool := (d &&& ((1 : UInt64) <<< 10)) != 0

private def tableIndex (va : UInt64) (indexBits shift : Nat) : UInt64 :=
  u64Bits va shift indexBits

private def readDescriptor (mem : Memory) (table : UInt64) (index : UInt64) : UInt64 :=
  mem.read64 (table + index * 8)

private def leafAttrs (d : UInt64) : UInt64 := d &&& 0xFFFC000000000FFF

/-- FEAT_BTI guarded-page GP bit in stage-1 leaf descriptors (bit [50]). -/
def guardedPageBit : UInt64 := (1 : UInt64) <<< 50

/-- Model stage-1 GCS permission bit (leaf descriptor bit [55]). -/
def gcsAccessBit : UInt64 := (1 : UInt64) <<< 55

/-- FEAT_THE/AssuredOnly model bits. -/
def vtcrEl2HaBit : UInt64 := (1 : UInt64) <<< 21
def vtcrEl2HdBit : UInt64 := (1 : UInt64) <<< 22
def vtcrEl2AssuredOnlyBit : UInt64 := (1 : UInt64) <<< 34
def vtcrEl2S2pieBit : UInt64 := (1 : UInt64) <<< 36
def vtcrEl2S2poeBit : UInt64 := (1 : UInt64) <<< 37
def vtcrEl2D128Bit : UInt64 := (1 : UInt64) <<< 38
def vtcrEl2GcshBit : UInt64 := (1 : UInt64) <<< 40
def vtcrEl2HaftBit : UInt64 := (1 : UInt64) <<< 44
def descriptorAccessFlagBit : UInt64 := (1 : UInt64) <<< 10
def stage1DirtyStateBit : UInt64 := (1 : UInt64) <<< 7
def stage2DirtyStateBit : UInt64 := (1 : UInt64) <<< 7
def stage2AssuredOnlyBit : UInt64 := (1 : UInt64) <<< 58
def stage1AssuredBit : UInt64 := (1 : UInt64) <<< 52

/-- Stage-1 64-bit leaf attrs: descriptor bit[52] contributes the modeled
    assured marker only when FEAT_THE PnCH makes it the Protected bit. -/
private def s1LeafAttrs (d : UInt64) (pnch : Bool) : UInt64 :=
  let attrs := leafAttrs d
  if pnch then attrs else attrs &&& ~~~stage1AssuredBit
def tcrHaBit : UInt64 := (1 : UInt64) <<< 39
def tcrHdBit : UInt64 := (1 : UInt64) <<< 40
def tcrSingleRangeHaBit : UInt64 := (1 : UInt64) <<< 21
def tcrSingleRangeHdBit : UInt64 := (1 : UInt64) <<< 22
def tcrEl3HaftBit : UInt64 := (1 : UInt64) <<< 42
def tcr2HaftBit : UInt64 := (1 : UInt64) <<< 11

def stage2AssuredOnlyPresent (vtcr descAttrs : UInt64) : Bool :=
  (vtcr &&& vtcrEl2AssuredOnlyBit) != 0 &&
    (descAttrs &&& stage2AssuredOnlyBit) != 0

/-- Stage-2 permission check for a GCS access, including FEAT_THE AssuredOnly
    and VTCR_EL2.GCSH. `privKernel` means the GCS access is privileged. -/
def stage2GcsAssuredCheck (vtcr : UInt64) (stage1Attrs stage2Attrs : UInt64)
    (privKernel : Bool) : Bool :=
  let s2Assured := stage2AssuredOnlyPresent vtcr stage2Attrs
  let s1Assured := (stage1Attrs &&& stage1AssuredBit) != 0
  if s2Assured then s1Assured
  else if privKernel && (vtcr &&& vtcrEl2GcshBit) != 0 then false
  else true

def isGuardedAttrs (attrs : UInt64) : Bool :=
  (attrs &&& guardedPageBit) != 0

/-- Decode the architecturally relevant leaf descriptor attribute bits. -/
def decodeMemAttributes (d : UInt64) : MemAttributes :=
  let ap2 := (d &&& ((1 : UInt64) <<< 7)) != 0
  let ap1 := (d &&& ((1 : UInt64) <<< 6)) != 0
  { attrIndx := u64Bits d 2 3
    shareability := u64Bits d 8 2
    accessFlag := descAccessFlag d
    privilegedRW := !ap2
    userAccessible := ap1
    writable := !ap2
    pxn := (d &&& ((1 : UInt64) <<< 53)) != 0
    uxn := (d &&& ((1 : UInt64) <<< 54)) != 0
    gcsAccessible := (d &&& gcsAccessBit) != 0 }

/-- NV1 stage-1 leaf permission decode: AP[2:1] = descriptor[7]::'0' and
    PXN uses descriptor[54] in the EL1&0 regime. -/
def decodeMemAttributesNv1 (d : UInt64) : MemAttributes :=
  let ap2 := (d &&& ((1 : UInt64) <<< 7)) != 0
  let pxn54 := (d &&& ((1 : UInt64) <<< 54)) != 0
  { attrIndx := u64Bits d 2 3
    shareability := u64Bits d 8 2
    accessFlag := descAccessFlag d
    privilegedRW := !ap2
    userAccessible := false
    writable := !ap2
    pxn := pxn54
    uxn := pxn54
    gcsAccessible := (d &&& gcsAccessBit) != 0 }

def checkPermissionWithNv1 (d : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (nv1 : Bool) : Bool :=
  let a := if nv1 then decodeMemAttributesNv1 d else decodeMemAttributes d
  match access with
  | .execute =>
      match priv with
      | .user => !a.uxn
      | .kernel => !a.pxn
  | .write =>
      match priv with
      | .user => a.userAccessible && a.writable
      | .kernel => a.privilegedRW
  | .read =>
      match priv with
      | .user => a.userAccessible
      | .kernel => true
  | .gcsRead | .gcsWrite => a.gcsAccessible

/-- Leaf permission check including FEAT_PAN/FEAT_PAN3. PAN blocks
    privileged data accesses to a leaf with EL0 data permission (AP[1]=1)
    and, when EPAN=1, to a leaf with EL0 instruction permission. -/
def checkPermissionWithPanNv1 (d : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (nv1 : Bool) (pan epan : Bool) : Bool :=
  let ok := checkPermissionWithNv1 d access priv nv1
  if !ok then false
  else if !pan || priv != .kernel || access == .execute then true
  else match access with
  | .gcsRead | .gcsWrite => true
  | _ =>
    let a := if nv1 then decodeMemAttributesNv1 d else decodeMemAttributes d
    !(a.userAccessible || (epan && !a.uxn))

def checkPermission (d : UInt64) (access : AccessType) (priv : AccessPrivilege) : Bool :=
  checkPermissionWithNv1 d access priv false

/-- Stage-1 permission indirection/overlay configuration for a translation
    regime (FEAT_S1PIE / FEAT_S1POE). -/
structure S1PermConfig where
  pie : Bool := false
  poePriv : Bool := false
  poeUser : Bool := false
  pir : UInt64 := 0
  pire0 : UInt64 := 0
  porPriv : UInt64 := 0
  porUser : UInt64 := 0
  /-- VMSAv9-128 forces permission indirection on and uses the 4-bit
      descriptor PI/PO index fields. -/
  d128 : Bool := false
  /-- FEAT_THE Protected attribute enable (TCR2_EL1/EL2 or TCR_EL3 PnCH);
      descriptor bit[52] is the Protected bit and not the Contiguous bit. -/
  pnch : Bool := false
  /-- FEAT_LPA2 DS=1: 52-bit output addresses and DS descriptor packing. -/
  ds : Bool := false
  /-- Effective TCR T0SZ for DS initial level/root-alignment rules. -/
  t0sz : Nat := 16
  /-- Effective TCR.SH0 shareability used for DS Block/Page descriptors. -/
  sh0 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- Decoded indirect permission nibble (PIR/PIRE0 entry). -/
structure PiePerm where
  r : Bool := false
  w : Bool := false
  x : Bool := false
  gcs : Bool := false
  wxn : Bool := false
  overlay : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- Stage-1 indirect permission index: descriptor[54:53]::[51]::[6]. -/
def s1PiIndex (d : UInt64) : Nat :=
  (((d >>> 54) &&& 1).toNat) * 8 +
  (((d >>> 53) &&& 1).toNat) * 4 +
  (((d >>> 51) &&& 1).toNat) * 2 +
  (((d >>> 6) &&& 1).toNat)

/-- Decode a 4-bit PIR/PIRE0 permission nibble. -/
def decodePiePerm (nibble : Nat) : PiePerm :=
  match nibble % 16 with
  | 0 => {}
  | 1 => { r := true }
  | 2 => { x := true }
  | 3 => { r := true, x := true }
  | 4 => {}
  | 5 => { r := true, w := true }
  | 6 => { r := true, w := true, x := true, wxn := true }
  | 7 => { r := true, w := true, x := true }
  | 8 => { r := true, overlay := false }
  | 9 => { r := true, gcs := true, overlay := false }
  | 10 => { r := true, x := true, overlay := false }
  | 11 => { overlay := false }
  | 12 => { r := true, w := true, overlay := false }
  | 13 => { overlay := false }
  | 14 => { r := true, w := true, x := true, overlay := false }
  | _ => { overlay := false }

def pieNibble (reg : UInt64) (idx : Nat) : Nat :=
  (((reg >>> UInt64.ofNat (4 * (idx % 16))) &&& 0xF).toNat)

/-- POE permission nibble bits: bit2=write, bit1=execute, bit0=read; 1xxx reserved. -/
def poeRead (n : Nat) : Bool := n % 16 < 8 && n % 16 % 2 == 1
def poeExecute (n : Nat) : Bool := n % 16 < 8 && (n % 16 / 2) % 2 == 1
def poeWrite (n : Nat) : Bool := n % 16 < 8 && (n % 16 / 4) % 2 == 1

/-- Stage-1 permission check including FEAT_S1PIE indirect base permissions,
    FEAT_S1POE permission overlays, WXN, PAN/EPAN and the modeled GCS access
    type. -/
def checkPermissionFull (d : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (nv1 pan epan : Bool)
    (cfg : S1PermConfig) : Bool :=
  let pieOn := cfg.pie || cfg.d128
  if !pieOn then
    let base := checkPermissionWithPanNv1 d access priv nv1 pan epan
    if !base then false
    else match access with
    | .gcsRead | .gcsWrite => true
    | _ =>
      let poeOn := match priv with
        | .user => cfg.poeUser
        | .kernel => cfg.poePriv
      if !poeOn then true
      else
        let idx := ((d >>> 60) &&& 7).toNat
        let reg := match priv with
          | .user => cfg.porUser
          | .kernel => cfg.porPriv
        let n := pieNibble reg idx
        match access with
        | .read => poeRead n
        | .write => poeWrite n
        | .execute => poeExecute n
        | .gcsRead | .gcsWrite => true
  else
    let idx := s1PiIndex d
    let ppi := decodePiePerm (pieNibble cfg.pir idx)
    let upi := decodePiePerm (pieNibble cfg.pire0 idx)
    let conflict := (ppi.x || ppi.gcs) && (upi.w || upi.gcs)
    let ppi := if conflict then
      { ppi with r := false, w := false, x := false, gcs := false } else ppi
    let upi := if conflict then
      { upi with r := false, w := false, x := false, gcs := false } else upi
    let user := priv == .user
    let base := if user then upi else ppi
    let base := if !user && pan && (upi.r || upi.w || upi.x || upi.gcs) then
      { base with r := false, w := false } else base
    let poeOn := if user then cfg.poeUser else cfg.poePriv
    let overlayActive := base.overlay && poeOn
    let poIdx :=
      if cfg.d128 then ((d >>> 59) &&& 0xF).toNat
      else ((d >>> 60) &&& 7).toNat
    let poReg := if user then cfg.porUser else cfg.porPriv
    let poN := pieNibble poReg poIdx
    let poR := poeRead poN
    let poX := poeExecute poN
    let poW := poeWrite poN && !(base.wxn && poX)
    let baseX := if overlayActive then base.x else base.x && !base.wxn
    match access with
    | .gcsRead | .gcsWrite => base.gcs
    | .read => base.r && (!overlayActive || poR)
    | .write => base.w && (!overlayActive || poW)
    | .execute => baseX && (!overlayActive || poX)

/-- Stage-2 indirect/overlay permission configuration (FEAT_S2PIE/S2POE). -/
structure S2PermConfig where
  s2pie : Bool := false
  s2poe : Bool := false
  s2pir : UInt64 := 0
  s2por : UInt64 := 0
  /-- VMSAv9-128 stage 2 forces S2PIE on and widens the PI/PO indices to
      4 bits. -/
  d128 : Bool := false
  /-- FEAT_LPA2 VTCR_EL2.DS=1 for 52-bit stage-2 output addresses. -/
  ds : Bool := false
  /-- Effective VTCR_EL2.T0SZ for DS initial level/root-alignment rules. -/
  t0sz : Nat := 16
  /-- Effective VTCR_EL2.SH0 shareability used for DS stage-2 descriptors. -/
  sh0 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

def S2PermConfig.make (pien : Bool) (vtcr s2pir s2por : UInt64) : S2PermConfig :=
  let d128 := (vtcr &&& vtcrEl2D128Bit) != 0
  let pie := d128 || (vtcr &&& vtcrEl2S2pieBit) != 0
  { s2pie := pie
    s2poe := pie && (vtcr &&& vtcrEl2S2poeBit) != 0
    s2pir := if pien then s2pir else 0
    s2por := if pien then s2por else 0
    d128 := d128
    ds := !d128 && (vtcr &&& vtcrEl2DsBit) != 0
    t0sz := (vtcr &&& 0x3F).toNat
    sh0 := (vtcr >>> 12) &&& 3 }

/-- FEAT_LPA2 DS is defined only for the 4 KiB and 16 KiB granules. -/
def dsGranuleAllowed : TranslationGranule → Bool
  | .g4k | .g16k => true
  | .g64k => false

/-- Effective DS enable after FEAT_D128 and 64 KiB RES0 rules. -/
def dsEnabledForTranslation (g : TranslationGranule) (ds d128 : Bool) : Bool :=
  ds && !d128 && dsGranuleAllowed g

private def dsGranuleShifts (g : TranslationGranule) (ds : Bool) (t0sz : Nat) :
    List Nat :=
  match g with
  | .g4k =>
      if ds && t0sz < 16 then [48, 39, 30, 21, 12] else [39, 30, 21, 12]
  | .g16k => [47, 36, 25, 14]
  | .g64k => [42, 29, 16]

private def dsRootAlignBits (g : TranslationGranule) (ds : Bool) (t0sz : Nat) :
    Nat :=
  let gb : Nat := match g with | .g4k => 12 | .g16k => 14 | .g64k => 16
  if !ds || g == .g64k || t0sz < lpa2DsMinT0sz then gb
  else match g with
  | .g4k =>
      if t0sz < 16 then max 6 (16 - t0sz + 3) else gb
  | .g16k =>
      if t0sz < 17 then max 6 (20 - t0sz) else gb
  | .g64k => gb

private def outputAddrWithDs (d : UInt64) (shift : Nat) (ds : Bool) : UInt64 :=
  let base := d &&& outputAddrMask shift
  if ds then
    ((base &&& (0x0000FFFFFFFFFFFF : UInt64)) |||
      (d &&& lpa2DsDesc49Mask) |||
      ((d &&& lpa2DsDescHighMask) <<< UInt64.ofNat lpa2DsDescHighShift))
  else base

private def descTableAddrWithDs (d : UInt64) (offsetBits : Nat) (ds : Bool) : UInt64 :=
  outputAddrWithDs d offsetBits ds

private def rootTableAddrWithDs (ttbr : UInt64) (alignBits : Nat) (ds : Bool) : UInt64 :=
  if ds then
    let alignMask := ~~~(((1 : UInt64) <<< UInt64.ofNat alignBits) - 1)
    let low := (ttbr &&& alignMask) &&& (0x0000FFFFFFFFFFFF : UInt64)
    low ||| (((ttbr >>> 2) &&& 0xF) <<< 48)
  else
    ttbr &&& outputAddrMask alignBits

private def applyDsShareability (attrs : UInt64) (ds : Bool) (sh : UInt64) : UInt64 :=
  if ds then
    (attrs &&& ~~~(0x300 : UInt64)) ||| ((sh &&& 3) <<< 8)
  else attrs

private def s1ConfigForGranule (g : TranslationGranule) (cfg : S1PermConfig) :
    S1PermConfig :=
  { cfg with ds := dsEnabledForTranslation g cfg.ds cfg.d128 }

private def s2ConfigForGranule (g : TranslationGranule) (cfg : S2PermConfig) :
    S2PermConfig :=
  { cfg with ds := dsEnabledForTranslation g cfg.ds cfg.d128 }

/-- Decoded stage-2 indirect/overlay permission nibble. -/
structure S2Perm where
  r : Bool := false
  w : Bool := false
  px : Bool := false
  ux : Bool := false
deriving DecidableEq, Repr, Inhabited

def decodeS2Perm (nibble : Nat) : S2Perm :=
  match nibble % 16 with
  | 0 => {}
  | 1 => {}
  | 2 => { r := true }
  | 3 => { r := true }
  | 4 => { w := true }
  | 5 => {}
  | 6 => { r := true }
  | 7 => { r := true }
  | 8 => { r := true }
  | 9 => { r := true, ux := true }
  | 10 => { r := true, px := true }
  | 11 => { r := true, px := true, ux := true }
  | 12 => { r := true, w := true }
  | 13 => { r := true, w := true, ux := true }
  | 14 => { r := true, w := true, px := true }
  | _ => { r := true, w := true, px := true, ux := true }

/-- Stage-2 permission check with FEAT_S2PIE indirect base permissions and
    FEAT_S2POE overlay permissions (descriptor[62:59] into S2POR_EL1). -/
def checkStage2Permission (d : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (cfg : S2PermConfig) : Bool :=
  let pieOn := cfg.s2pie || cfg.d128
  if !pieOn then
    let directAccess := match access with
      | .gcsRead => .read
      | .gcsWrite => .write
      | a => a
    -- Preserve the direct stage-2 model (stage-2 read/write permissions do
    -- not distinguish EL0 from privileged accesses).
    checkPermissionWithPanNv1 d directAccess .kernel false false false
  else
    let base := decodeS2Perm (pieNibble cfg.s2pir (s1PiIndex d))
    let ov := decodeS2Perm (pieNibble cfg.s2por (((d >>> 59) &&& 0xF).toNat))
    let allow (p : S2Perm) : Bool :=
      match access with
      | .read | .gcsRead => p.r
      | .write | .gcsWrite => p.w
      | .execute => if priv == .user then p.ux else p.px
    allow base && (!cfg.s2poe || allow ov)

private def traverseStage2 (mem : Memory) (va : UInt64) (offsetBits indexBits : Nat)
    (access : AccessType) (priv : AccessPrivilege) (cfg : S2PermConfig) (isRoot : Bool) :
    List Nat → UInt64 → TranslationResult
  | [], _ => .fault .invalidDescriptor
  | [last], table =>
      let d := readDescriptor mem table (tableIndex va indexBits last)
      if !descValid d then .fault .invalidDescriptor
      else if !descIsTable d then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkStage2Permission d access priv cfg then .fault .permission
      else
        let pa := outputAddrWithDs d last cfg.ds |||
          (va &&& (((1 : UInt64) <<< UInt64.ofNat last) - 1))
        .ok pa (applyDsShareability (leafAttrs d) cfg.ds cfg.sh0)
  | shift :: rest, table =>
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then .fault .invalidDescriptor
      else if descIsTable d then
        traverseStage2 mem va offsetBits indexBits access priv cfg false rest
          (descTableAddrWithDs d offsetBits cfg.ds)
      else if isRoot then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkStage2Permission d access priv cfg then .fault .permission
      else
        let pa := outputAddrWithDs d shift cfg.ds |||
          (va &&& (((1 : UInt64) <<< UInt64.ofNat shift) - 1))
        .ok pa (applyDsShareability (leafAttrs d) cfg.ds cfg.sh0)

/-- Generic stage-2 translation for 4 KiB, 16 KiB and 64 KiB granules with
    FEAT_S2PIE/S2POE controls. -/
def translateStage2Access (g : TranslationGranule) (vttbrEl2 : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (cfg0 : S2PermConfig) : TranslationResult :=
  let cfg := s2ConfigForGranule g cfg0
  if cfg.ds && cfg.t0sz < lpa2DsMinT0sz then .fault (.translationAt 0)
  else
    let (offsetBits, indexBits, defaultShifts) := granuleGeometry g
    let shifts := if cfg.ds then dsGranuleShifts g true cfg.t0sz else defaultShifts
    let alignBits := if cfg.ds then dsRootAlignBits g true cfg.t0sz else offsetBits
    let root := rootTableAddrWithDs vttbrEl2 alignBits cfg.ds
    traverseStage2 mem va offsetBits indexBits access priv cfg true shifts root

/-- Stage-2 descriptor hardware AF/dirty update (FEAT_HAF/HAFDBS/HAFT).
    Returns both the translation result and the possibly updated descriptor
    memory. The direct-mode model keeps the existing model convention that
    descriptor bit [7] is read-only (1) and writable (0); with VTCR_EL2.HD=1
    and descriptor[51] DBM=1 a write to a bit-7 read-only descriptor is
    permitted and hardware clears bit [7]. In S2PIE mode descriptor bit [7]
    is the dirty indicator and is set on a successful write when HD=1. -/
private def traverseStage2Hw (mem : Memory) (va : UInt64)
    (offsetBits indexBits : Nat) (access : AccessType)
    (priv : AccessPrivilege) (cfg : S2PermConfig) (isRoot ha hd haft : Bool) :
    List Nat → UInt64 → TranslationResult × Memory
  | [], _ => (.fault .invalidDescriptor, mem)
  | [last], table =>
      let descAddr := table + tableIndex va indexBits last * 8
      let d := readDescriptor mem table (tableIndex va indexBits last)
      if !descValid d then (.fault .invalidDescriptor, mem)
      else if !descIsTable d then (.fault .invalidDescriptor, mem)
      else if !descAccessFlag d && !ha then (.fault .accessFlag, mem)
      else
        let dAF := if !descAccessFlag d then d ||| ((1 : UInt64) <<< 10) else d
        let memAF := if dAF != d then mem.write64 descAddr dAF else mem
        let pieOn := cfg.s2pie || cfg.d128
        let isWrite := access == .write || access == .gcsWrite
        let roBit := ((dAF >>> 7) &&& 1) != 0
        let dbm := ((dAF >>> 51) &&& 1) != 0
        let dEff :=
          if !pieOn && hd && dbm && roBit && isWrite then
            dAF &&& ~~~((1 : UInt64) <<< 7)
          else dAF
        if !checkStage2Permission dEff access priv cfg then
          (.fault .permission, memAF)
        else if isWrite && pieOn && !hd && !roBit then
          (.fault .permission, memAF)
        else
          let dirtyUpdate :=
            if !hd || !isWrite then false
            else if pieOn then !roBit
            else dbm && roBit
          let dFinal :=
            if dirtyUpdate then
              if pieOn then dAF ||| ((1 : UInt64) <<< 7)
              else dAF &&& ~~~((1 : UInt64) <<< 7)
            else dAF
          let memFinal := if dFinal != d then mem.write64 descAddr dFinal else memAF
          let pa := outputAddrWithDs dFinal last cfg.ds |||
            (va &&& (((1 : UInt64) <<< UInt64.ofNat last) - 1))
          (.ok pa (applyDsShareability (leafAttrs dFinal) cfg.ds cfg.sh0), memFinal)
  | shift :: rest, table =>
      let descAddr := table + tableIndex va indexBits shift * 8
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then (.fault .invalidDescriptor, mem)
      else if descIsTable d then
        let dAF :=
          if ha && haft && !descAccessFlag d then d ||| ((1 : UInt64) <<< 10)
          else d
        let mem1 := if dAF != d then mem.write64 descAddr dAF else mem
        traverseStage2Hw mem1 va offsetBits indexBits access priv cfg false
          ha hd haft rest (descTableAddrWithDs d offsetBits cfg.ds)
      else if isRoot then (.fault .invalidDescriptor, mem)
      else if !descAccessFlag d && !ha then (.fault .accessFlag, mem)
      else
        let dAF := if !descAccessFlag d then d ||| ((1 : UInt64) <<< 10) else d
        let memAF := if dAF != d then mem.write64 descAddr dAF else mem
        let pieOn := cfg.s2pie || cfg.d128
        let isWrite := access == .write || access == .gcsWrite
        let roBit := ((dAF >>> 7) &&& 1) != 0
        let dbm := ((dAF >>> 51) &&& 1) != 0
        let dEff :=
          if !pieOn && hd && dbm && roBit && isWrite then
            dAF &&& ~~~((1 : UInt64) <<< 7)
          else dAF
        if !checkStage2Permission dEff access priv cfg then
          (.fault .permission, memAF)
        else if isWrite && pieOn && !hd && !roBit then
          (.fault .permission, memAF)
        else
          let dirtyUpdate :=
            if !hd || !isWrite then false
            else if pieOn then !roBit
            else dbm && roBit
          let dFinal :=
            if dirtyUpdate then
              if pieOn then dAF ||| ((1 : UInt64) <<< 7)
              else dAF &&& ~~~((1 : UInt64) <<< 7)
            else dAF
          let memFinal := if dFinal != d then mem.write64 descAddr dFinal else memAF
          let pa := outputAddrWithDs dFinal shift cfg.ds |||
            (va &&& (((1 : UInt64) <<< UInt64.ofNat shift) - 1))
          (.ok pa (applyDsShareability (leafAttrs dFinal) cfg.ds cfg.sh0), memFinal)

/-- Generic stage-2 translation for 4 KiB, 16 KiB and 64 KiB granules with
    FEAT_HAF/HAFDBS/HAFT hardware descriptor AF/dirty updates driven by
    VTCR_EL2.HA/HD/HAFT. Returns the updated descriptor memory as well. -/
def translateStage2AccessWithHwUpdate (g : TranslationGranule) (vttbrEl2 : UInt64)
    (mem : Memory) (vtcrEl2 : UInt64) (va : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (cfg0 : S2PermConfig) : TranslationResult × Memory :=
  let ha := (vtcrEl2 &&& vtcrEl2HaBit) != 0
  let hd := ha && (vtcrEl2 &&& vtcrEl2HdBit) != 0
  let haft := ha && (vtcrEl2 &&& vtcrEl2HaftBit) != 0
  let cfg := s2ConfigForGranule g cfg0
  if cfg.ds && cfg.t0sz < lpa2DsMinT0sz then (.fault (.translationAt 0), mem)
  else if !ha then
    (translateStage2Access g vttbrEl2 mem va access priv cfg, mem)
  else
    let (offsetBits, indexBits, defaultShifts) := granuleGeometry g
    let shifts := if cfg.ds then dsGranuleShifts g true cfg.t0sz else defaultShifts
    let alignBits := if cfg.ds then dsRootAlignBits g true cfg.t0sz else offsetBits
    let root := rootTableAddrWithDs vttbrEl2 alignBits cfg.ds
    traverseStage2Hw mem va offsetBits indexBits access priv cfg true
      ha hd haft shifts root

private def traverse (mem : Memory) (va : UInt64) (offsetBits indexBits : Nat)
    (access : AccessType) (priv : AccessPrivilege) (nv1 pan epan isRoot : Bool)
    (cfg : S1PermConfig) :
    List Nat → UInt64 → TranslationResult
  | [], _ => .fault .invalidDescriptor
  | [last], table =>
      let d := readDescriptor mem table (tableIndex va indexBits last)
      if !descValid d then .fault .invalidDescriptor
      else if !descIsTable d then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkPermissionFull d access priv nv1 pan epan cfg then .fault .permission
      else
        let pa := outputAddrWithDs d last cfg.ds |||
          (va &&& (((1 : UInt64) <<< UInt64.ofNat last) - 1))
        .ok pa (applyDsShareability (s1LeafAttrs d cfg.pnch) cfg.ds cfg.sh0)
  | shift :: rest, table =>
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then .fault .invalidDescriptor
      else if descIsTable d then
        traverse mem va offsetBits indexBits access priv nv1 pan epan false cfg rest
          (descTableAddrWithDs d offsetBits cfg.ds)
      else if isRoot then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkPermissionFull d access priv nv1 pan epan cfg then .fault .permission
      else
        let pa := outputAddrWithDs d shift cfg.ds |||
          (va &&& (((1 : UInt64) <<< UInt64.ofNat shift) - 1))
        .ok pa (applyDsShareability (s1LeafAttrs d cfg.pnch) cfg.ds cfg.sh0)

/-- Generic stage-1 translation for 4 KiB, 16 KiB and 64 KiB granules, with
    FEAT_NV1 stage-1 permission interpretation and FEAT_PAN/PAN3 gates. -/
def translateAccessWithConfig (g : TranslationGranule) (ttbr0El1 : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (cfg0 : S1PermConfig) : TranslationResult :=
  let cfg := s1ConfigForGranule g cfg0
  if cfg.ds && cfg.t0sz < lpa2DsMinT0sz then .fault (.translationAt 0)
  else
    let (offsetBits, indexBits, defaultShifts) := granuleGeometry g
    let shifts := if cfg.ds then dsGranuleShifts g true cfg.t0sz else defaultShifts
    let alignBits := if cfg.ds then dsRootAlignBits g true cfg.t0sz else offsetBits
    let root := rootTableAddrWithDs ttbr0El1 alignBits cfg.ds
    traverse mem va offsetBits indexBits access priv nv1 pan epan true cfg shifts root

/-- Shared leaf handling for stage-1 hardware AF/dirty updates. In direct
    mode descriptor[7] is AP[2] (read-only when 1); DBM bit[51] with HD=1
    permits a write and hardware clears bit[7]. With S1PIE/D128, bit[7] is
    nDirty (clean when 1): a write with HD=0 and nDirty=1 raises a Permission
    fault, while HD=1 clears it on a successful write. -/
private def stage1LeafHw (mem : Memory) (descAddr : UInt64) (d : UInt64)
    (va : UInt64) (paMaskShift : Nat) (access : AccessType)
    (priv : AccessPrivilege) (nv1 pan epan : Bool) (cfg : S1PermConfig)
    (ha hd : Bool) : TranslationResult × Memory :=
  if !descAccessFlag d && !ha then (.fault .accessFlag, mem)
  else
    let dAF := if !descAccessFlag d then d ||| descriptorAccessFlagBit else d
    let memAF := if dAF != d then mem.write64 descAddr dAF else mem
    let pieOn := cfg.pie || cfg.d128
    let isWrite := access == .write || access == .gcsWrite
    let bit7set := ((dAF >>> 7) &&& 1) != 0
    let dbm := ((dAF >>> 51) &&& 1) != 0
    let dEff :=
      if !pieOn && hd && dbm && bit7set && isWrite then
        dAF &&& ~~~stage1DirtyStateBit
      else dAF
    if !checkPermissionFull dEff access priv nv1 pan epan cfg then
      (.fault .permission, memAF)
    else if pieOn && isWrite && !hd && bit7set then
      (.fault .permission, memAF)
    else
      let dirtyUpdate :=
        if !hd || !isWrite then false
        else if pieOn then bit7set
        else dbm && bit7set
      let dFinal :=
        if dirtyUpdate then dAF &&& ~~~stage1DirtyStateBit else dAF
      let memFinal := if dFinal != d then mem.write64 descAddr dFinal else memAF
      let pa := outputAddrWithDs dFinal paMaskShift cfg.ds |||
        (va &&& (((1 : UInt64) <<< UInt64.ofNat paMaskShift) - 1))
      (.ok pa (applyDsShareability (s1LeafAttrs dFinal cfg.pnch) cfg.ds cfg.sh0), memFinal)

/-- Generic stage-1 hardware AF/dirty walker for 4/16/64 KiB spaces.
    Leaf AF[10] is set with HA=1; table-descriptor AF is set when HAFT=1.
    Returns updated descriptor memory. -/
private def traverseStage1Hw (mem : Memory) (va : UInt64)
    (offsetBits indexBits : Nat) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (cfg : S1PermConfig)
    (ha hd haft : Bool) (isRoot : Bool) :
    List Nat → UInt64 → TranslationResult × Memory
  | [], _ => (.fault .invalidDescriptor, mem)
  | [last], table =>
      let descAddr := table + tableIndex va indexBits last * 8
      let d := readDescriptor mem table (tableIndex va indexBits last)
      if !descValid d then (.fault .invalidDescriptor, mem)
      else if !descIsTable d then (.fault .invalidDescriptor, mem)
      else stage1LeafHw mem descAddr d va last access priv nv1 pan epan cfg ha hd
  | shift :: rest, table =>
      let descAddr := table + tableIndex va indexBits shift * 8
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then (.fault .invalidDescriptor, mem)
      else if descIsTable d then
        let dAF :=
          if ha && haft && !descAccessFlag d then d ||| descriptorAccessFlagBit
          else d
        let mem1 := if dAF != d then mem.write64 descAddr dAF else mem
        traverseStage1Hw mem1 va offsetBits indexBits access priv nv1 pan epan
          cfg ha hd haft false rest (descTableAddrWithDs d offsetBits cfg.ds)
      else if isRoot then (.fault .invalidDescriptor, mem)
      else stage1LeafHw mem descAddr d va shift access priv nv1 pan epan cfg ha hd

/-- Generic stage-1 translation with FEAT_HAF/HAFDBS/HAFT hardware updates. -/
def translateAccessWithConfigHwUpdate (g : TranslationGranule)
    (ttbr0El1 : UInt64) (mem : Memory) (va : UInt64)
    (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (cfg0 : S1PermConfig)
    (ha hd haft : Bool) : TranslationResult × Memory :=
  let hdOn := ha && hd
  let haftOn := ha && haft
  let cfg := s1ConfigForGranule g cfg0
  if cfg.ds && cfg.t0sz < lpa2DsMinT0sz then
    (.fault (.translationAt 0), mem)
  else if !ha then
    (translateAccessWithConfig g ttbr0El1 mem va access priv nv1 pan epan cfg, mem)
  else
    let (offsetBits, indexBits, defaultShifts) := granuleGeometry g
    let shifts := if cfg.ds then dsGranuleShifts g true cfg.t0sz else defaultShifts
    let alignBits := if cfg.ds then dsRootAlignBits g true cfg.t0sz else offsetBits
    let root := rootTableAddrWithDs ttbr0El1 alignBits cfg.ds
    traverseStage1Hw mem va offsetBits indexBits access priv nv1 pan epan cfg
      ha hdOn haftOn true shifts root

def translateAccessWithControls (g : TranslationGranule) (ttbr0El1 : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) : TranslationResult :=
  translateAccessWithConfig g ttbr0El1 mem va access priv nv1 pan epan {}

/-- Generic stage-1 translation for 4 KiB, 16 KiB and 64 KiB granules, with
    an option for FEAT_NV1 stage-1 permission interpretation. -/
def translateAccessWithNv1 (g : TranslationGranule) (ttbr0El1 : UInt64) (mem : Memory)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege) (nv1 : Bool) :
    TranslationResult :=
  translateAccessWithControls g ttbr0El1 mem va access priv nv1 false false

def translateAccess (g : TranslationGranule) (ttbr0El1 : UInt64) (mem : Memory)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege) : TranslationResult :=
  translateAccessWithNv1 g ttbr0El1 mem va access priv false


/-! ## VMSAv9-128 / FEAT_D128 translation descriptors

A 128-bit descriptor occupies two little-endian 64-bit words. Its valid bit is
bit 0, its table-skip-level field is descriptor[110:109], and the effective
lookup level is `level + SKL`. Permission indirection is architecturally forced
on for D128, with the 4-bit PI index in descriptor[118:115] and the 4-bit PO
index in descriptor[124:121]. The model stores translated leaf attributes in a
synthetic 64-bit layout (PI index in the legacy index positions and PO index in
bits [62:59]) so existing TLB rechecks can use `checkPermissionFull`. -/

/-- Granule offset bits for a translation granule. -/
def granuleOffsetBits : TranslationGranule → Nat
  | .g4k => 12 | .g16k => 14 | .g64k => 16

/-- D128 descriptor index stride: granule bits minus log2(16-byte descriptor). -/
def d128Stride (g : TranslationGranule) : Nat := granuleOffsetBits g - 4

/-- D128 translation size at a lookup level: number of IA bits below the
    block/page base that are copied unchanged to the output address. -/
def d128TranslationSize (g : TranslationGranule) (level : Int) : Nat :=
  let stride := d128Stride g
  let levels := Int.toNat (3 - level)
  granuleOffsetBits g + stride * levels

/-- D128 initial lookup level from input address size and TTBR0.SKL. -/
def d128StartLevel (g : TranslationGranule) (iaBits : Nat) (skl : Nat := 0) : Int :=
  let gb := granuleOffsetBits g
  let stride := d128Stride g
  let n := if iaBits <= gb + 1 then 0 else (iaBits - 1 - gb) / stride
  (3 : Int) - (n : Int) + (skl : Int)

/-- D128 descriptor[111] contiguous bit in the high descriptor word. -/
def d128ContiguousHiBit : UInt64 := (1 : UInt64) <<< 47
/-- D128 descriptor[112] DisCH (disable contiguous for lower tables). -/
def d128DischHiBit : UInt64 := (1 : UInt64) <<< 48

/-- D128 contiguous-bit value with RES0 cases and optional start/table
    DisCH suppression. -/
def d128ContiguousBit (g : TranslationGranule) (level : Int) (disch : Bool)
    (hi : UInt64) : Bool :=
  if disch || (g == .g64k && level == 1) || (g == .g4k && level == 0) then false
  else (hi &&& d128ContiguousHiBit) != 0

/-- ContiguousSize for a D128 leaf: log2 of the number of contiguous
    entries represented by descriptor[111]. -/
def d128ContiguousSize (g : TranslationGranule) (level : Int) : Nat :=
  match g with
  | .g4k => if level == 1 then 2 else 4
  | .g16k => if level == 1 then 2 else if level == 2 then 4 else 6
  | .g64k => if level == 2 then 6 else 4

/-- Decode TCR_ELx/VTCR_EL2.TG0 into a translation granule. -/
def decodeTcrGranule (tcr : UInt64) : Option TranslationGranule :=
  match ((tcr >>> 14) &&& 3).toNat with
  | 0 => some .g4k
  | 1 => some .g16k
  | 2 => some .g64k
  | _ => none

/-- Decode TCR_ELx.IPS/PS or VTCR_EL2.PS into represented output address bits. -/
def paBitsFromPs (ps : Nat) : Nat :=
  match ps % 8 with
  | 0 => 32 | 1 => 36 | 2 => 40 | 3 => 42
  | 4 => 44 | 5 => 48 | 6 => 52 | _ => 56

/-- Model TTBR0_ELx.SKL encoding. In VMSAv9-128 the base address starts at
    bit [5]; the model places the 2-bit SKL field in TTBR bits [2:1]. -/
def ttbrSklShift : Nat := 1
def ttbrSklMask : UInt64 := 0x6
def ttbrPrimarySkl (ttbr : UInt64) : Nat := (((ttbr >>> 1) &&& 3).toNat)
def ttbrSklBits (skl : Nat) : UInt64 :=
  (UInt64.ofNat (skl &&& 3)) <<< UInt64.ofNat ttbrSklShift

/-- Work parameters for a VMSAv9-128 translation table walk. -/
structure D128WalkConfig where
  /-- Effective starting lookup level (including TTBR0.SKL), range -2..3. -/
  startLevel : Int := -1
  /-- Disable contiguous-bit behavior for the start table. -/
  disch : Bool := false
  /-- Input address size in bits (64 - T0SZ). -/
  iaBits : Nat := 48
  /-- Output physical address size in bits (from TCR/VTCR PS/IPS). -/
  paBits : Nat := 48
deriving DecidableEq, Repr, Inhabited

private def alignDownMask (bits : Nat) : UInt64 :=
  if bits >= 64 then 0
  else ~~~(((1 : UInt64) <<< UInt64.ofNat bits) - 1)

private def bitsAbove (v : UInt64) (width : Nat) : Bool :=
  if width >= 64 then false else (v >>> UInt64.ofNat width) != 0

/-- Compute the initial stage-1/stage-2 D128 translation table base from a
    TTBR/VTTBR value, including the initial-table alignment. The 64-bit walker
    input carries OA[47:5]; the 128-bit TTBR/VTTBR MRRS/MSRR view and its
    OA[55:48] high-word storage are modeled separately in `SysReg128State`. -/
def d128RootTableBase (g : TranslationGranule) (w : D128WalkConfig)
    (ttbr : UInt64) : UInt64 :=
  let gb := granuleOffsetBits g
  let stride := d128Stride g
  let levels := Int.toNat (3 - w.startLevel)
  let raw := levels * stride + gb
  let tsize := max (if w.iaBits > raw then w.iaBits - raw + 4 else 0) 5
  -- The model's 64-bit TTBR view supplies OA[47:5]; the high OA[55:48]
  -- bits of the 128-bit TTBR register are zero in this view.
  (ttbr &&& 0x0000FFFFFFFFFFE0) &&& alignDownMask tsize

/-- Build the synthetic 64-bit leaf attributes for a D128 descriptor. -/
def d128LeafAttrs (lo hi : UInt64) : UInt64 :=
  let piIdx := ((hi >>> 51) &&& 0xF).toNat
  let piBits :=
    (if (piIdx &&& 8) != 0 then (1 : UInt64) <<< 54 else 0) |||
    (if (piIdx &&& 4) != 0 then (1 : UInt64) <<< 53 else 0) |||
    (if (piIdx &&& 2) != 0 then (1 : UInt64) <<< 51 else 0) |||
    (if (piIdx &&& 1) != 0 then (1 : UInt64) <<< 6 else 0)
  let poIdx := ((hi >>> 57) &&& 0xF).toNat
  let poBits := (UInt64.ofNat poIdx) <<< 59
  let base := (lo &&& (0xFFF : UInt64)) &&& ~~~((1 : UInt64) <<< 6)
  let gp := if ((hi >>> 49) &&& 1) != 0 then guardedPageBit else 0
  let protectedBit := ((hi >>> 50) &&& 1) != 0
  let assured :=
    if protectedBit then stage1AssuredBit ||| stage2AssuredOnlyBit else 0
  base ||| piBits ||| poBits ||| gp ||| assured

/-- Extract the descriptor SKL field (descriptor[110:109]). -/
def d128DescSkl (hi : UInt64) : Nat := ((hi >>> 45) &&& 3).toNat
/-- Extract the D128 4-bit permission indirection index (descriptor[118:115]). -/
def d128DescPiIndex (hi : UInt64) : Nat := ((hi >>> 51) &&& 0xF).toNat
/-- Extract the D128 4-bit permission overlay index (descriptor[124:121]). -/
def d128DescPoIndex (hi : UInt64) : Nat := ((hi >>> 57) &&& 0xF).toNat

private def readDescriptor128 (mem : Memory) (addr : UInt64) : UInt64 × UInt64 :=
  (mem.read64 addr, mem.read64 (addr + 8))

private def indexedBits (va : UInt64) (lsb msb : Nat) : UInt64 :=
  if lsb >= 64 || msb < lsb then 0
  else
    let len := Nat.min (msb - lsb + 1) (64 - lsb)
    u64Bits va lsb len

private def slttEntryAddress128 (g : TranslationGranule) (w : D128WalkConfig)
    (va tableBase : UInt64) : UInt64 :=
  let gb := granuleOffsetBits g
  let stride := d128Stride g
  let levels := Int.toNat (3 - w.startLevel)
  let lsb := levels * stride + gb
  let msb := w.iaBits - 1
  tableBase ||| (indexedBits va lsb msb <<< 4)

private def ttEntryAddress128 (g : TranslationGranule) (level : Int) (skl : Nat)
    (va tableBase : UInt64) : UInt64 :=
  let gb := granuleOffsetBits g
  let stride := d128Stride g
  let levels := Int.toNat (3 - level)
  let lsb := levels * stride + gb
  let msb := lsb + stride * (skl + 1) - 1
  tableBase ||| (indexedBits va lsb msb <<< 4)

private def nextTableBase128 (g : TranslationGranule) (skl : Nat)
    (lo : UInt64) : UInt64 :=
  let stride := d128Stride g
  let tablesize := stride * (1 + skl) + 4
  let low := (lo &&& 0x0000FFFFFFFFFFFF) &&& alignDownMask tablesize
  let high := lo &&& 0x00FF000000000000
  low ||| high

private def leafBase128 (g : TranslationGranule) (level : Int)
    (lo : UInt64) : UInt64 :=
  let leafSize := d128TranslationSize g level
  let low := (lo &&& 0x0000FFFFFFFFFFFF) &&& alignDownMask leafSize
  let high := lo &&& 0x00FF000000000000
  low ||| high

private def d128AccessFlag (lo : UInt64) : Bool :=
  (lo &&& ((1 : UInt64) <<< 10)) != 0

private def d128DescValid (lo : UInt64) : Bool := (lo &&& 1) != 0

private def traverseD128Stage1 (g : TranslationGranule) (w : D128WalkConfig)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (permCfg : S1PermConfig) :
    Nat → Bool → Int → UInt64 → TranslationResult
  | 0, _, level, _ => .fault (.translationAt level)
  | fuel + 1, disch, level, descAddr =>
      if bitsAbove descAddr w.paBits then .fault (.addressSizeAt level)
      else
        let (lo, hi) := readDescriptor128 mem descAddr
        if !d128DescValid lo then .fault (.translationAt level)
        else
          let skl := d128DescSkl hi
          let effective := level + Int.ofNat skl
          if (g == .g16k || g == .g64k) && skl == 3 then
            .fault (.translationAt level)
          else if effective > 3 then
            .fault (.translationAt level)
          else if effective == 3 then
            if !d128AccessFlag lo then .fault (.accessFlagAt level)
            else
              let attrs := d128LeafAttrs lo hi
              if !checkPermissionFull attrs access priv nv1 pan epan permCfg then
                .fault (.permissionAt level)
              else
                let base := leafBase128 g level lo
                let tsize := d128TranslationSize g level
                let contiguous := d128ContiguousBit g level disch hi
                let csize := if contiguous then d128ContiguousSize g level else 0
                let outBits := tsize + csize
                if contiguous && outBits > w.iaBits then
                  .fault (.translationAt level)
                else
                  let lowMask :=
                    if outBits >= 64 then 0
                    else ((1 : UInt64) <<< UInt64.ofNat outBits) - 1
                  let pa := base ||| (va &&& lowMask)
                  if bitsAbove pa w.paBits then .fault (.addressSizeAt level)
                  else .ok pa attrs
          else
            let tbl := nextTableBase128 g skl lo
            let nextLevel := level + Int.ofNat skl + 1
            let nextAddr := ttEntryAddress128 g nextLevel skl va tbl
            if bitsAbove nextAddr w.paBits then .fault (.addressSizeAt level)
            else
              let nextDisch := (hi &&& d128DischHiBit) != 0
              traverseD128Stage1 g w mem va access priv nv1 pan epan permCfg
                fuel nextDisch nextLevel nextAddr

/-- Stage-1 VMSAv9-128 translation with forced permission indirection. -/
def translateAccessD128 (g : TranslationGranule) (ttbr : UInt64) (mem : Memory)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (cfg : S1PermConfig) (w : D128WalkConfig) :
    TranslationResult :=
  if w.startLevel > 3 then .fault (.translationAt 0)
  else if w.iaBits == 0 || w.iaBits > 64 then .fault (.translationAt 0)
  else
    let root := d128RootTableBase g w ttbr
    let startAddr := slttEntryAddress128 g w va root
    if bitsAbove startAddr w.paBits then .fault (.addressSizeAt 0)
    else
      let cfgD := { cfg with d128 := true }
      traverseD128Stage1 g w mem va access priv nv1 pan epan cfgD
        8 w.disch w.startLevel startAddr

/-- D128 stage-1 walk with FEAT_HAF/HAFDBS/HAFT hardware updates. D128
    forces S1PIE, so descriptor bit[7] is nDirty (0=dirty, 1=clean). -/
private def traverseD128Stage1Hw (g : TranslationGranule) (w : D128WalkConfig)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (permCfg : S1PermConfig) (ha hd haft : Bool) :
    Nat → Bool → Int → UInt64 → TranslationResult × Memory
  | 0, _, level, _ => (.fault (.translationAt level), mem)
  | fuel + 1, disch, level, descAddr =>
      if bitsAbove descAddr w.paBits then (.fault (.addressSizeAt level), mem)
      else
        let (lo, hi) := readDescriptor128 mem descAddr
        if !d128DescValid lo then (.fault (.translationAt level), mem)
        else
          let skl := d128DescSkl hi
          let effective := level + Int.ofNat skl
          if (g == .g16k || g == .g64k) && skl == 3 then
            (.fault (.translationAt level), mem)
          else if effective > 3 then
            (.fault (.translationAt level), mem)
          else if effective == 3 then
            if !d128AccessFlag lo && !ha then
              (.fault (.accessFlagAt level), mem)
            else
              let loAF :=
                if !d128AccessFlag lo then lo ||| descriptorAccessFlagBit else lo
              let memAF := if loAF != lo then mem.write64 descAddr loAF else mem
              let attrs := d128LeafAttrs loAF hi
              let isWrite := access == .write || access == .gcsWrite
              let bit7set := ((loAF >>> 7) &&& 1) != 0
              if !checkPermissionFull attrs access priv nv1 pan epan permCfg then
                (.fault (.permissionAt level), memAF)
              else if isWrite && !hd && bit7set then
                (.fault (.permissionAt level), memAF)
              else
                let loFinal :=
                  if hd && isWrite && bit7set then
                    loAF &&& ~~~stage1DirtyStateBit
                  else loAF
                let memFinal :=
                  if loFinal != lo then mem.write64 descAddr loFinal else memAF
                let attrsFinal := d128LeafAttrs loFinal hi
                let base := leafBase128 g level loFinal
                let tsize := d128TranslationSize g level
                let contiguous := d128ContiguousBit g level disch hi
                let csize := if contiguous then d128ContiguousSize g level else 0
                let outBits := tsize + csize
                if contiguous && outBits > w.iaBits then
                  (.fault (.translationAt level), memFinal)
                else
                  let lowMask :=
                    if outBits >= 64 then 0
                    else ((1 : UInt64) <<< UInt64.ofNat outBits) - 1
                  let pa := base ||| (va &&& lowMask)
                  if bitsAbove pa w.paBits then
                    (.fault (.addressSizeAt level), memFinal)
                  else (.ok pa attrsFinal, memFinal)
          else
            let loAF :=
              if ha && haft && !d128AccessFlag lo then
                lo ||| descriptorAccessFlagBit
              else lo
            let memAF := if loAF != lo then mem.write64 descAddr loAF else mem
            let tbl := nextTableBase128 g skl loAF
            let nextLevel := level + Int.ofNat skl + 1
            let nextAddr := ttEntryAddress128 g nextLevel skl va tbl
            if bitsAbove nextAddr w.paBits then
              (.fault (.addressSizeAt level), memAF)
            else
              let nextDisch := (hi &&& d128DischHiBit) != 0
              traverseD128Stage1Hw g w memAF va access priv nv1 pan epan permCfg
                ha hd haft fuel nextDisch nextLevel nextAddr

/-- D128 stage-1 translation with hardware AF/dirty updates driven by the
    current regime's TCR HA/HD/HAFT bits. Returns updated descriptor memory. -/
def translateAccessD128WithHwUpdate (g : TranslationGranule) (ttbr : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType)
    (priv : AccessPrivilege) (nv1 pan epan : Bool) (cfg : S1PermConfig)
    (w : D128WalkConfig) (ha hd haft : Bool) : TranslationResult × Memory :=
  let hdOn := ha && hd
  let haftOn := ha && haft
  if !ha then
    (translateAccessD128 g ttbr mem va access priv nv1 pan epan cfg w, mem)
  else if w.startLevel > 3 then
    (.fault (.translationAt 0), mem)
  else if w.iaBits == 0 || w.iaBits > 64 then
    (.fault (.translationAt 0), mem)
  else
    let root := d128RootTableBase g w ttbr
    let startAddr := slttEntryAddress128 g w va root
    if bitsAbove startAddr w.paBits then
      (.fault (.addressSizeAt 0), mem)
    else
      let cfgD := { cfg with d128 := true }
      traverseD128Stage1Hw g w mem va access priv nv1 pan epan cfgD
        ha hdOn haftOn 8 w.disch w.startLevel startAddr

private def traverseD128Stage2 (g : TranslationGranule) (w : D128WalkConfig)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (permCfg : S2PermConfig) :
    Nat → Int → UInt64 → TranslationResult
  | 0, level, _ => .fault (.translationAt level)
  | fuel + 1, level, descAddr =>
      if bitsAbove descAddr w.paBits then .fault (.addressSizeAt level)
      else
        let (lo, hi) := readDescriptor128 mem descAddr
        if !d128DescValid lo then .fault (.translationAt level)
        else
          let skl := d128DescSkl hi
          let effective := level + Int.ofNat skl
          if (g == .g16k || g == .g64k) && skl == 3 then
            .fault (.translationAt level)
          else if effective > 3 then
            .fault (.translationAt level)
          else if effective == 3 then
            if !d128AccessFlag lo then .fault (.accessFlagAt level)
            else
              let attrs := d128LeafAttrs lo hi
              if !checkStage2Permission attrs access priv permCfg then
                .fault (.permissionAt level)
              else
                let base := leafBase128 g level lo
                let tsize := d128TranslationSize g level
                let contiguous := d128ContiguousBit g level false hi
                let csize := if contiguous then d128ContiguousSize g level else 0
                let outBits := tsize + csize
                if contiguous && outBits > w.iaBits then
                  .fault (.translationAt level)
                else
                  let lowMask :=
                    if outBits >= 64 then 0
                    else ((1 : UInt64) <<< UInt64.ofNat outBits) - 1
                  let pa := base ||| (va &&& lowMask)
                  if bitsAbove pa w.paBits then .fault (.addressSizeAt level)
                  else .ok pa attrs
          else
            let tbl := nextTableBase128 g skl lo
            let nextLevel := level + Int.ofNat skl + 1
            let nextAddr := ttEntryAddress128 g nextLevel skl va tbl
            if bitsAbove nextAddr w.paBits then .fault (.addressSizeAt level)
            else
              traverseD128Stage2 g w mem va access priv permCfg
                fuel nextLevel nextAddr

/-- Stage-2 VMSAv9-128 translation with forced S2PIE. -/
def translateStage2AccessD128 (g : TranslationGranule) (vttbr : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (cfg : S2PermConfig) (w : D128WalkConfig) : TranslationResult :=
  if w.startLevel > 3 then .fault (.translationAt 0)
  else if w.iaBits == 0 || w.iaBits > 64 then .fault (.translationAt 0)
  else
    let root := d128RootTableBase g w vttbr
    let startAddr := slttEntryAddress128 g w va root
    if bitsAbove startAddr w.paBits then .fault (.addressSizeAt 0)
    else
      let cfgD := { cfg with d128 := true, s2pie := true }
      traverseD128Stage2 g w mem va access priv cfgD
        8 w.startLevel startAddr

/-- D128 stage-2 walk with FEAT_HAF/HAFDBS/HAFT hardware descriptor updates.
    Descriptor AF bit [10] is set on leaves and, when HAFT=1, on table
    descriptors. D128 stage 2 always uses S2PIE, so descriptor bit [7] is the
    S2 dirty state: with HD=1 a successful write sets bit [7]; with HD=0 a
    write to a clean descriptor raises a stage-2 Permission fault. Returns the
    updated descriptor memory. -/
private def traverseD128Stage2Hw (g : TranslationGranule) (w : D128WalkConfig)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (permCfg : S2PermConfig) (ha hd haft : Bool) :
    Nat → Int → UInt64 → TranslationResult × Memory
  | 0, level, _ => (.fault (.translationAt level), mem)
  | fuel + 1, level, descAddr =>
      if bitsAbove descAddr w.paBits then (.fault (.addressSizeAt level), mem)
      else
        let (lo, hi) := readDescriptor128 mem descAddr
        if !d128DescValid lo then (.fault (.translationAt level), mem)
        else
          let skl := d128DescSkl hi
          let effective := level + Int.ofNat skl
          if (g == .g16k || g == .g64k) && skl == 3 then
            (.fault (.translationAt level), mem)
          else if effective > 3 then
            (.fault (.translationAt level), mem)
          else if effective == 3 then
            if !d128AccessFlag lo && !ha then
              (.fault (.accessFlagAt level), mem)
            else
              let loAF :=
                if !d128AccessFlag lo then lo ||| descriptorAccessFlagBit else lo
              let memAF := if loAF != lo then mem.write64 descAddr loAF else mem
              let attrs := d128LeafAttrs loAF hi
              let isWrite := access == .write || access == .gcsWrite
              let dirty := ((loAF >>> 7) &&& 1) != 0
              if !checkStage2Permission attrs access priv permCfg then
                (.fault (.permissionAt level), memAF)
              else if isWrite && !hd && !dirty then
                (.fault (.permissionAt level), memAF)
              else
                let loFinal :=
                  if hd && isWrite && !dirty then
                    loAF ||| stage2DirtyStateBit
                  else loAF
                let memFinal :=
                  if loFinal != lo then mem.write64 descAddr loFinal else memAF
                let attrsFinal := d128LeafAttrs loFinal hi
                let base := leafBase128 g level loFinal
                let tsize := d128TranslationSize g level
                let contiguous := d128ContiguousBit g level false hi
                let csize := if contiguous then d128ContiguousSize g level else 0
                let outBits := tsize + csize
                if contiguous && outBits > w.iaBits then
                  (.fault (.translationAt level), memFinal)
                else
                  let lowMask :=
                    if outBits >= 64 then 0
                    else ((1 : UInt64) <<< UInt64.ofNat outBits) - 1
                  let pa := base ||| (va &&& lowMask)
                  if bitsAbove pa w.paBits then
                    (.fault (.addressSizeAt level), memFinal)
                  else (.ok pa attrsFinal, memFinal)
          else
            let loAF :=
              if ha && haft && !d128AccessFlag lo then
                lo ||| descriptorAccessFlagBit
              else lo
            let memAF := if loAF != lo then mem.write64 descAddr loAF else mem
            let tbl := nextTableBase128 g skl loAF
            let nextLevel := level + Int.ofNat skl + 1
            let nextAddr := ttEntryAddress128 g nextLevel skl va tbl
            if bitsAbove nextAddr w.paBits then
              (.fault (.addressSizeAt level), memAF)
            else
              traverseD128Stage2Hw g w memAF va access priv permCfg
                ha hd haft fuel nextLevel nextAddr

/-- D128 stage-2 translation with hardware AF/dirty updates driven by
    VTCR_EL2.HA/HD/HAFT. Returns updated descriptor memory. -/
def translateStage2AccessD128WithHwUpdate (g : TranslationGranule)
    (vttbr : UInt64) (mem : Memory) (vtcr : UInt64) (va : UInt64)
    (access : AccessType) (priv : AccessPrivilege) (cfg : S2PermConfig)
    (w : D128WalkConfig) : TranslationResult × Memory :=
  let ha := (vtcr &&& vtcrEl2HaBit) != 0
  let hd := ha && (vtcr &&& vtcrEl2HdBit) != 0
  let haft := ha && (vtcr &&& vtcrEl2HaftBit) != 0
  if !ha then
    (translateStage2AccessD128 g vttbr mem va access priv cfg w, mem)
  else if w.startLevel > 3 then
    (.fault (.translationAt 0), mem)
  else if w.iaBits == 0 || w.iaBits > 64 then
    (.fault (.translationAt 0), mem)
  else
    let root := d128RootTableBase g w vttbr
    let startAddr := slttEntryAddress128 g w va root
    if bitsAbove startAddr w.paBits then
      (.fault (.addressSizeAt 0), mem)
    else
      let cfgD := { cfg with d128 := true, s2pie := true }
      traverseD128Stage2Hw g w mem va access priv cfgD ha hd haft
        8 w.startLevel startAddr

/-- Backward-compatible 4 KiB kernel-read stage-1 translation through EL1 TTBR0. -/
def translate4k (ttbr0El1 : UInt64) (mem : Memory) (va : UInt64) : TranslationResult :=
  translateAccess .g4k ttbr0El1 mem va .read .kernel

inductive MemKind where
  | device | normal
deriving DecidableEq, Repr, Inhabited

/-- Read AttrIndx from a leaf descriptor and decode its MAIR_EL1 byte. -/
def mairByte (mair : UInt64) (attrIdx : Nat) : UInt8 :=
  ((mair >>> UInt64.ofNat (8 * (attrIdx % 8))) &&& 0xFF).toUInt8

def classifyMairByte (b : UInt8) : MemKind :=
  if (b &&& 0xF0) == 0 then .device else .normal

def classifyMemAttr (mair d : UInt64) : MemKind :=
  let a := decodeMemAttributes d
  classifyMairByte (mairByte mair a.attrIndx.toNat)

/-- Convenience predicate for whether SCTLR_EL1.M enables stage-1 translation. -/
def mmuEnabled (sctlrEl1 : UInt64) : Bool := (sctlrEl1 &&& 1) != 0

end Arm64
