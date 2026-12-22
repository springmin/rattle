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
def vtcrEl2AssuredOnlyBit : UInt64 := (1 : UInt64) <<< 34
def vtcrEl2S2pieBit : UInt64 := (1 : UInt64) <<< 36
def vtcrEl2S2poeBit : UInt64 := (1 : UInt64) <<< 37
def vtcrEl2GcshBit : UInt64 := (1 : UInt64) <<< 40
def stage2AssuredOnlyBit : UInt64 := (1 : UInt64) <<< 58
def stage1AssuredBit : UInt64 := (1 : UInt64) <<< 52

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
  if !cfg.pie then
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
    let poIdx := ((d >>> 60) &&& 7).toNat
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
deriving DecidableEq, Repr, Inhabited

def S2PermConfig.make (pien : Bool) (vtcr s2pir s2por : UInt64) : S2PermConfig :=
  let pie := (vtcr &&& vtcrEl2S2pieBit) != 0
  { s2pie := pie
    s2poe := pie && (vtcr &&& vtcrEl2S2poeBit) != 0
    s2pir := if pien then s2pir else 0
    s2por := if pien then s2por else 0 }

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
  if !cfg.s2pie then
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
        let pa := (d &&& outputAddrMask last) ||| (va &&& (((1 : UInt64) <<< UInt64.ofNat last) - 1))
        .ok pa (leafAttrs d)
  | shift :: rest, table =>
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then .fault .invalidDescriptor
      else if descIsTable d then
        traverseStage2 mem va offsetBits indexBits access priv cfg false rest (descTableAddr d offsetBits)
      else if isRoot then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkStage2Permission d access priv cfg then .fault .permission
      else
        let pa := (d &&& outputAddrMask shift) ||| (va &&& (((1 : UInt64) <<< UInt64.ofNat shift) - 1))
        .ok pa (leafAttrs d)

/-- Generic stage-2 translation for 4 KiB, 16 KiB and 64 KiB granules with
    FEAT_S2PIE/S2POE controls. -/
def translateStage2Access (g : TranslationGranule) (vttbrEl2 : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (cfg : S2PermConfig) : TranslationResult :=
  let (offsetBits, indexBits, shifts) := granuleGeometry g
  let root := vttbrEl2 &&& outputAddrMask offsetBits
  traverseStage2 mem va offsetBits indexBits access priv cfg true shifts root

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
        let pa := (d &&& outputAddrMask last) ||| (va &&& (((1 : UInt64) <<< UInt64.ofNat last) - 1))
        .ok pa (leafAttrs d)
  | shift :: rest, table =>
      let d := readDescriptor mem table (tableIndex va indexBits shift)
      if !descValid d then .fault .invalidDescriptor
      else if descIsTable d then
        traverse mem va offsetBits indexBits access priv nv1 pan epan false cfg rest (descTableAddr d offsetBits)
      else if isRoot then .fault .invalidDescriptor
      else if !descAccessFlag d then .fault .accessFlag
      else if !checkPermissionFull d access priv nv1 pan epan cfg then .fault .permission
      else
        let pa := (d &&& outputAddrMask shift) ||| (va &&& (((1 : UInt64) <<< UInt64.ofNat shift) - 1))
        .ok pa (leafAttrs d)

/-- Generic stage-1 translation for 4 KiB, 16 KiB and 64 KiB granules, with
    FEAT_NV1 stage-1 permission interpretation and FEAT_PAN/PAN3 gates. -/
def translateAccessWithConfig (g : TranslationGranule) (ttbr0El1 : UInt64)
    (mem : Memory) (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (nv1 pan epan : Bool) (cfg : S1PermConfig) : TranslationResult :=
  let (offsetBits, indexBits, shifts) := granuleGeometry g
  let root := ttbr0El1 &&& outputAddrMask offsetBits
  traverse mem va offsetBits indexBits access priv nv1 pan epan true cfg shifts root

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
