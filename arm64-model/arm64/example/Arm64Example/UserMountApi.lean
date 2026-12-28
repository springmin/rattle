-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! New mount API core: open_tree/fspick path fds, fsopen/fsconfig context
    validation and options/create/reconfigure, fsmount mount fd creation,
    move_mount attaching a mount, and mount_setattr attribute updates. -/

def mouDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def mouConstCheck : Bool :=
  sysOpenTree == 428 && sysMoveMount == 429 && sysFsopen == 430 &&
  sysFsconfig == 431 && sysFsmount == 432 && sysFspick == 433 &&
  sysMountSetattr == 442 && openTreeClone == 1 &&
  openTreeCloexec == 0x80000 && moveMountFEmptyPath == 4 &&
  moveMountTEmptyPath == 0x40 && fsopenCloexec == 1 &&
  fspickSupportedFlagsMask == 15 && fsconfigMaxCmd == 8 &&
  mountAttrNodev == 4 && mountAttrSupportedMask == 0x2000FF &&
  mountSetattrSizeVer0 == 32 && msShared == 0x100000 &&
  decodeSyscall (mouDecodeState 428 0 0x6100 0) == .openTree 0 0x6100 0 &&
  decodeSyscall (mouDecodeState 429 3 0x60F0 0) ==
    .moveMount 3 0x60F0 0 0 0 &&
  decodeSyscall (mouDecodeState 430 0x6000 0 0) == .fsopen 0x6000 0 &&
  decodeSyscall (mouDecodeState 431 3 0 0) == .fsconfig 3 0 0 0 0 &&
  decodeSyscall (mouDecodeState 432 3 0 4) == .fsmount 3 0 4 &&
  decodeSyscall (mouDecodeState 433 0 0x6100 0) == .fspick 0 0x6100 0 &&
  decodeSyscall (mouDecodeState 442 0 0x6100 0) ==
    .mountSetattr 0 0x6100 0 0 0

theorem mount_api_constants_and_decode : mouConstCheck = true := by
  native_decide

def mouPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def mouMemory : Memory :=
  let m := Memory.zero
  let m := mouPutCStr m 0x6000 "tmpfs"
  let m := mouPutCStr m 0x60F0 ""
  let m := mouPutCStr m 0x6100 "/"
  let m := mouPutCStr m 0x6200 "/missing"
  let m := mouPutCStr m 0x6600 "size"
  let m := mouPutCStr m 0x6620 "1024"
  let m := (m.write64 0x6300 1).write64 0x6308 4
  let m := (m.write64 0x6310 0).write64 0x6318 0
  let m := (m.write64 0x6340 0).write64 0x6348 1
  let m := (m.write64 0x6350 0).write64 0x6358 0
  let m := (m.write64 0x6380 1).write64 0x6388 1
  let m := (m.write64 0x6390 0).write64 0x6398 0
  let m := (m.write64 0x63C0 0x100000).write64 0x63C8 0
  let m := (m.write64 0x63D0 0).write64 0x63D8 0
  let m := (m.write64 0x6400 0x40).write64 0x6408 0
  let m := (m.write64 0x6410 0).write64 0x6418 0
  let m := (m.write64 0x6440 0).write64 0x6448 0
  let m := (m.write64 0x6450 1).write64 0x6458 0
  let m := (m.write64 0x6480 0).write64 0x6488 0
  let m := (m.write64 0x6490 0).write64 0x6498 5
  let m := (m.write64 0x64C0 0).write64 0x64C8 0
  let m := (m.write64 0x64D0 msShared).write64 0x64D8 0
  m.write64 0x6500 0x10

def mouTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mouMemory } } }
  t

def mouFdKind? (t : ProcessTable) (fd : UInt64) : Option FdKind :=
  match (t.find? 1).bind (fun p => p.fds.lookup fd) with
  | some e => some e.kind
  | none => none

def mouCheck : Bool :=
  let t := mouTable
  -- open_tree
  let (tOpen, rOpen) := t.applySyscall 1 (.openTree atFdcwd 0x6100 0)
  let (tOpenClone, rOpenClone) := t.applySyscall 1
    (.openTree atFdcwd 0x6100 openTreeClone)
  let (tOpenCloexec, rOpenCloexec) := t.applySyscall 1
    (.openTree atFdcwd 0x6100 openTreeCloexec)
  let (_, rOpenBadFlags) := t.applySyscall 1 (.openTree atFdcwd 0x6100 8)
  let (_, rOpenNull) := t.applySyscall 1 (.openTree atFdcwd 0 0)
  let (_, rOpenMissing) := t.applySyscall 1 (.openTree atFdcwd 0x6200 0)
  let openOk := rOpen == 3 && mouFdKind? tOpen 3 == some (.mount 1) &&
    match tOpen.mountFind? 1 with
    | some m => m.sourcePath == "." && !m.clone && !m.attached
    | none => false
  let openCloneOk := rOpenClone == 3 &&
    match tOpenClone.mountFind? 1 with
    | some m => m.clone
    | none => false
  let openCloexecOk :=
    match (tOpenCloexec.find? 1).bind (fun p => p.fds.lookup 3) with
    | some e => e.cloexec
    | none => false
  -- fsopen
  let (tFs, rFs) := t.applySyscall 1 (.fsopen 0x6000 0)
  let (tFsCloexec, _) := t.applySyscall 1 (.fsopen 0x6000 fsopenCloexec)
  let (_, rFsBadFlags) := t.applySyscall 1 (.fsopen 0x6000 2)
  let (_, rFsNull) := t.applySyscall 1 (.fsopen 0 0)
  let (_, rFsEmpty) := t.applySyscall 1 (.fsopen 0x60F0 0)
  let fsOk := rFs == 3 && mouFdKind? tFs 3 == some (.fsContext 1) &&
    match tFs.fsContextFind? 1 with
    | some c => c.fsType == "tmpfs" && c.optionCount == 0 && !c.created
    | none => false
  let fsCloexecOk :=
    match (tFsCloexec.find? 1).bind (fun p => p.fds.lookup 3) with
    | some e => e.cloexec
    | none => false
  -- fsconfig options
  let (tFlag, rFlag) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetFlag 0x6600 0 0)
  let (tString, rString) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetString 0x6600 0x6620 0)
  let (_, rStringNullValue) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetString 0x6600 0 0)
  let (_, rStringNullKey) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetString 0 0x6620 0)
  let (_, rStringBadAux) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetString 0x6600 0x6620 1)
  let (tBinary, rBinary) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetBinary 0x6600 0x6620 4)
  let (_, rBinaryZeroLen) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetBinary 0x6600 0x6620 0)
  let (tPath, rPath) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetPath 0x6600 0x6620 99)
  let (tPathEmpty, rPathEmpty) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetPathEmpty 0x6600 0x6620 0)
  let (tSetFd, rSetFd) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetFd 0x6600 0 3)
  let (_, rSetFdBadAux) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetFd 0x6600 0 99)
  let (_, rSetFdNonNull) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigSetFd 0x6600 0x6620 3)
  let (tCreated, rCreate) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigCmdCreate 0 0 0)
  let (_, rCreateBad) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigCmdCreate 0x6600 0 0)
  let (tReconfig, rReconfig) := tFs.applySyscall 1
    (.fsconfig 3 fsconfigCmdReconfigure 0 0 0)
  let (_, rBadCmd) := tFs.applySyscall 1 (.fsconfig 3 9 0 0 0)
  let (_, rWrongFd) := tFs.applySyscall 1
    (.fsconfig 0 fsconfigSetFlag 0x6600 0 0)
  let (_, rMissingFd) := tFs.applySyscall 1
    (.fsconfig 99 fsconfigSetFlag 0x6600 0 0)
  let optCountOne (t' : ProcessTable) :=
    match t'.fsContextFind? 1 with | some c => c.optionCount == 1 | none => false
  let fsConfigOk := rFlag == 0 && optCountOne tFlag &&
    rString == 0 && optCountOne tString &&
    rStringNullValue == errnoValue efault &&
    rStringNullKey == errnoValue einval &&
    rStringBadAux == errnoValue einval &&
    rBinary == 0 && optCountOne tBinary &&
    rBinaryZeroLen == errnoValue einval &&
    rPath == 0 && optCountOne tPath &&
    rPathEmpty == 0 && optCountOne tPathEmpty &&
    rSetFd == 0 && optCountOne tSetFd &&
    rSetFdBadAux == errnoValue ebadf &&
    rSetFdNonNull == errnoValue einval &&
    rCreate == 0 &&
    (match tCreated.fsContextFind? 1 with | some c => c.created | none => false) &&
    rCreateBad == errnoValue einval && rReconfig == 0 &&
    (match tReconfig.fsContextFind? 1 with | some c => c.reconfigured | none => false) &&
    rBadCmd == errnoValue einval && rWrongFd == errnoValue ebadf &&
    rMissingFd == errnoValue ebadf
  -- fsmount
  let (_, rMountBeforeCreate) := tFs.applySyscall 1
    (.fsmount 3 0 mountAttrNodev)
  let (tMount, rMount) := tCreated.applySyscall 1
    (.fsmount 3 0 mountAttrNodev)
  let (_, rMountBadFlags) := tCreated.applySyscall 1 (.fsmount 3 2 0)
  let (_, rMountBadAttr) := tCreated.applySyscall 1
    (.fsmount 3 0 0x100000)
  let (_, rMountWrongFd) := tCreated.applySyscall 1 (.fsmount 0 0 0)
  let (_, rMountMissingFd) := tCreated.applySyscall 1 (.fsmount 99 0 0)
  let mountOk := rMount == 4 && mouFdKind? tMount 4 == some (.mount 1) &&
    match tMount.mountFind? 1 with
    | some m => m.fsType == "tmpfs" && m.mountAttr == mountAttrNodev &&
        m.contextId == 1 && !m.attached
    | none => false
  -- fspick
  let (tPick, rPick) := t.applySyscall 1 (.fspick atFdcwd 0x6100 0)
  let (_, rPickBadFlags) := t.applySyscall 1 (.fspick atFdcwd 0x6100 16)
  let (_, rPickNull) := t.applySyscall 1 (.fspick atFdcwd 0 0)
  let (_, rPickMissing) := t.applySyscall 1 (.fspick atFdcwd 0x6200 0)
  let pickOk := rPick == 3 && mouFdKind? tPick 3 == some (.fsContext 1) &&
    match tPick.fsContextFind? 1 with
    | some c => c.pickedPath == "." && !c.created
    | none => false
  -- move_mount
  let (tMove, rMove) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 atFdcwd 0x6100 moveMountFEmptyPath)
  let (tMoveFromPath, rMoveFromPath) := tMove.applySyscall 1
    (.moveMount atFdcwd 0x6100 atFdcwd 0x6100 0)
  let (_, rMoveBadFlags) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 atFdcwd 0x6100 4096)
  let (_, rMoveNoEmpty) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 atFdcwd 0x6100 0)
  let (_, rMoveBadFd) := tMount.applySyscall 1
    (.moveMount 99 0x60F0 atFdcwd 0x6100 moveMountFEmptyPath)
  let (_, rMoveWrongFd) := tMount.applySyscall 1
    (.moveMount 3 0x60F0 atFdcwd 0x6100 moveMountFEmptyPath)
  let (_, rMoveNoAttached) := tMount.applySyscall 1
    (.moveMount atFdcwd 0x6200 atFdcwd 0x6100 0)
  let (_, rMoveMissingTarget) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 atFdcwd 0x6200 moveMountFEmptyPath)
  let (tMoveEmpty, rMoveEmpty) := tOpen.applySyscall 1
    (.moveMount 3 0x60F0 3 0x60F0
      (moveMountFEmptyPath ||| moveMountTEmptyPath))
  let (_, rMoveEmptyZero) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 4 0x60F0
      (moveMountFEmptyPath ||| moveMountTEmptyPath))
  let moveOk := rMove == 0 &&
    match tMove.mountFind? 1 with
    | some m => m.attached && m.attachedPath == "."
    | none => false
  let moveFromPathOk := rMoveFromPath == 0 &&
    match tMoveFromPath.mountFind? 1 with
    | some m => m.attached && m.attachedPath == "."
    | none => false
  let moveEmptyOk := rMoveEmpty == 0 &&
    match tMoveEmpty.mountFind? 1 with
    | some m => m.attached && m.attachedPath == "."
    | none => false
  -- mount_setattr
  let (tAttr, rAttr) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6300 32)
  let (tClear, rClear) := tAttr.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6340 32)
  let (tProp, rProp) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x64C0 32)
  let (tNoatime, rNoatime) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6500 32)
  let (_, rAttrOverlap) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6380 32)
  let (_, rAttrBadBits) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x63C0 32)
  let (_, rAttrBadAtime) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6400 32)
  let (_, rAttrBadProp) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6440 32)
  let (_, rAttrBadUserns) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6480 32)
  let (_, rAttrSmall) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0x6300 31)
  let (_, rAttrNull) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 0 0 32)
  let (_, rAttrBadFlags) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6100 1 0x6300 32)
  let (_, rAttrNoMount) := tMove.applySyscall 1
    (.mountSetattr atFdcwd 0x6200 0 0x6300 32)
  let (tAttrEmpty, rAttrEmpty) := tMount.applySyscall 1
    (.mountSetattr 4 0x60F0 atEmptyPath 0x6300 32)
  let (_, rAttrEmptyNoFlag) := tMount.applySyscall 1
    (.mountSetattr 4 0x60F0 0 0x6300 32)
  let (_, rAttrEmptyMissing) := tMount.applySyscall 1
    (.mountSetattr 99 0x60F0 atEmptyPath 0x6300 32)
  let (_, rAttrEmptyWrong) := tMount.applySyscall 1
    (.mountSetattr 3 0x60F0 atEmptyPath 0x6300 32)
  let attrOf (t' : ProcessTable) :=
    match t'.mountFind? 1 with | some m => some (m.mountAttr, m.propagation) | none => none
  rOpen == 3 && openOk && rOpenClone == 3 && openCloneOk &&
  rOpenCloexec == 3 && openCloexecOk &&
  rOpenBadFlags == errnoValue einval && rOpenNull == errnoValue efault &&
  rOpenMissing == errnoValue enoent &&
  rFs == 3 && fsOk && rFsBadFlags == errnoValue einval &&
  rFsNull == errnoValue efault && rFsEmpty == errnoValue einval &&
  fsCloexecOk && fsConfigOk &&
  rMountBeforeCreate == errnoValue einval &&
  rMount == 4 && mountOk && rMountBadFlags == errnoValue einval &&
  rMountBadAttr == errnoValue einval &&
  rMountWrongFd == errnoValue ebadf &&
  rMountMissingFd == errnoValue ebadf &&
  rPick == 3 && pickOk && rPickBadFlags == errnoValue einval &&
  rPickNull == errnoValue efault && rPickMissing == errnoValue enoent &&
  rMove == 0 && moveOk && rMoveFromPath == 0 && moveFromPathOk &&
  rMoveBadFlags == errnoValue einval && rMoveNoEmpty == errnoValue enoent &&
  rMoveBadFd == errnoValue ebadf && rMoveWrongFd == errnoValue einval &&
  rMoveNoAttached == errnoValue einval &&
  rMoveMissingTarget == errnoValue enoent &&
  rMoveEmpty == 0 && moveEmptyOk && rMoveEmptyZero == errnoValue enoent &&
  rAttr == 0 && attrOf tAttr == some (mountAttrRdonly, 0) &&
  rClear == 0 && attrOf tClear == some (0, 0) &&
  rProp == 0 && attrOf tProp == some (mountAttrNodev, msShared) &&
  rNoatime == 0 && attrOf tNoatime == some (20, 0) &&
  rAttrOverlap == errnoValue einval &&
  rAttrBadBits == errnoValue einval &&
  rAttrBadAtime == errnoValue einval &&
  rAttrBadProp == errnoValue einval &&
  rAttrBadUserns == errnoValue einval &&
  rAttrSmall == errnoValue einval && rAttrNull == errnoValue efault &&
  rAttrBadFlags == errnoValue einval &&
  rAttrNoMount == errnoValue einval &&
  rAttrEmpty == 0 && attrOf tAttrEmpty == some (mountAttrRdonly, 0) &&
  rAttrEmptyNoFlag == errnoValue enoent &&
  rAttrEmptyMissing == errnoValue ebadf &&
  rAttrEmptyWrong == errnoValue einval

theorem mount_api_core_semantics : mouCheck = true := by
  native_decide
