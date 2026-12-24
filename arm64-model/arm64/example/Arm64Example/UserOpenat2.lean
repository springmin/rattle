-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! openat2(437): struct open_how size/fields, open flags/mode validation,
    resolve flags (NO_SYMLINKS/BENEATH/IN_ROOT), dirfd-relative paths and
    creation. -/

def oa2DecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def oa2ConstCheck : Bool :=
  sysOpenat2 == 437 && openHowSize == 24 &&
  resolveNoXdev == 0x01 && resolveNoMagiclinks == 0x02 &&
  resolveNoSymlinks == 0x04 && resolveBeneath == 0x08 &&
  resolveInRoot == 0x10 && resolveCached == 0x20 &&
  resolveSupportedFlagsMask == 0x3F &&
  e2big == 7 && exdev == 18 &&
  decodeSyscall (oa2DecodeState 437 atFdcwd 0x6000 0x6100 24) ==
    .openat2 atFdcwd 0x6000 0x6100 24

theorem openat2_constants_and_decode : oa2ConstCheck = true := by
  native_decide

def oa2PutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def oa2WriteHow (m : Memory) (addr flags mode resolve : UInt64) : Memory :=
  let m := m.write64 addr flags
  let m := m.write64 (addr + 8) mode
  m.write64 (addr + 16) resolve

def oa2Mem : Memory :=
  let m := Memory.zero
  let m := oa2PutCStr m 0x6000 "file.txt"
  let m := oa2PutCStr m 0x6010 "dir/inner.txt"
  let m := oa2PutCStr m 0x6020 "dir"
  let m := oa2PutCStr m 0x6030 "link"
  let m := oa2PutCStr m 0x6040 "missing"
  let m := oa2PutCStr m 0x6050 "new.txt"
  let m := oa2PutCStr m 0x6060 "inner.txt"
  let m := oa2PutCStr m 0x6070 "../file.txt"
  let m := oa2PutCStr m 0x6080 "/inner.txt"
  let m := oa2PutCStr m 0x6090 "/file.txt"
  let m := oa2WriteHow m 0x6100 oRdonly 0 0
  let m := oa2WriteHow m 0x6120 (oCreat ||| oRdwr) 0x1A0 0
  let m := oa2WriteHow m 0x6140 0x80000000 0 0
  let m := oa2WriteHow m 0x6160 oRdonly 0x1A4 0
  let m := oa2WriteHow m 0x6180 oRdonly 0 0x1000
  let m := oa2WriteHow m 0x61A0 oRdonly 0 resolveNoSymlinks
  let m := oa2WriteHow m 0x61C0 oRdonly 0 resolveBeneath
  let m := oa2WriteHow m 0x61E0 oRdonly 0 resolveInRoot
  let m := oa2WriteHow m 0x6200 oRdonly 0 (resolveBeneath ||| resolveInRoot)
  m

def oa2Table : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("file.txt", [1, 2, 3]), ("dir/inner.txt", [4, 5])],
      directories := ["dir"],
      symlinks := [("link", "file.txt")] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := oa2Mem } } }
  t

private def oa2FdPath? (t : ProcessTable) (fd : UInt64) : Option String :=
  match t.find? 1 with
  | none => none
  | some p =>
      match p.fds.lookup fd with
      | none => none
      | some entry =>
          match entry.kind with
          | .file fileId => (t.openFiles.lookup fileId).map (fun d => d.path)
          | _ => none

def oa2SemanticsCheck : Bool :=
  let t := oa2Table
  let (_, rNullHow) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0 24)
  let (_, rNullPath) := t.applySyscall 1 (.openat2 atFdcwd 0 0x6100 24)
  let (_, rSmall) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6100 16)
  let (_, rBig) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6100 32)
  let (_, rBadFlag) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6140 24)
  let (_, rMode) := t.applySyscall 1 (.openat2 atFdcwd 0x6050 0x6160 24)
  let (_, rBadRes) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6180 24)
  let (_, rBoth) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6200 24)
  let (_, rMissing) := t.applySyscall 1 (.openat2 atFdcwd 0x6040 0x6100 24)
  let (tNormal, rNormal) := t.applySyscall 1 (.openat2 atFdcwd 0x6000 0x6100 24)
  let (tCreat, rCreat) := t.applySyscall 1 (.openat2 atFdcwd 0x6050 0x6120 24)
  let (tFollow, rFollow) := t.applySyscall 1 (.openat2 atFdcwd 0x6030 0x6100 24)
  let (_, rNoSym) := t.applySyscall 1 (.openat2 atFdcwd 0x6030 0x61A0 24)
  let (_, rBeneathAbs) := t.applySyscall 1 (.openat2 atFdcwd 0x6090 0x61C0 24)
  let (tDir, fdDir) := t.applySyscall 1 (.openat atFdcwd 0x6020 oRdonly 0)
  let (tRel, rRel) := tDir.applySyscall 1 (.openat2 fdDir 0x6060 0x6100 24)
  let (tBeneath, rBeneath) := tDir.applySyscall 1 (.openat2 fdDir 0x6060 0x61C0 24)
  let (_, rEscape) := tDir.applySyscall 1 (.openat2 fdDir 0x6070 0x61C0 24)
  let (tInRoot, rInRoot) := tDir.applySyscall 1 (.openat2 fdDir 0x6080 0x61E0 24)
  let (_, rBadFd) := tDir.applySyscall 1 (.openat2 999 0x6060 0x6100 24)
  let (_, rNonDir) := tNormal.applySyscall 1 (.openat2 3 0x6060 0x6100 24)
  rNullHow == errnoValue efault && rNullPath == errnoValue efault &&
  rSmall == errnoValue einval && rBig == errnoValue e2big &&
  rBadFlag == errnoValue einval && rMode == errnoValue einval &&
  rBadRes == errnoValue einval && rBoth == errnoValue einval &&
  rMissing == errnoValue enoent &&
  rNormal == 3 && oa2FdPath? tNormal 3 == some "file.txt" &&
  rCreat == 3 && oa2FdPath? tCreat 3 == some "new.txt" &&
  tCreat.fsFind? "new.txt" == some [] &&
  tCreat.modeOf "new.txt" false == 0x1A0 &&
  rFollow == 3 && oa2FdPath? tFollow 3 == some "file.txt" &&
  rNoSym == errnoValue eloop && rBeneathAbs == errnoValue exdev &&
  fdDir == 3 && rRel == 4 &&
  oa2FdPath? tRel 4 == some "dir/inner.txt" &&
  rBeneath == 4 && oa2FdPath? tBeneath 4 == some "dir/inner.txt" &&
  rEscape == errnoValue exdev &&
  rInRoot == 4 && oa2FdPath? tInRoot 4 == some "dir/inner.txt" &&
  rBadFd == errnoValue ebadf && rNonDir == errnoValue enotdir

theorem openat2_semantics : oa2SemanticsCheck = true := by
  native_decide
