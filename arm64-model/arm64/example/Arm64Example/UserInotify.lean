-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! inotify_init1(26)/inotify_add_watch(27)/inotify_rm_watch(28):
    watch masks and validation, event packing and read consumption, create/
    modify/close/move/attrib/delete event delivery, file deletion self/ignored
    lifecycle and nonblocking EAGAIN/EOF handling. -/

def inDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def inConstCheck : Bool :=
  sysInotifyInit1 == 26 && sysInotifyAddWatch == 27 && sysInotifyRmWatch == 28 &&
  inNonblock == 0x800 && inCloexec == 0x80000 &&
  inCreate == 0x100 && inModify == 0x2 && inCloseWrite == 0x8 &&
  inMovedFrom == 0x40 && inMovedTo == 0x80 && inDelete == 0x200 &&
  inDeleteSelf == 0x400 && inIgnored == 0x8000 && inIsdir == 0x40000000 &&
  inOnlydir == 0x01000000 && inMaskAdd == 0x20000000 &&
  inMaskCreate == 0x10000000 && inotifyMaskSupported == 0xF700EFFF &&
  inotifyEventHeaderSize == 16 && inotifyNameAlign == 16 &&
  decodeSyscall (inDecodeState 26 (inNonblock ||| inCloexec) 0 0) ==
    .inotifyInit1 (inNonblock ||| inCloexec) &&
  decodeSyscall (inDecodeState 27 3 0x6000 0x100) ==
    .inotifyAddWatch 3 0x6000 0x100 &&
  decodeSyscall (inDecodeState 28 3 1 0) == .inotifyRmWatch 3 1

theorem inotify_constants_and_decode : inConstCheck = true := by
  native_decide

def inPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def inMem : Memory :=
  let m := Memory.zero
  let m := inPutCStr m 0x6000 "wdir"
  let m := inPutCStr m 0x6010 "wdir/f"
  let m := inPutCStr m 0x6020 "wdir/g"
  let m := inPutCStr m 0x6030 "wdir/sub"
  let m := inPutCStr m 0x6040 "wdir/a.txt"
  let m := inPutCStr m 0x6050 "missing"
  let m := inPutCStr m 0x6060 ""
  let m := inPutCStr m 0x6070 "wdir/sub2"
  let m := fdWriteBytesAt m 0x6800 "hi".toUTF8.toList
  let m := fdWriteBytesAt m 0x6810 "XY".toUTF8.toList
  m

def inTable : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("wdir/a.txt", "abcd".toUTF8.toList)], directories := ["wdir"] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := inMem } } }
  t

private def inMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def inWdAt (t : ProcessTable) (off : UInt64) : UInt32 :=
  (inMemOf t).read32 (0x7000 + off)

private def inMaskAt (t : ProcessTable) (off : UInt64) : UInt32 :=
  (inMemOf t).read32 (0x7000 + off + 4)

private def inCookieAt (t : ProcessTable) (off : UInt64) : UInt32 :=
  (inMemOf t).read32 (0x7000 + off + 8)

private def inLenAt (t : ProcessTable) (off : UInt64) : UInt32 :=
  (inMemOf t).read32 (0x7000 + off + 12)

private def inNameAt (t : ProcessTable) (off : UInt64) (c : UInt8) : Bool :=
  let m := inMemOf t
  let base := 0x7000 + off + 16
  m.read8 base == c && m.read8 (base + 1) == 0

private def inNameSubAt (t : ProcessTable) (off : UInt64) : Bool :=
  let m := inMemOf t
  let base := 0x7000 + off + 16
  m.read8 base == 0x73 && m.read8 (base + 1) == 0x75 &&
    m.read8 (base + 2) == 0x62 && m.read8 (base + 3) == 0

def inCheck : Bool :=
  let t := inTable
  let maskAll : UInt64 :=
    UInt64.ofNat (inCreate ||| inModify ||| inCloseWrite ||| inAttrib |||
      inMovedFrom ||| inMovedTo ||| inDelete).toNat
  -- inotify fd: CLOEXEC/NONBLOCK flags and invalid flag error.
  let (t, rInit) := t.applySyscall 1 (.inotifyInit1 (inNonblock ||| inCloexec))
  let (t, rBadFlags) := t.applySyscall 1 (.inotifyInit1 1)
  let (t, rGetFd) := t.applySyscall 1 (.fcntl 3 fGetFd 0)
  let (t, rGetFl) := t.applySyscall 1 (.fcntl 3 fGetFl 0)
  let (t, rBadFd) := t.applySyscall 1 (.inotifyAddWatch 999 0x6000 0x100)
  let (t, rMissing) := t.applySyscall 1 (.inotifyAddWatch 3 0x6050 0x100)
  let (t, rEmpty) := t.applySyscall 1 (.inotifyAddWatch 3 0x6060 0x100)
  let (t, rBadMask) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 0x1000)
  let (t, rNotDir) := t.applySyscall 1 (.inotifyAddWatch 3 0x6040 (UInt64.ofNat (inOnlydir ||| inCreate).toNat))
  let (t, rAdd) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 maskAll)
  let (t, rDup) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 0x100)
  let (t, rAddMask) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 (maskAll ||| UInt64.ofNat inMaskAdd.toNat))
  let (t, rMaskCreate) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 (maskAll ||| UInt64.ofNat inMaskCreate.toNat))
  let (t, rRmBad) := t.applySyscall 1 (.inotifyRmWatch 3 99)
  let (t, rNonInotifyAdd) := t.applySyscall 1 (.inotifyAddWatch 0 0x6000 0x100)
  let (t, rNonInotifyRm) := t.applySyscall 1 (.inotifyRmWatch 0 1)
  -- Create/write/close emits CREATE, MODIFY, CLOSE_WRITE for "f".
  let (t, rOpen) := t.applySyscall 1 (.openat atFdcwd 0x6010 (oCreat ||| oRdwr) 420)
  let (t, rWrite) := t.applySyscall 1 (.write 4 0x6800 2)
  let (t, rClose) := t.applySyscall 1 (.close 4)
  let (t, rRead1) := t.applySyscall 1 (.read 3 0x7000 256)
  let ev1Wd := inWdAt t 0
  let ev1Mask := inMaskAt t 0
  let ev1Len := inLenAt t 0
  let ev1Name := inNameAt t 0 0x66
  let ev2Wd := inWdAt t 32
  let ev2Mask := inMaskAt t 32
  let ev2Len := inLenAt t 32
  let ev2Name := inNameAt t 32 0x66
  let ev3Wd := inWdAt t 64
  let ev3Mask := inMaskAt t 64
  let ev3Name := inNameAt t 64 0x66
  -- Rename emits MOVED_FROM/MOVED_TO with the same nonzero cookie.
  let (t, rRen) := t.applySyscall 1 (.renameat atFdcwd 0x6010 atFdcwd 0x6020)
  let (t, rRead2) := t.applySyscall 1 (.read 3 0x7000 256)
  let mv1Mask := inMaskAt t 0
  let mv1Cookie := inCookieAt t 0
  let mv1Name := inNameAt t 0 0x66
  let mv2Mask := inMaskAt t 32
  let mv2Cookie := inCookieAt t 32
  let mv2Name := inNameAt t 32 0x67
  -- Chmod emits ATTRIB for "g".
  let (t, rChmod) := t.applySyscall 1 (.fchmodat atFdcwd 0x6020 384)
  let (t, rRead3) := t.applySyscall 1 (.read 3 0x7000 256)
  let chMask := inMaskAt t 0
  let chLen := inLenAt t 0
  let chName := inNameAt t 0 0x67
  -- Unlink file emits DELETE for "g".
  let (t, rUnlink) := t.applySyscall 1 (.unlinkat atFdcwd 0x6020 0)
  let (t, rRead4) := t.applySyscall 1 (.read 3 0x7000 256)
  let deMask := inMaskAt t 0
  let deName := inNameAt t 0 0x67
  -- mkdir/rmdir emit CREATE|ISDIR and DELETE|ISDIR.
  let (t, rMkdir) := t.applySyscall 1 (.mkdirat atFdcwd 0x6030 493)
  let (t, rRead5) := t.applySyscall 1 (.read 3 0x7000 256)
  let mkMask := inMaskAt t 0
  let mkName := inNameSubAt t 0
  let (t, rRmdir) := t.applySyscall 1 (.unlinkat atFdcwd 0x6030 atRemoveDir)
  let (t, rRead6) := t.applySyscall 1 (.read 3 0x7000 256)
  let rmMask := inMaskAt t 0
  let rmName := inNameSubAt t 0
  -- rm_watch returns 0 and queues IN_IGNORED with length 0.
  let (t, rRm) := t.applySyscall 1 (.inotifyRmWatch 3 1)
  let (t, rRead7) := t.applySyscall 1 (.read 3 0x7000 256)
  let igWd := inWdAt t 0
  let igMask := inMaskAt t 0
  let igLen := inLenAt t 0
  -- Direct file watch receives name-less MODIFY/ATTRIB and delete_self/ignored.
  let fileMask : UInt64 := UInt64.ofNat (inModify ||| inAttrib ||| inDeleteSelf).toNat
  let (t, rAddFile) := t.applySyscall 1 (.inotifyAddWatch 3 0x6040 fileMask)
  let (t, rOpenA) := t.applySyscall 1 (.openat atFdcwd 0x6040 oRdwr 0)
  let (t, rWriteA) := t.applySyscall 1 (.write 4 0x6810 2)
  let (t, rCloseA) := t.applySyscall 1 (.close 4)
  let (t, rRead8) := t.applySyscall 1 (.read 3 0x7000 256)
  let fmMask := inMaskAt t 0
  let fmLen := inLenAt t 0
  let (t, rOpenB) := t.applySyscall 1 (.openat atFdcwd 0x6040 oRdwr 0)
  let (t, rChmodFd) := t.applySyscall 1 (.fchmod 4 416)
  let (t, rRead9) := t.applySyscall 1 (.read 3 0x7000 256)
  let faMask := inMaskAt t 0
  let faLen := inLenAt t 0
  let (t, rCloseB) := t.applySyscall 1 (.close 4)
  let (t, rUnlinkA) := t.applySyscall 1 (.unlinkat atFdcwd 0x6040 0)
  let (t, rRead10) := t.applySyscall 1 (.read 3 0x7000 256)
  let dlAttrib := inMaskAt t 0
  let dlSelf := inMaskAt t 16
  let dlIgnored := inMaskAt t 32
  let dlWd := inWdAt t 32
  let (t, rRmGone) := t.applySyscall 1 (.inotifyRmWatch 3 2)
  -- Empty queue EAGAIN and too-small buffer EINVAL.
  let (t, rEmptyRead) := t.applySyscall 1 (.read 3 0x7000 64)
  let (t, rAddAgain) := t.applySyscall 1 (.inotifyAddWatch 3 0x6000 0x100)
  let (t, rMkdir2) := t.applySyscall 1 (.mkdirat atFdcwd 0x6070 493)
  let (t, rSmallRead) := t.applySyscall 1 (.read 3 0x7000 8)
  let (t, rRead11) := t.applySyscall 1 (.read 3 0x7000 256)
  rInit == 3 && rBadFlags == errnoValue einval &&
  rGetFd == fdCloexec && rGetFl == (oRdonly ||| oNonblock) &&
  rBadFd == errnoValue ebadf && rMissing == errnoValue enoent &&
  rEmpty == errnoValue enoent && rBadMask == errnoValue einval &&
  rNotDir == errnoValue enotdir &&
  rAdd == 1 && rDup == 1 && rAddMask == 1 &&
  rMaskCreate == errnoValue eexist && rRmBad == errnoValue einval &&
  rNonInotifyAdd == errnoValue einval && rNonInotifyRm == errnoValue einval &&
  rOpen == 4 && rWrite == 2 && rClose == 0 &&
  rRead1 == 96 && ev1Wd == 1 && ev1Mask == inCreate && ev1Len == 16 && ev1Name &&
  ev2Wd == 1 && ev2Mask == inModify && ev2Len == 16 && ev2Name &&
  ev3Wd == 1 && ev3Mask == inCloseWrite && ev3Name &&
  rRen == 0 && rRead2 == 64 &&
  mv1Mask == inMovedFrom && mv1Cookie == 1 && mv1Name &&
  mv2Mask == inMovedTo && mv2Cookie == 1 && mv2Name &&
  rChmod == 0 && rRead3 == 32 && chMask == inAttrib && chLen == 16 && chName &&
  rUnlink == 0 && rRead4 == 32 && deMask == inDelete && deName &&
  rMkdir == 0 && rRead5 == 32 && mkMask == (inCreate ||| inIsdir) && mkName &&
  rRmdir == 0 && rRead6 == 32 && rmMask == (inDelete ||| inIsdir) && rmName &&
  rRm == 0 && rRead7 == 16 && igWd == 1 && igMask == inIgnored && igLen == 0 &&
  rAddFile == 2 && rOpenA == 4 && rWriteA == 2 && rCloseA == 0 &&
  rRead8 == 16 && fmMask == inModify && fmLen == 0 &&
  rOpenB == 4 && rChmodFd == 0 && rRead9 == 16 && faMask == inAttrib && faLen == 0 &&
  rCloseB == 0 && rUnlinkA == 0 && rRead10 == 48 &&
  dlAttrib == inAttrib && dlSelf == inDeleteSelf && dlIgnored == inIgnored &&
  dlWd == 2 && rRmGone == errnoValue einval &&
  rEmptyRead == errnoValue eagain && rAddAgain == 3 && rMkdir2 == 0 &&
  rSmallRead == errnoValue einval && rRead11 == 32

theorem inotify_semantics : inCheck = true := by
  native_decide
