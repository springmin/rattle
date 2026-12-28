-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! flock(32): shared/exclusive locks on open file descriptions, conflict
    EAGAIN with LOCK_NB, dup-shared owner conversion/unlock, shared/shared
    coexistence and invalid-operation/fd validation. -/

def flockDecodeState (nr fd op : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) fd
      |>.set (x 1) op }

def flockConstCheck : Bool :=
  sysFlock == 32 && lockSh == 1 && lockEx == 2 && lockNb == 4 &&
  lockUn == 8 && flockModeMask == 11 && flockSupportedMask == 15 &&
  decodeSyscall (flockDecodeState 32 3 (lockEx ||| lockNb)) ==
    .flock 3 (lockEx ||| lockNb)

theorem flock_constants_and_decode : flockConstCheck = true := by
  native_decide

def flockPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def flockSetup : ProcessTable :=
  let m := flockPutCStr Memory.zero 0x6000 "lock.txt"
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  { t1 with filesystem := [("lock.txt", [])] }

def flockCheck : Bool :=
  let t := flockSetup
  let (t1, fdA) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t2, fdB) := t1.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t3, fdDup) := t2.applySyscall 1 (.fcntl fdA fDupFd 0)
  let (t4, rEx) := t3.applySyscall 1 (.flock fdA (lockEx ||| lockNb))
  let (_, rShConflict) := t4.applySyscall 1 (.flock fdB (lockSh ||| lockNb))
  let (_, rExConflict) := t4.applySyscall 1 (.flock fdB (lockEx ||| lockNb))
  -- Dup shares the open file description: same owner converts EX -> SH.
  let (t5, rDupSh) := t4.applySyscall 1 (.flock fdDup (lockSh ||| lockNb))
  let (_, rExVsDupSh) := t5.applySyscall 1 (.flock fdB (lockEx ||| lockNb))
  -- Unlocking fdA releases the shared description lock held by dup.
  let (t6, rUnA) := t5.applySyscall 1 (.flock fdA lockUn)
  let (t7, rExB) := t6.applySyscall 1 (.flock fdB (lockEx ||| lockNb))
  let (_, rShVsEx) := t7.applySyscall 1 (.flock fdA (lockSh ||| lockNb))
  let (t8, rUnB) := t7.applySyscall 1 (.flock fdB lockUn)
  let (t9, rShA) := t8.applySyscall 1 (.flock fdA (lockSh ||| lockNb))
  let (t10, rShB) := t9.applySyscall 1 (.flock fdB (lockSh ||| lockNb))
  let (_, rExVsShared) := t10.applySyscall 1 (.flock fdB (lockEx ||| lockNb))
  -- Unlock by a non-owner is a no-op success.
  let (t11, rExA) := t8.applySyscall 1 (.flock fdA (lockEx ||| lockNb))
  let (t12, rUnNonOwner) := t11.applySyscall 1 (.flock fdB lockUn)
  let (_, rStillEx) := t12.applySyscall 1 (.flock fdB (lockSh ||| lockNb))
  -- Invalid operations and fd kinds.
  let (_, rBadBits) := t3.applySyscall 1 (.flock fdA 0x10)
  let (_, rBadZero) := t3.applySyscall 1 (.flock fdA 0)
  let (_, rBadBoth) := t3.applySyscall 1 (.flock fdA (lockSh ||| lockEx))
  let (_, rBadFd) := t3.applySyscall 1 (.flock 99 (lockEx ||| lockNb))
  let (_, rNonFile) := t3.applySyscall 1 (.flock 0 (lockEx ||| lockNb))
  fdA == 3 && fdB == 4 && fdDup == 5 &&
  rEx == 0 && rShConflict == errnoValue eagain &&
  rExConflict == errnoValue eagain && rDupSh == 0 &&
  rExVsDupSh == errnoValue eagain && rUnA == 0 && rExB == 0 &&
  rShVsEx == errnoValue eagain && rUnB == 0 && rShA == 0 &&
  rShB == 0 && rExVsShared == errnoValue eagain &&
  rExA == 0 && rUnNonOwner == 0 && rStillEx == errnoValue eagain &&
  rBadBits == errnoValue einval && rBadZero == errnoValue einval &&
  rBadBoth == errnoValue einval && rBadFd == errnoValue ebadf &&
  rNonFile == errnoValue ebadf

theorem flock_semantics : flockCheck = true := by
  native_decide
