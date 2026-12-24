-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! mlock/munlock/mlockall/munlockall/mlock2: constants, decoding, flag
    validation and no-op success semantics for modeled resident memory. -/

def mlDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def mlConstCheck : Bool :=
  sysMlock == 228 && sysMunlock == 229 && sysMlockall == 230 &&
  sysMunlockall == 231 && sysMlock2 == 284 &&
  mlockOnfault == 1 && mclCurrent == 1 && mclFuture == 2 &&
  mclOnfault == 4 && mclSupportedFlagsMask == 7 &&
  decodeSyscall (mlDecodeState 228 0x20000000 0x1000 0) ==
    .mlock 0x20000000 0x1000 &&
  decodeSyscall (mlDecodeState 229 0x20000000 0x1000 0) ==
    .munlock 0x20000000 0x1000 &&
  decodeSyscall (mlDecodeState 230 mclCurrent 0 0) == .mlockall mclCurrent &&
  decodeSyscall (mlDecodeState 231 0 0 0) == .munlockall &&
  decodeSyscall (mlDecodeState 284 0x20000000 0x1000 mlockOnfault) ==
    .mlock2 0x20000000 0x1000 mlockOnfault

theorem mlock_constants_and_decode : mlConstCheck = true := by
  native_decide

def mlSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn {}
  t

def mlSemanticsCheck : Bool :=
  let t := mlSetup
  let (_, rLock) := t.applySyscall 1 (.mlock 0x20000000 0x1000)
  let (_, rLockUnaligned) := t.applySyscall 1 (.mlock 0x20000001 0x1000)
  let (_, rLockZero) := t.applySyscall 1 (.mlock 0x20000000 0)
  let (_, rUnlock) := t.applySyscall 1 (.munlock 0x20000000 0x1000)
  let (_, rUnlockUnaligned) := t.applySyscall 1 (.munlock 0x20000001 0x1000)
  let (_, rUnlockZero) := t.applySyscall 1 (.munlock 0x20000000 0)
  let (_, rMlock2Zero) := t.applySyscall 1 (.mlock2 0x20000000 0x1000 0)
  let (_, rMlock2Onfault) := t.applySyscall 1
    (.mlock2 0x20000000 0x1000 mlockOnfault)
  let (_, rMlock2Bad2) := t.applySyscall 1 (.mlock2 0x20000000 0x1000 2)
  let (_, rMlock2Bad3) := t.applySyscall 1 (.mlock2 0x20000000 0x1000 3)
  let (_, rMlock2Bad100) := t.applySyscall 1 (.mlock2 0x20000000 0x1000 0x100)
  let (_, rAll1) := t.applySyscall 1 (.mlockall mclCurrent)
  let (_, rAll2) := t.applySyscall 1 (.mlockall mclFuture)
  let (_, rAll3) := t.applySyscall 1 (.mlockall (mclCurrent ||| mclFuture))
  let (_, rAll5) := t.applySyscall 1 (.mlockall (mclCurrent ||| mclOnfault))
  let (_, rAll6) := t.applySyscall 1 (.mlockall (mclFuture ||| mclOnfault))
  let (_, rAll7) := t.applySyscall 1
    (.mlockall (mclCurrent ||| mclFuture ||| mclOnfault))
  let (_, rAll0) := t.applySyscall 1 (.mlockall 0)
  let (_, rAll4) := t.applySyscall 1 (.mlockall mclOnfault)
  let (_, rAll8) := t.applySyscall 1 (.mlockall 8)
  let (_, rAll100) := t.applySyscall 1 (.mlockall 0x100)
  let (_, rUnlockAll) := t.applySyscall 1 .munlockall
  let (_, rBadPid) := t.applySyscall 99 (.mlock 0x20000000 0x1000)
  rLock == 0 && rLockUnaligned == 0 && rLockZero == 0 &&
  rUnlock == 0 && rUnlockUnaligned == 0 && rUnlockZero == 0 &&
  rMlock2Zero == 0 && rMlock2Onfault == 0 &&
  rMlock2Bad2 == errnoValue einval &&
  rMlock2Bad3 == errnoValue einval &&
  rMlock2Bad100 == errnoValue einval &&
  rAll1 == 0 && rAll2 == 0 && rAll3 == 0 && rAll5 == 0 &&
  rAll6 == 0 && rAll7 == 0 &&
  rAll0 == errnoValue einval && rAll4 == errnoValue einval &&
  rAll8 == errnoValue einval && rAll100 == errnoValue einval &&
  rUnlockAll == 0 && rBadPid == errnoValue esrch

theorem mlock_validation_and_semantics : mlSemanticsCheck = true := by
  native_decide
