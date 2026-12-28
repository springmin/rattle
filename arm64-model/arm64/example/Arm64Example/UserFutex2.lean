-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! New futex2 syscalls: futex_wake(454) waiter matching, futex_wait(455)
    size/mask/clock/timeout/value validation and waiter enqueue, and
    futex_requeue(456) two-descriptor validation plus wake/requeue migration. -/

def f2DecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def f2ConstCheck : Bool :=
  sysFutexWake == 454 && sysFutexWait == 455 && sysFutexRequeue == 456 &&
  futex2SupportedFlagsMask == 131 && futex2RequeueWaiters == 2 &&
  futexWaitvSize == 24 &&
  decodeSyscall (f2DecodeState 454 0x7000 1 2 0 0 0) ==
    .futexWake 0x7000 1 2 &&
  decodeSyscall (f2DecodeState 455 0x7000 5 0xFFFFFFFF 2 0x7100 1) ==
    .futexWait 0x7000 5 0xFFFFFFFF 2 0x7100 1 &&
  decodeSyscall (f2DecodeState 456 0x7200 0 1 1 0 0) ==
    .futexRequeue 0x7200 0 1 1

theorem futex2_constants_and_decode : f2ConstCheck = true := by
  native_decide

def f2PutWaiter (m : Memory) (addr val uaddr : UInt64) (flags reserved : UInt32) : Memory :=
  let m := (m.write64 addr val).write64 (addr + 8) uaddr
  (m.write32 (addr + 16) flags).write32 (addr + 20) reserved

def f2Setup : ProcessTable :=
  let m := (Memory.zero.write32 0x7000 5).write32 0x7004 7
  let m := (m.write64 0x7100 0).write64 0x7108 0
  let m := (m.write64 0x7110 1).write64 0x7118 0
  let m := (m.write64 0x7120 0).write64 0x7128 1000000000
  let m := f2PutWaiter m 0x7200 0 0x7000 2 0
  let m := f2PutWaiter m 0x7218 0 0x7004 2 0
  let m := f2PutWaiter m 0x7230 0 0x7000 0 0
  let m := f2PutWaiter m 0x7248 0 0x7004 2 0
  let m := f2PutWaiter m 0x7260 0 0x7000 2 0
  let m := f2PutWaiter m 0x7278 0 0x7004 2 1
  let m := f2PutWaiter m 0x7290 0 0 2 0
  let m := f2PutWaiter m 0x72A8 0 0x7004 2 0
  let m := f2PutWaiter m 0x72C0 0 0x7000 2 0
  let m := f2PutWaiter m 0x72D8 0 0x7000 2 0
  let m := f2PutWaiter m 0x72F0 0 0x7000 130 0
  let m := f2PutWaiter m 0x7308 0 0x7004 130 0
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  t

def f2CountAt (t : ProcessTable) (addr : UInt64) : Nat :=
  t.futexWaiters.countP (fun w => w.addr == addr)

def f2Check : Bool :=
  let t := f2Setup
  -- futex_wake validation and empty wait queue.
  let (_, rWakeBadFlags) := t.applySyscall 1 (.futexWake 0x7000 1 0)
  let (_, rWakeNull) := t.applySyscall 1 (.futexWake 0 1 futex2SizeU32)
  let (tWakeEmpty, rWakeEmpty) := t.applySyscall 1
    (.futexWake 0x7000 1 futex2SizeU32)
  -- futex_wait validation.
  let (_, rWaitBadFlags) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 0 0x7110 1)
  let (_, rWaitMaskZero) := t.applySyscall 1
    (.futexWait 0x7000 5 0 2 0x7110 1)
  let (_, rWaitMaskBig) := t.applySyscall 1
    (.futexWait 0x7000 5 0x100000000 2 0x7110 1)
  let (_, rWaitBadClock) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 2 0x7110 2)
  let (_, rWaitNull) := t.applySyscall 1
    (.futexWait 0 5 0xFFFFFFFF 2 0x7110 1)
  let (_, rWaitBadNsec) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 2 0x7120 1)
  let (tMismatch, rWaitMismatch) := t.applySyscall 1
    (.futexWait 0x7000 6 0xFFFFFFFF 2 0x7110 1)
  let (tTimeout, rWaitZeroTimeout) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 2 0x7100 1)
  -- successful waits
  let (tWait, rWait) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 2 0x7110 1)
  let waitOk := rWait == 0 && tWait.futexWaiters.length == 1 &&
    match tWait.futexWaiters with
    | [w] => w.tid == 1 && w.addr == 0x7000 && w.bitset == 0xFFFFFFFF
    | _ => false
  let (tMasked, rMasked) := t.applySyscall 1
    (.futexWait 0x7000 3 1 2 0x7110 1)
  let maskedOk := rMasked == 0 && tMasked.futexWaiters.length == 1 &&
    match tMasked.futexWaiters with
    | [w] => w.addr == 0x7000 && w.bitset == 1
    | _ => false
  let (tPrivate, rPrivate) := t.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 130 0x7110 1)
  let privateOk := rPrivate == 0 && tPrivate.futexWaiters.length == 1
  -- two waiters and wake counts
  let (tTwo, rTwo) := tWait.applySyscall 1
    (.futexWait 0x7000 5 0xFFFFFFFF 2 0x7110 1)
  let twoOk := rTwo == 0 && tTwo.futexWaiters.length == 2
  let (tWakeOne, rWakeOne) := tTwo.applySyscall 1
    (.futexWake 0x7000 1 futex2SizeU32)
  let wakeOneOk := rWakeOne == 1 && f2CountAt tWakeOne 0x7000 == 1
  let (tWakeTwo, rWakeTwo) := tTwo.applySyscall 1
    (.futexWake 0x7000 2 130)
  let wakeTwoOk := rWakeTwo == 2 && tWakeTwo.futexWaiters.isEmpty
  let (tWakeOther, rWakeOther) := tWait.applySyscall 1
    (.futexWake 0x7004 1 futex2SizeU32)
  let wakeOtherOk := rWakeOther == 0 && f2CountAt tWakeOther 0x7000 == 1
  let (tWakeZero, rWakeZero) := tWait.applySyscall 1
    (.futexWake 0x7000 0 futex2SizeU32)
  let wakeZeroOk := rWakeZero == 0 && f2CountAt tWakeZero 0x7000 == 1
  -- requeue: one woken, one moved to 0x7004
  let (tRequeue, rRequeue) := tTwo.applySyscall 1
    (.futexRequeue 0x7200 0 1 1)
  let requeueOk := rRequeue == 2 && f2CountAt tRequeue 0x7000 == 0 &&
    f2CountAt tRequeue 0x7004 == 1 &&
    (match tRequeue.futexWaiters with
     | [w] => w.addr == 0x7004 && w.bitset == 0xFFFFFFFF
     | _ => false)
  let (tRequeueWake, rRequeueWake) := tRequeue.applySyscall 1
    (.futexWake 0x7004 1 futex2SizeU32)
  let requeueWakeOk := rRequeueWake == 1 && tRequeueWake.futexWaiters.isEmpty
  let (tSame, rSame) := tTwo.applySyscall 1
    (.futexRequeue 0x72C0 0 1 1)
  let sameOk := rSame == 2 && f2CountAt tSame 0x7000 == 1 &&
    f2CountAt tSame 0x7004 == 0
  let (tReqPrivate, rReqPrivate) := tTwo.applySyscall 1
    (.futexRequeue 0x72F0 0 1 1)
  let reqPrivateOk := rReqPrivate == 2 && f2CountAt tReqPrivate 0x7004 == 1
  -- requeue errors leave waiters unchanged
  let (tReqBadFlags, rReqBadFlags) := tTwo.applySyscall 1
    (.futexRequeue 0x7200 1 1 1)
  let (tReqNull, rReqNull) := tTwo.applySyscall 1
    (.futexRequeue 0 0 1 1)
  let (tReqBadSrcFlags, rReqBadSrcFlags) := tTwo.applySyscall 1
    (.futexRequeue 0x7230 0 1 1)
  let (tReqBadDstRes, rReqBadDstRes) := tTwo.applySyscall 1
    (.futexRequeue 0x7260 0 1 1)
  let (tReqNullSrc, rReqNullSrc) := tTwo.applySyscall 1
    (.futexRequeue 0x7290 0 1 1)
  rWakeBadFlags == errnoValue einval && rWakeNull == errnoValue efault &&
  rWakeEmpty == 0 && tWakeEmpty.futexWaiters.isEmpty &&
  rWaitBadFlags == errnoValue einval &&
  rWaitMaskZero == errnoValue einval &&
  rWaitMaskBig == errnoValue einval &&
  rWaitBadClock == errnoValue einval &&
  rWaitNull == errnoValue efault &&
  rWaitBadNsec == errnoValue einval &&
  rWaitMismatch == errnoValue eagain && tMismatch.futexWaiters.isEmpty &&
  rWaitZeroTimeout == errnoValue etimedout && tTimeout.futexWaiters.isEmpty &&
  waitOk && maskedOk && privateOk && twoOk &&
  wakeOneOk && wakeTwoOk && wakeOtherOk && wakeZeroOk &&
  requeueOk && requeueWakeOk && sameOk && reqPrivateOk &&
  rReqBadFlags == errnoValue einval &&
  rReqNull == errnoValue efault &&
  rReqBadSrcFlags == errnoValue einval &&
  rReqBadDstRes == errnoValue einval &&
  rReqNullSrc == errnoValue efault &&
  f2CountAt tReqBadFlags 0x7000 == 2 &&
  f2CountAt tReqNull 0x7000 == 2 &&
  f2CountAt tReqBadSrcFlags 0x7000 == 2 &&
  f2CountAt tReqBadDstRes 0x7000 == 2 &&
  f2CountAt tReqNullSrc 0x7000 == 2

theorem futex2_core_semantics : f2Check = true := by
  native_decide
