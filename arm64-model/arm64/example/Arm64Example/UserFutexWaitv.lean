-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! futex_waitv(449): waiter array validation, 32-bit value mismatch EAGAIN,
    zero-timeout ETIMEDOUT, waiter enqueue/wake, clockid/nr/flags/reserved and
    timespec validation. -/

def fwvDecodeState (nr waiters count flags timeout clockid : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) waiters
      |>.set (x 1) count
      |>.set (x 2) flags
      |>.set (x 3) timeout
      |>.set (x 4) clockid }

def fwvConstCheck : Bool :=
  sysFutexWaitv == 449 && futexWaitvMax == 128 && futexWaitvSize == 24 &&
  futex2SizeMask == 3 && futex2SizeU32 == 2 && futex2Private == 128 &&
  etimedout == 110 &&
  decodeSyscall (fwvDecodeState 449 0x6100 1 0 0 1) ==
    .futexWaitv 0x6100 1 0 0 1

theorem futex_waitv_constants_and_decode : fwvConstCheck = true := by
  native_decide

def fwvPutWaiter (m : Memory) (addr val uaddr : UInt64) (flags reserved : UInt32) : Memory :=
  let m := (m.write64 addr val).write64 (addr + 8) uaddr
  (m.write32 (addr + 16) flags).write32 (addr + 20) reserved

def fwvSetup : ProcessTable :=
  let m := (Memory.zero.write32 0x7000 5).write32 0x7004 7
  let m := fwvPutWaiter m 0x6100 5 0x7000 2 0
  let m := fwvPutWaiter m 0x6118 7 0x7004 2 0
  let m := fwvPutWaiter m 0x6140 6 0x7000 2 0
  let m := fwvPutWaiter m 0x6160 5 0x7000 0 0
  let m := fwvPutWaiter m 0x6180 5 0x7000 2 1
  let m := (m.write64 0x6200 0).write64 0x6208 0
  let m := (m.write64 0x6210 1).write64 0x6218 0
  let m := (m.write64 0x6220 0).write64 0x6228 1000000000
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  t1

def fwvCheck : Bool :=
  let t := fwvSetup
  -- Any mismatching 32-bit value -> EAGAIN and no waiter enqueued.
  let (tMis, rMis) := t.applySyscall 1 (.futexWaitv 0x6140 1 0 0 1)
  let misOk := rMis == errnoValue eagain && tMis.futexWaiters.isEmpty
  -- Matching values with zero timeout -> ETIMEDOUT (realtime/monotonic).
  let (tMo, rMo) := t.applySyscall 1 (.futexWaitv 0x6100 1 0 0x6200 1)
  let (tRe, rRe) := t.applySyscall 1 (.futexWaitv 0x6100 1 0 0x6200 0)
  let timeoutOk := rMo == errnoValue etimedout && tMo.futexWaiters.isEmpty &&
    rRe == errnoValue etimedout && tRe.futexWaiters.isEmpty
  -- Positive timeout matching enqueues a waiter; futex WAKE wakes it.
  let (tOk, rOk) := t.applySyscall 1 (.futexWaitv 0x6100 1 0 0x6210 1)
  let waiterOk := rOk == 0 && tOk.futexWaiters.length == 1 &&
    match tOk.futexWaiters with
    | [w] => w.tid == 1 && w.addr == 0x7000 && w.bitset == 0xFFFFFFFF
    | _ => false
  let (tWake, rWake) := tOk.applySyscall 1
    (.futex 0x7000 futexWake 1 0 0 0)
  let wakeOk := rWake == 1 && tWake.futexWaiters.isEmpty
  -- Two waiters enqueue both; private futex2 flag (2|128) is accepted.
  let mPriv := fwvPutWaiter (match t.find? 1 with
    | some p => p.machine.cpu.mem
    | none => Memory.zero) 0x61A0 5 0x7000 130 0
  let tPriv :=
    match t.find? 1 with
    | some p =>
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mPriv } } }
        let entries' := t.entries.map (fun (e : UInt64 × Process) => if e.1 == 1 then (1, p') else e)
        { t with entries := entries' }
    | none => t
  let (tTwo, rTwo) := tPriv.applySyscall 1
    (.futexWaitv 0x6100 2 0 0x6210 1)
  let (tPriv2, rPriv2) := tPriv.applySyscall 1
    (.futexWaitv 0x61A0 1 0 0x6210 1)
  let twoOk := rTwo == 0 && tTwo.futexWaiters.length == 2 &&
    rPriv2 == 0 && tPriv2.futexWaiters.length == 1
  -- Validation errors.
  let (_, rSysFlags) := t.applySyscall 1 (.futexWaitv 0x6100 1 1 0 1)
  let (_, rBadClock) := t.applySyscall 1 (.futexWaitv 0x6100 1 0 0 2)
  let (_, rNrZero) := t.applySyscall 1 (.futexWaitv 0x6100 0 0 0 1)
  let (_, rNrBig) := t.applySyscall 1 (.futexWaitv 0x6100 129 0 0 1)
  let (_, rNull) := t.applySyscall 1 (.futexWaitv 0 1 0 0 1)
  let (_, rWaitFlags) := t.applySyscall 1 (.futexWaitv 0x6160 1 0 0 1)
  let (_, rReserved) := t.applySyscall 1 (.futexWaitv 0x6180 1 0 0 1)
  let (_, rBadNsec) := t.applySyscall 1 (.futexWaitv 0x6100 1 0 0x6220 1)
  let (_, rBadPid) := t.applySyscall 99 (.futexWaitv 0x6100 1 0 0 1)
  misOk && timeoutOk && waiterOk && wakeOk && twoOk &&
  rSysFlags == errnoValue einval && rBadClock == errnoValue einval &&
  rNrZero == errnoValue einval && rNrBig == errnoValue einval &&
  rNull == errnoValue efault && rWaitFlags == errnoValue einval &&
  rReserved == errnoValue einval && rBadNsec == errnoValue einval &&
  rBadPid == errnoValue esrch

theorem futex_waitv_semantics : fwvCheck = true := by
  native_decide
