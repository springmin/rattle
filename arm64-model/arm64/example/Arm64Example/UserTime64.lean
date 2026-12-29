-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! time64 syscall aliases (403-423 subset) decode to the same AArch64
    64-bit-time handlers as their base syscall numbers. -/

def t64DecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def t64Decode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (t64DecodeState nr a0 a1 a2 a3 a4 a5)

def t64ConstCheck : Bool :=
  sysClockGettime64 == 403 && sysClockSettime64 == 404 &&
  sysClockGetresTime64 == 406 && sysClockNanosleepTime64 == 407 &&
  sysTimerGettime64 == 408 && sysTimerSettime64 == 409 &&
  sysTimerfdGettime64 == 410 && sysTimerfdSettime64 == 411 &&
  sysPselect6Time64 == 413 && sysPpollTime64 == 414 &&
  sysRecvmmsgTime64 == 417 && sysRtSigtimedwaitTime64 == 421 &&
  sysFutexTime64 == 422 && sysSchedRrGetIntervalTime64 == 423 &&
  t64Decode 403 1 0x1000 0 0 0 0 == .clockGettime 1 0x1000 &&
  t64Decode 404 0 0x2000 0 0 0 0 == .clockSettime 0 0x2000 &&
  t64Decode 406 1 0x3000 0 0 0 0 == .clockGetres 1 0x3000 &&
  t64Decode 407 1 0 0x4000 0x5000 0 0 ==
    .clockNanosleep 1 0 0x4000 0x5000 &&
  t64Decode 408 7 0x6000 0 0 0 0 == .timerGettime 7 0x6000 &&
  t64Decode 409 7 0 0x6100 0x6200 0 0 ==
    .timerSettime 7 0 0x6100 0x6200 &&
  t64Decode 410 3 0x6300 0 0 0 0 == .timerfdGettime 3 0x6300 &&
  t64Decode 411 3 0 0x6400 0x6500 0 0 ==
    .timerfdSettime 3 0 0x6400 0x6500 &&
  t64Decode 413 0 0 0 0 0x6600 0 == .pselect6 0 0 0 0 0x6600 0 &&
  t64Decode 414 0 0 0x6700 0 0 0 == .ppoll 0 0 0x6700 0 0 &&
  t64Decode 417 3 0x6800 2 0 0x6900 0 ==
    .recvmmsg 3 0x6800 2 0 0x6900 &&
  t64Decode 421 0x6a00 0x6b00 0x6c00 8 0 0 ==
    .rtSigtimedwait 0x6a00 0x6b00 0x6c00 8 &&
  t64Decode 422 0x6d00 129 1 0x6e00 0 0 ==
    .futex 0x6d00 129 1 0x6e00 0 0 &&
  t64Decode 423 0 0x6f00 0 0 0 0 == .schedRrGetInterval 0 0x6f00 &&
  t64Decode 403 1 0x1000 0 0 0 0 == t64Decode 113 1 0x1000 0 0 0 0 &&
  t64Decode 404 0 0x2000 0 0 0 0 == t64Decode 112 0 0x2000 0 0 0 0 &&
  t64Decode 406 1 0x3000 0 0 0 0 == t64Decode 114 1 0x3000 0 0 0 0 &&
  t64Decode 407 1 0 0x4000 0x5000 0 0 ==
    t64Decode 115 1 0 0x4000 0x5000 0 0 &&
  t64Decode 408 7 0x6000 0 0 0 0 == t64Decode 108 7 0x6000 0 0 0 0 &&
  t64Decode 409 7 0 0x6100 0x6200 0 0 ==
    t64Decode 110 7 0 0x6100 0x6200 0 0 &&
  t64Decode 410 3 0x6300 0 0 0 0 == t64Decode 87 3 0x6300 0 0 0 0 &&
  t64Decode 411 3 0 0x6400 0x6500 0 0 ==
    t64Decode 86 3 0 0x6400 0x6500 0 0 &&
  t64Decode 413 0 0 0 0 0x6600 0 ==
    t64Decode 72 0 0 0 0 0x6600 0 &&
  t64Decode 414 0 0 0x6700 0 0 0 == t64Decode 73 0 0 0x6700 0 0 0 &&
  t64Decode 417 3 0x6800 2 0 0x6900 0 ==
    t64Decode 243 3 0x6800 2 0 0x6900 0 &&
  t64Decode 421 0x6a00 0x6b00 0x6c00 8 0 0 ==
    t64Decode 137 0x6a00 0x6b00 0x6c00 8 0 0 &&
  t64Decode 422 0x6d00 129 1 0x6e00 0 0 ==
    t64Decode 98 0x6d00 129 1 0x6e00 0 0 &&
  t64Decode 423 0 0x6f00 0 0 0 0 == t64Decode 127 0 0x6f00 0 0 0 0

theorem time64_constants_and_decode : t64ConstCheck = true := by
  native_decide

def t64Check : Bool :=
  let mem0 := (Memory.zero.write64 0x1200 0).write64 0x1208 1000000
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mem0 } } }
  -- clock_gettime64 writes realtime seconds/nanoseconds.
  let (tClock, rClock) := t0.applySyscall 1 (.clockGettime 0 0x1000)
  let mClock := match tClock.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let clockOk := rClock == 0 && (mClock.read64 0x1000).toNat == 1700000000 &&
    (mClock.read64 0x1008).toNat == 123
  -- clock_getres_time64 and clock_nanosleep_time64 succeed.
  let (tRes, rRes) := t0.applySyscall 1 (.clockGetres 0 0x1100)
  let mRes := match tRes.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let resOk := rRes == 0 && (mRes.read64 0x1100).toNat == 0 &&
    (mRes.read64 0x1108).toNat == 1
  let (tSleep, rSleep) := t0.applySyscall 1
    (.clockNanosleep 1 0 0x1200 0)
  let sleepOk := rSleep == 0 && tSleep.virtualNs > 0
  -- timer/timerfd aliases dispatch on their existing state machines.
  let (_, rTimerGet) := t0.applySyscall 1 (.timerGettime 7 0x1300)
  let (_, rTimerSet) := t0.applySyscall 1
    (.timerSettime 7 0 0x1400 0)
  let (_, rTfdGet) := t0.applySyscall 1 (.timerfdGettime 99 0x1500)
  let (_, rTfdSet) := t0.applySyscall 1
    (.timerfdSettime 99 0 0x1600 0)
  let timerOk := rTimerGet == errnoValue einval &&
    rTimerSet == errnoValue einval &&
    rTfdGet == errnoValue ebadf && rTfdSet == errnoValue ebadf
  -- pselect6/ppoll zero-wait queries.
  let (_, rPsel) := t0.applySyscall 1 (.pselect6 0 0 0 0 0 0)
  let (_, rPpoll) := t0.applySyscall 1 (.ppoll 0 0 0 0 0)
  let pollOk := rPsel == 0 && rPpoll == 0
  -- socket/futex/sched/signal aliases take their existing validation paths.
  let (_, rRecv) := t0.applySyscall 1 (.recvmmsg 99 0x1800 1 0 0)
  let (_, rSig) := t0.applySyscall 1 (.rtSigtimedwait 0 0 0 0)
  let (_, rFutex) := t0.applySyscall 1 (.futex 0x1700 999 0 0 0 0)
  let (_, rSched) := t0.applySyscall 1 (.schedRrGetInterval 0 0)
  let miscOk := rRecv == errnoValue ebadf &&
    rSig == errnoValue einval &&
    rFutex == errnoValue einval &&
    rSched == errnoValue efault
  clockOk && resOk && sleepOk && timerOk && pollOk && miscOk

theorem time64_core_semantics : t64Check = true := by
  native_decide
