-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! epoll_pwait2(441): timespec timeout validation, nanosecond virtual-time
    advancement, timerfd readiness and event delivery. -/

def ep2DecodeState (nr epfd events maxevents timeout sigmask sigsetsize : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) epfd
      |>.set (x 1) events
      |>.set (x 2) maxevents
      |>.set (x 3) timeout
      |>.set (x 4) sigmask
      |>.set (x 5) sigsetsize }

def ep2ConstCheck : Bool :=
  sysEpollPwait2 == 441 &&
  decodeSyscall (ep2DecodeState 441 4 0x7340 4 0x7400 0 8) ==
    .epollPwait2 4 0x7340 4 0x7400 0 8

theorem epoll_pwait2_constants_and_decode : ep2ConstCheck = true := by
  native_decide

def ep2Mem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x7018 100_000_000
  let m := m.write32 0x7300 epollIn
  let m := m.write64 0x7308 0x1234
  let m := m.write64 0x7408 50_000_000
  let m := m.write64 0x7418 60_000_000
  let m := m.write64 0x7438 1_000_000_000
  m

def ep2Setup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := ep2Mem } } }
  t

def ep2Check : Bool :=
  let t := ep2Setup
  let (t1, fd) := t.applySyscall 1 (.timerfdCreate clockMonotonic 0)
  let (t2, rSet) := t1.applySyscall 1 (.timerfdSettime fd 0 0x7000 0)
  let (t3, epfd) := t2.applySyscall 1 (.epollCreate1 0)
  let (t4, rAdd) := t3.applySyscall 1 (.epollCtl epfd epollCtlAdd fd 0x7300)
  let (t50, rWait50) := t4.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0x7400 0 8)
  let (t110, rWait60) := t50.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0x7410 0 8)
  let (tRd, rRead) := t110.applySyscall 1 (.read fd 0x7100 8)
  let (tZero, rZero) := tRd.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0x7420 0 8)
  let (_, rBadTs) := tZero.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0x7430 0 8)
  let (_, rBadMax) := tZero.applySyscall 1
    (.epollPwait2 epfd 0x7340 0 0x7420 0 8)
  let (_, rNullEv) := tZero.applySyscall 1
    (.epollPwait2 epfd 0 4 0x7420 0 8)
  let (_, rBadSig) := tZero.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0x7420 0x7300 4)
  let (_, rBadFd) := tZero.applySyscall 1
    (.epollPwait2 99 0x7340 4 0x7420 0 8)
  let (_, rNotEp) := tZero.applySyscall 1
    (.epollPwait2 fd 0x7340 4 0x7420 0 8)
  let (tInf, rInf) := tZero.applySyscall 1
    (.epollPwait2 epfd 0x7340 4 0 0 8)
  match t50.find? 1, t110.find? 1, tRd.find? 1, tInf.find? 1 with
  | some p50, some p110, some pRd, some _ =>
      fd == 3 && epfd == 4 && rSet == 0 && rAdd == 0 &&
      rWait50 == 0 && t50.virtualNs == 50_000_000 &&
      rWait60 == 1 && t110.virtualNs == 110_000_000 &&
      p110.machine.cpu.mem.read32 0x7340 == epollIn &&
      p110.machine.cpu.mem.read64 0x7348 == 0x1234 &&
      rRead == 8 && pRd.machine.cpu.mem.read64 0x7100 == 1 &&
      rZero == 0 && tZero.virtualNs == 110_000_000 &&
      rBadTs == errnoValue einval && rBadMax == errnoValue einval &&
      rNullEv == errnoValue efault && rBadSig == errnoValue einval &&
      rBadFd == errnoValue ebadf && rNotEp == errnoValue einval &&
      rInf == 0 && tInf.virtualNs == 110_000_000 &&
      p50.machine.cpu.mem.read32 0x7340 == 0
  | _, _, _, _ => false

theorem epoll_pwait2_timespec_and_events : ep2Check = true := by
  native_decide
