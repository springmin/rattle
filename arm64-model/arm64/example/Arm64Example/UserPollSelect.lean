-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! ppoll and pselect6 multiplexing with pipe/timerfd readiness, POLLNVAL,
    fd_set bitmaps, timeout virtual-time advancement and validation. -/

def psDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def psConstCheck : Bool :=
  sysPpoll == 73 && sysPselect6 == 72 &&
  pollIn == 1 && pollOut == 4 && pollErr == 8 && pollHup == 16 &&
  pollNval == 32 && pollfdSize == 8 && pollfdEventsOffset == 4 &&
  fdSetBytes == 128 && fdSetMaxFds == 1024 && pselectSigsetSize == 8 &&
  decodeSyscall (psDecodeState 73 0x6100 1 0x6200 0 8 0) ==
    .ppoll 0x6100 1 0x6200 0 8 &&
  decodeSyscall (psDecodeState 72 5 0x6300 0x6340 0 0x6200 0) ==
    .pselect6 5 0x6300 0x6340 0 0x6200 0

theorem poll_select_constants_and_decode : psConstCheck = true := by
  native_decide

def psMem : Memory :=
  let m := Memory.zero
  -- pipe2 fd output
  let m := m.write64 0x6000 0
  -- ppoll pollfds
  let m := m.write32 0x6100 3
  let m := m.write32 0x6104 pollIn
  let m := m.write32 0x6110 99
  let m := m.write32 0x6114 pollIn
  let m := m.write32 0x6120 0xFFFFFFFF
  let m := m.write32 0x6124 pollIn
  let m := m.write32 0x6130 4
  let m := m.write32 0x6134 pollOut
  -- combined read+write pollfds
  let m := m.write32 0x6140 3
  let m := m.write32 0x6144 pollIn
  let m := m.write32 0x6148 4
  let m := m.write32 0x614C pollOut
  -- timeouts: zero and 100ms, plus invalid nsec
  let m := m.write64 0x6218 100_000_000
  let m := m.write64 0x6228 1_000_000_000
  -- pipe payload
  let m := m.write8 0x6500 65
  -- timerfd itimerspec: relative 50ms once
  let m := m.write64 0x6618 50_000_000
  -- timerfd pollfd at 0x6620: fd 5 EPOLLIN/POLLIN
  let m := m.write32 0x6620 5
  let m := m.write32 0x6624 pollIn
  -- fd_set bytes
  let m := m.write8 0x6300 0x08     -- read fd 3
  let m := m.write8 0x6340 0x10     -- write fd 4
  let m := m.write8 0x6508 0x08     -- read fd 99 in second set area
  -- pselect timeout and sigmask header
  let m := m.write64 0x6408 8
  let m := m.write64 0x6418 4
  m

def psSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := psMem } } }
  t1

def ppollCheck : Bool :=
  let t := psSetup
  let (t1, rPipe) := t.applySyscall 1 (.pipe2 0x6000 0)
  let (t2, rWrite) := t1.applySyscall 1 (.write 4 0x6500 1)
  let (t3, rPoll1) := t2.applySyscall 1 (.ppoll 0x6100 1 0x6200 0 8)
  let (t4, rPollNval) := t2.applySyscall 1 (.ppoll 0x6110 1 0x6200 0 8)
  let (t5, rPollNeg) := t2.applySyscall 1 (.ppoll 0x6120 1 0x6200 0 8)
  let (t6, rPollTwo) := t2.applySyscall 1 (.ppoll 0x6140 2 0x6200 0 8)
  let (t7, rPollWr) := t2.applySyscall 1 (.ppoll 0x6130 1 0x6200 0 8)
  let (_, rNullFds) := t2.applySyscall 1 (.ppoll 0 1 0x6200 0 8)
  let (_, rBadTimeout) := t2.applySyscall 1 (.ppoll 0x6100 1 0x6220 0 8)
  let (_, rBadSigsize) := t2.applySyscall 1 (.ppoll 0x6100 1 0x6200 0x6400 4)
  let (t8, rTimerFd) := t2.applySyscall 1
    (.timerfdCreate clockMonotonic tfdNonblock)
  let (t9, rSetTimer) := t8.applySyscall 1
    (.timerfdSettime rTimerFd 0 0x6600 0)
  let (t10, rPollTimer) := t9.applySyscall 1
    (.ppoll 0x6620 1 0x6210 0 8)
  let (t11, rReadTimer) := t10.applySyscall 1 (.read rTimerFd 0x6700 8)
  let (t12, rSleep) := t11.applySyscall 1 (.ppoll 0 0 0x6210 0 8)
  match t1.find? 1, t3.find? 1, t4.find? 1, t5.find? 1,
        t6.find? 1, t7.find? 1, t10.find? 1, t11.find? 1 with
  | some p1, some p3, some p4, some p5, some p6, some p7,
    some p10, some p11 =>
      let m1 := p1.machine.cpu.mem
      let m3 := p3.machine.cpu.mem
      let m4 := p4.machine.cpu.mem
      let m5 := p5.machine.cpu.mem
      let m6 := p6.machine.cpu.mem
      let m7 := p7.machine.cpu.mem
      let m10 := p10.machine.cpu.mem
      let m11 := p11.machine.cpu.mem
      rPipe == 0 && m1.read32 0x6000 == 3 && m1.read32 0x6004 == 4 &&
      rWrite == 1 &&
      rPoll1 == 1 && m3.read32 0x6104 == (pollIn ||| (pollIn <<< 16)) &&
      rPollNval == 1 && m4.read32 0x6114 == (pollIn ||| (pollNval <<< 16)) &&
      rPollNeg == 0 && m5.read32 0x6124 == pollIn &&
      rPollTwo == 2 &&
      m6.read32 0x6144 == (pollIn ||| (pollIn <<< 16)) &&
      m6.read32 0x614C == (pollOut ||| (pollOut <<< 16)) &&
      rPollWr == 1 &&
      m7.read32 0x6134 == (pollOut ||| (pollOut <<< 16)) &&
      rNullFds == errnoValue efault && rBadTimeout == errnoValue einval &&
      rBadSigsize == errnoValue einval &&
      rTimerFd == 5 && rSetTimer == 0 &&
      rPollTimer == 1 && t10.virtualNs == 100_000_000 &&
      m10.read32 0x6624 == (pollIn ||| (pollIn <<< 16)) &&
      rReadTimer == 8 && m11.read64 0x6700 == 1 &&
      rSleep == 0 && t12.virtualNs == 200_000_000
  | _, _, _, _, _, _, _, _ => false

theorem ppoll_pipe_nval_timer_timeout : ppollCheck = true := by
  native_decide

def psSelectMem : Memory :=
  let m := psMem
  -- clean ppoll pollfds not needed; keep fdsets/timeouts
  m

def pselect6Check : Bool :=
  let t := psSetup
  let (t1, _) := t.applySyscall 1 (.pipe2 0x6000 0)
  let (t2, rPoll0) := t1.applySyscall 1
    (.pselect6 5 0x6300 0x6340 0 0x6200 0)
  let (t3, rWrite) := t2.applySyscall 1 (.write 4 0x6500 1)
  -- restore read fd3 bit after t2 cleared output set
  let t3m := match t3.find? 1 with
    | some p => p.machine.cpu.mem.write8 0x6300 0x08
    | none => Memory.zero
  let t4 :=
    { t3 with entries := t3.entries.map (fun (e : UInt64 × Process) =>
        if e.1 == 1 then
          (e.1, { e.2 with machine := { e.2.machine with
            cpu := { e.2.machine.cpu with mem := t3m } } })
        else e) }
  let (t5, rBoth) := t4.applySyscall 1
    (.pselect6 5 0x6300 0x6340 0 0x6200 0)
  -- invalid fd 99 in read set at 0x6500
  let (_, rBadFd) := t1.applySyscall 1
    (.pselect6 100 0x6500 0 0 0x6200 0)
  let (t6, rTimerFd) := t1.applySyscall 1
    (.timerfdCreate clockMonotonic tfdNonblock)
  let (t7, rSetTimer) := t6.applySyscall 1
    (.timerfdSettime rTimerFd 0 0x6600 0)
  let t7m := match t7.find? 1 with
    | some p => p.machine.cpu.mem.write8 0x6300 0x20
    | none => Memory.zero
  let t8 :=
    { t7 with entries := t7.entries.map (fun (e : UInt64 × Process) =>
        if e.1 == 1 then
          (e.1, { e.2 with machine := { e.2.machine with
            cpu := { e.2.machine.cpu with mem := t7m } } })
        else e) }
  let (t9, rTimerSelect) := t8.applySyscall 1
    (.pselect6 6 0x6300 0 0 0x6210 0)
  let (t10, rSleep) := t9.applySyscall 1
    (.pselect6 0 0 0 0 0x6210 0)
  let (_, rBadSig) := t1.applySyscall 1
    (.pselect6 5 0 0 0 0x6200 0x6410)
  let (_, rBadTimeout) := t1.applySyscall 1
    (.pselect6 5 0 0 0 0x6220 0)
  match t2.find? 1, t5.find? 1, t9.find? 1 with
  | some p2, some p5, some p9 =>
      let m2 := p2.machine.cpu.mem
      let m5 := p5.machine.cpu.mem
      let m9 := p9.machine.cpu.mem
      rPoll0 == 1 && m2.read8 0x6300 == 0 && m2.read8 0x6340 == 0x10 &&
      rWrite == 1 && rBoth == 2 &&
      m5.read8 0x6300 == 0x08 && m5.read8 0x6340 == 0x10 &&
      rBadFd == errnoValue ebadf &&
      rTimerFd == 5 && rSetTimer == 0 &&
      rTimerSelect == 1 && t9.virtualNs == 100_000_000 &&
      m9.read8 0x6300 == 0x20 && m9.read8 0x6340 == 0 &&
      rSleep == 0 && t10.virtualNs == 200_000_000 &&
      rBadSig == errnoValue einval && rBadTimeout == errnoValue einval
  | _, _, _ => false

theorem pselect6_bitsets_timeout_and_validation : pselect6Check = true := by
  native_decide
