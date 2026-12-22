-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! timerfd_create/timerfd_settime/timerfd_gettime: validation, relative and
    absolute timers, periodic expirations, epoll readiness with deterministic
    virtual-time advancement on epoll_pwait timeout, blocking reads and fcntl. -/

def tfdDecodeState (nr fd flags newValue oldValue : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) fd
      |>.set (x 1) flags
      |>.set (x 2) newValue
      |>.set (x 3) oldValue }

def tfdConstCheck : Bool :=
  sysTimerfdCreate == 85 && sysTimerfdSettime == 86 && sysTimerfdGettime == 87 &&
  tfdCloexec == 0x80000 && tfdNonblock == 0x800 && tfdFlagsMask == 0x80800 &&
  clockRealtime == 0 && clockMonotonic == 1 && clockBoottime == 7 &&
  timerAbstime == 1 && itimerspecSize == 32 &&
  itimerspecIntervalOffset == 0 && itimerspecValueOffset == 16 &&
  nanosPerSec == 1000000000 &&
  decodeSyscall (tfdDecodeState 85 clockMonotonic tfdNonblock 0 0) ==
    .timerfdCreate clockMonotonic tfdNonblock &&
  decodeSyscall (tfdDecodeState 86 3 timerAbstime 0x7000 0x7040) ==
    .timerfdSettime 3 timerAbstime 0x7000 0x7040 &&
  decodeSyscall (tfdDecodeState 87 3 0x7080 0 0) ==
    .timerfdGettime 3 0x7080

theorem timerfd_constants_and_decode : tfdConstCheck = true := by
  native_decide

def tfdMem : Memory :=
  let m := Memory.zero
  -- 0x7000: relative 100ms once
  let m := m.write64 0x7018 100_000_000
  -- 0x70C0: invalid value nanoseconds field
  let m := m.write64 0x70D8 1_000_000_000
  -- 0x7120: interval 50ms, initial value 25ms
  let m := m.write64 0x7128 50_000_000
  let m := m.write64 0x7138 25_000_000
  -- 0x7180: absolute 300ms, no interval
  let m := m.write64 0x7198 300_000_000
  -- 0x7200: relative 40ms for blocking read
  let m := m.write64 0x7218 40_000_000
  -- epoll_ctl event: EPOLLIN, data 0x1234
  let m := m.write32 0x7300 epollIn
  m.write64 0x7308 0x1234

def tfdSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := tfdMem } } }
  t1

def tfdValidationCheck : Bool :=
  let t := tfdSetup
  let (t1, fd) := t.applySyscall 1
    (.timerfdCreate clockMonotonic (tfdCloexec ||| tfdNonblock))
  let (_, rBadClock) := t.applySyscall 1 (.timerfdCreate 2 0)
  let (_, rBadFlags) := t.applySyscall 1 (.timerfdCreate clockMonotonic 2)
  let (_, rBadFd) := t.applySyscall 1 (.timerfdSettime 99 0 0x7000 0)
  let (_, rStdin) := t.applySyscall 1 (.timerfdSettime 0 0 0x7000 0)
  let (_, rBadSetFlags) := t1.applySyscall 1 (.timerfdSettime fd 2 0x7000 0)
  let (_, rNullNew) := t1.applySyscall 1 (.timerfdSettime fd 0 0 0)
  let (_, rBadNsec) := t1.applySyscall 1 (.timerfdSettime fd 0 0x70C0 0)
  let (_, rGetNull) := t1.applySyscall 1 (.timerfdGettime fd 0)
  let (_, rGetStdin) := t1.applySyscall 1 (.timerfdGettime 0 0x7080)
  let (_, rWrite) := t1.applySyscall 1 (.write fd 0x7080 8)
  let (_, rSmall) := t1.applySyscall 1 (.read fd 0x7100 4)
  let (_, rEmpty) := t1.applySyscall 1 (.read fd 0x7100 8)
  let (t2, rSet) := t1.applySyscall 1 (.timerfdSettime fd 0 0x7000 0x7040)
  let (t3, rGet) := t2.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (t4, rGetFl) := t3.applySyscall 1 (.fcntl fd fGetFl 0)
  let (t5, rSetFl) := t4.applySyscall 1 (.fcntl fd fSetFl 0)
  let (_, rGetFl2) := t5.applySyscall 1 (.fcntl fd fGetFl 0)
  match t1.find? 1, t3.find? 1 with
  | some p1, some p3 =>
      let m := p3.machine.cpu.mem
      fd == 3 &&
      p1.fds.lookup 3 == some { kind := .timerfd 1, cloexec := true } &&
      t1.timerfds.length == 1 &&
      rBadClock == errnoValue einval && rBadFlags == errnoValue einval &&
      rBadFd == errnoValue ebadf && rStdin == errnoValue ebadf &&
      rBadSetFlags == errnoValue einval && rNullNew == errnoValue efault &&
      rBadNsec == errnoValue einval && rGetNull == errnoValue efault &&
      rGetStdin == errnoValue ebadf && rWrite == errnoValue einval &&
      rSmall == errnoValue einval && rEmpty == errnoValue eagain &&
      rSet == 0 && rGet == 0 &&
      m.read64 0x7080 == 0 && m.read64 0x7088 == 0 &&
      m.read64 0x7090 == 0 && m.read64 0x7098 == 100_000_000 &&
      m.read64 0x7040 == 0 && m.read64 0x7058 == 0 &&
      rGetFl == (oRdonly ||| oNonblock) && rSetFl == 0 && rGetFl2 == 0
  | _, _ => false

theorem timerfd_validation_and_flags : tfdValidationCheck = true := by
  native_decide

def tfdEpollCheck : Bool :=
  let t := tfdSetup
  let (t1, fd) := t.applySyscall 1
    (.timerfdCreate clockMonotonic (tfdCloexec ||| tfdNonblock))
  let (t2, rSet1) := t1.applySyscall 1 (.timerfdSettime fd 0 0x7000 0x7040)
  let (t3, epfd) := t2.applySyscall 1 (.epollCreate1 0)
  let (t4, rAdd) := t3.applySyscall 1 (.epollCtl epfd epollCtlAdd fd 0x7300)
  let (t5, rWait0) := t4.applySyscall 1 (.epollPwait epfd 0x7340 4 0 0 8)
  let (t6, rWait50) := t5.applySyscall 1 (.epollPwait epfd 0x7340 4 50 0 8)
  let (t7, rGet50) := t6.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (t8, rWait60) := t7.applySyscall 1 (.epollPwait epfd 0x7340 4 60 0 8)
  let (t9, rRd1) := t8.applySyscall 1 (.read fd 0x7100 8)
  let (t10, rEmpty) := t9.applySyscall 1 (.read fd 0x7100 8)
  let (t11, rGetEmpty) := t10.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (t12, rSetInterval) := t11.applySyscall 1 (.timerfdSettime fd 0 0x7120 0x7160)
  let (t13, rGetInterval) := t12.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (t14, rWait100) := t13.applySyscall 1 (.epollPwait epfd 0x7340 4 100 0 8)
  let (t15, rRd2) := t14.applySyscall 1 (.read fd 0x7100 8)
  let (t16, rSetAbs) := t15.applySyscall 1
    (.timerfdSettime fd timerAbstime 0x7180 0x7160)
  let (t17, rGetAbs) := t16.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (t18, rWait95) := t17.applySyscall 1 (.epollPwait epfd 0x7340 4 95 0 8)
  let (t19, rRd3) := t18.applySyscall 1 (.read fd 0x7100 8)
  match t8.find? 1, t9.find? 1, t11.find? 1, t15.find? 1, t19.find? 1 with
  | some p8, some p9, some p11, some p15, some p19 =>
      let m8 := p8.machine.cpu.mem
      let m9 := p9.machine.cpu.mem
      let m11 := p11.machine.cpu.mem
      let m15 := p15.machine.cpu.mem
      let m19 := p19.machine.cpu.mem
      fd == 3 && epfd == 4 && rSet1 == 0 && rAdd == 0 &&
      rWait0 == 0 && t5.virtualNs == 0 &&
      rWait50 == 0 && t6.virtualNs == 50_000_000 &&
      rGet50 == 0 && m8.read64 0x7080 == 0 && m8.read64 0x7088 == 0 &&
      m8.read64 0x7090 == 0 && m8.read64 0x7098 == 50_000_000 &&
      rWait60 == 1 && t8.virtualNs == 110_000_000 &&
      m8.read32 0x7340 == epollIn && m8.read64 0x7348 == 0x1234 &&
      rRd1 == 8 && m9.read64 0x7100 == 1 &&
      rEmpty == errnoValue eagain &&
      rGetEmpty == 0 && m11.read64 0x7090 == 0 &&
      rSetInterval == 0 && rGetInterval == 0 &&
      m15.read64 0x7168 == 0 && m15.read64 0x7178 == 0 &&
      rWait100 == 1 && t14.virtualNs == 210_000_000 &&
      rRd2 == 8 && m15.read64 0x7100 == 2 &&
      rSetAbs == 0 && rGetAbs == 0 &&
      m19.read64 0x7168 == 50_000_000 && m19.read64 0x7178 == 25_000_000 &&
      rWait95 == 1 && t18.virtualNs == 305_000_000 &&
      rRd3 == 8 && m19.read64 0x7100 == 1 &&
      (match t15.find? 1 with
       | some p => p.machine.cpu.mem.read64 0x7098 == 25_000_000
       | none => false) &&
      (match t17.find? 1 with
       | some p => p.machine.cpu.mem.read64 0x7090 == 0 &&
                   p.machine.cpu.mem.read64 0x7098 == 90_000_000
       | none => false)
  | _, _, _, _, _ => false

theorem timerfd_epoll_time_advance_and_periodic : tfdEpollCheck = true := by
  native_decide

def tfdBlockingCheck : Bool :=
  let t := tfdSetup
  let (t1, fd) := t.applySyscall 1 (.timerfdCreate clockMonotonic 0)
  let (t2, rSet) := t1.applySyscall 1 (.timerfdSettime fd 0 0x7200 0)
  let (t3, rRd) := t2.applySyscall 1 (.read fd 0x7100 8)
  let (t4, rGet) := t3.applySyscall 1 (.timerfdGettime fd 0x7080)
  let (_, rDisarm) := t4.applySyscall 1 (.timerfdSettime fd 0 0x7260 0)
  match t4.find? 1 with
  | some p4 =>
      let m := p4.machine.cpu.mem
      fd == 3 && rSet == 0 && rRd == 8 &&
      m.read64 0x7100 == 1 &&
      t3.virtualNs == 40_000_000 &&
      rGet == 0 && m.read64 0x7080 == 0 && m.read64 0x7098 == 0 &&
      rDisarm == 0 &&
      (match p4.fds.lookup fd with
       | some e => e.kind == .timerfd 1
       | none => false)
  | none => false

theorem timerfd_blocking_read_and_disarm : tfdBlockingCheck = true := by
  native_decide
