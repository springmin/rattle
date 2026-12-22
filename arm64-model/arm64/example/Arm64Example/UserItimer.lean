-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! nanosleep(101), getitimer(102) and setitimer(103): timeval/itimerval
    layouts, ITIMER_REAL/VIRTUAL/PROF scheduling, relative/periodic expiration,
    old-value reporting, disarm, signal raising and signalfd consumption. -/

def itDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def itConstCheck : Bool :=
  sysNanosleep == 101 && sysGetitimer == 102 && sysSetitimer == 103 &&
  itimerReal == 0 && itimerVirtual == 1 && itimerProf == 2 &&
  itimerNtimers == 3 && itimervalSize == 32 &&
  itimervalIntervalOffset == 0 && itimervalValueOffset == 16 &&
  microsPerSec == 1000000 && sigAlrm == 14 && sigVtalrm == 26 && sigProf == 27 &&
  itimerWhichSupported itimerReal && itimerWhichSupported itimerVirtual &&
  itimerWhichSupported itimerProf && !itimerWhichSupported 3 &&
  decodeSyscall (itDecodeState 101 0x7200 0x72A0 0) == .nanosleep 0x7200 0x72A0 &&
  decodeSyscall (itDecodeState 102 itimerReal 0x7020 0) ==
    .getitimer itimerReal 0x7020 &&
  decodeSyscall (itDecodeState 103 itimerVirtual 0x7060 0x70C0) ==
    .setitimer itimerVirtual 0x7060 0x70C0

theorem itimer_constants_and_decode : itConstCheck = true := by
  native_decide

def itMem : Memory :=
  let m := Memory.zero
  -- new relative REAL 100ms
  let m := m.write64 0x7018 100_000
  -- new periodic REAL interval 50ms, value 20ms
  let m := m.write64 0x7068 50_000
  let m := m.write64 0x7078 20_000
  -- ITIMER_VIRTUAL 40ms
  let m := m.write64 0x7178 40_000
  -- ITIMER_PROF 30ms
  let m := m.write64 0x71B8 30_000
  -- bad timeval usec == 1,000,000
  let m := m.write64 0x71F8 1_000_000
  -- nanosleep requests
  let m := m.write64 0x7208 150_000_000
  let m := m.write64 0x7228 130_000_000
  let m := m.write64 0x7248 50_000_000
  let m := m.write64 0x7268 30_000_000
  let m := m.write64 0x7288 1_000_000_000
  -- signalfd mask covering SIGALRM/SIGVTALRM/SIGPROF
  let m := m.write64 0x72C0 (sigBit sigAlrm ||| sigBit sigVtalrm ||| sigBit sigProf)
  -- short REAL 30ms and 50ms ppoll timeout
  let m := m.write64 0x7478 30_000
  let m := m.write64 0x7488 50_000_000
  -- short PROF 25ms and 40ms clock_nanosleep request
  let m := m.write64 0x74B8 25_000
  m.write64 0x74C8 40_000_000

def itSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := itMem } } }
  t1

def itCheck : Bool :=
  let t := itSetup
  -- Validation.
  let (_, rBadGetWhich) := t.applySyscall 1 (.getitimer 3 0x7020)
  let (_, rNullGet) := t.applySyscall 1 (.getitimer itimerReal 0)
  let (_, rBadSetWhich) := t.applySyscall 1 (.setitimer 3 0x7000 0)
  let (_, rNullSet) := t.applySyscall 1 (.setitimer itimerReal 0 0)
  let (_, rBadTv) := t.applySyscall 1 (.setitimer itimerReal 0x71E0 0)
  let (_, rNullSleep) := t.applySyscall 1 (.nanosleep 0 0)
  let (_, rBadSleep) := t.applySyscall 1 (.nanosleep 0x7280 0)
  let (tInit, rInit) := t.applySyscall 1 (.getitimer itimerReal 0x7020)
  -- One-shot REAL 100ms; sleep 150ms raises SIGALRM.
  let (tSet1, rSet1) := tInit.applySyscall 1
    (.setitimer itimerReal 0x7000 0x7040)
  let (tCur1, rCur1) := tSet1.applySyscall 1 (.getitimer itimerReal 0x7080)
  let (tSleep150, rSleep150) := tCur1.applySyscall 1
    (.nanosleep 0x7200 0x72A0)
  let (tAfter150, rAfter150) := tSleep150.applySyscall 1
    (.getitimer itimerReal 0x70A0)
  -- Periodic REAL: interval 50ms, initial 20ms; 130ms sleep crosses 3 expiries.
  let (tSetPeriod, rSetPeriod) := tAfter150.applySyscall 1
    (.setitimer itimerReal 0x7060 0x70C0)
  let (tCurPeriod, rCurPeriod) := tSetPeriod.applySyscall 1
    (.getitimer itimerReal 0x70E0)
  let (tSleep130, rSleep130) := tCurPeriod.applySyscall 1
    (.nanosleep 0x7220 0)
  let (tAfterPeriod, rAfterPeriod) := tSleep130.applySyscall 1
    (.getitimer itimerReal 0x7100)
  -- Disarm periodic REAL, reporting old interval/remaining.
  let (tDisarm, rDisarm) := tAfterPeriod.applySyscall 1
    (.setitimer itimerReal 0x7120 0x70C0)
  let (tAfterDisarm, rAfterDisarm) := tDisarm.applySyscall 1
    (.getitimer itimerReal 0x7140)
  -- ITIMER_VIRTUAL 40ms with 50ms sleep.
  let (tSetVirt, rSetVirt) := tAfterDisarm.applySyscall 1
    (.setitimer itimerVirtual 0x7160 0)
  let (tSleep50, rSleep50) := tSetVirt.applySyscall 1 (.nanosleep 0x7240 0)
  let (tAfterVirt, rAfterVirt) := tSleep50.applySyscall 1
    (.getitimer itimerVirtual 0x7180)
  -- ITIMER_PROF 30ms with 30ms sleep.
  let (tSetProf, rSetProf) := tAfterVirt.applySyscall 1
    (.setitimer itimerProf 0x71A0 0)
  let (tSleep30, rSleep30) := tSetProf.applySyscall 1 (.nanosleep 0x7260 0)
  let (tAfterProf, rAfterProf) := tSleep30.applySyscall 1
    (.getitimer itimerProf 0x71C0)
  -- Consume all three pending signals through signalfd in ascending order.
  let (tSfd, sfd) := tAfterProf.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x72C0 8 sfdNonblock)
  let (tRd1, rRd1) := tSfd.applySyscall 1 (.read sfd 0x72E0 128)
  let (tRd2, rRd2) := tRd1.applySyscall 1 (.read sfd 0x7360 128)
  let (tRd3, rRd3) := tRd2.applySyscall 1 (.read sfd 0x73E0 128)
  let (_, rEmpty) := tRd3.applySyscall 1 (.read sfd 0x72E0 128)
  -- ppoll timeout 50ms fires short REAL 30ms timer.
  let (tShortReal, _) := tRd3.applySyscall 1
    (.setitimer itimerReal 0x7460 0)
  let (tPPoll, rPPoll) := tShortReal.applySyscall 1
    (.ppoll 0 0 0x7480 0 8)
  let (tAfterPPoll, _) := tPPoll.applySyscall 1 (.getitimer itimerReal 0x7020)
  -- clock_nanosleep 40ms fires short PROF 25ms timer.
  let (tShortProf, _) := tAfterPPoll.applySyscall 1
    (.setitimer itimerProf 0x74A0 0)
  let (tClockSleep, rClockSleep) := tShortProf.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x74C0 0)
  let tFinal := tClockSleep
  match tFinal.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rBadGetWhich == errnoValue einval && rNullGet == errnoValue efault &&
      rBadSetWhich == errnoValue einval && rNullSet == errnoValue efault &&
      rBadTv == errnoValue einval && rNullSleep == errnoValue efault &&
      rBadSleep == errnoValue einval &&
      rInit == 0 && m.read64 0x7020 == 0 && m.read64 0x7038 == 0 &&
      rSet1 == 0 && m.read64 0x7040 == 0 &&
      rCur1 == 0 && m.read64 0x7090 == 0 && m.read64 0x7098 == 100_000 &&
      rSleep150 == 0 && tSleep150.virtualNs == 150_000_000 &&
      m.read64 0x72A0 == 0 && m.read64 0x72A8 == 0 &&
      rAfter150 == 0 && m.read64 0x70B0 == 0 && m.read64 0x70B8 == 0 &&
      ((tAfter150.find? 1).map (fun q => q.signals.pending) == some (sigBit sigAlrm)) &&
      rSetPeriod == 0 &&
      rCurPeriod == 0 && m.read64 0x70F0 == 0 && m.read64 0x70F8 == 20_000 &&
      m.read64 0x70E8 == 50_000 &&
      rSleep130 == 0 && tSleep130.virtualNs == 280_000_000 &&
      rAfterPeriod == 0 && m.read64 0x7108 == 50_000 && m.read64 0x7118 == 40_000 &&
      ((tAfterPeriod.find? 1).map (fun q => q.signals.pending) == some (sigBit sigAlrm)) &&
      rDisarm == 0 && m.read64 0x70C8 == 50_000 && m.read64 0x70D8 == 40_000 &&
      rAfterDisarm == 0 && m.read64 0x7140 == 0 && m.read64 0x7158 == 0 &&
      rSetVirt == 0 && rSleep50 == 0 && tSleep50.virtualNs == 330_000_000 &&
      rAfterVirt == 0 && m.read64 0x7180 == 0 && m.read64 0x7198 == 0 &&
      ((tAfterVirt.find? 1).map (fun q => q.signals.pending) ==
        some (sigBit sigAlrm ||| sigBit sigVtalrm)) &&
      rSetProf == 0 && rSleep30 == 0 && tSleep30.virtualNs == 360_000_000 &&
      rAfterProf == 0 && m.read64 0x71C0 == 0 && m.read64 0x71D8 == 0 &&
      ((tAfterProf.find? 1).map (fun q => q.signals.pending) ==
        some (sigBit sigAlrm ||| sigBit sigVtalrm ||| sigBit sigProf)) &&
      sfd == 3 && rRd1 == 128 && rRd2 == 128 && rRd3 == 128 &&
      m.read32 0x72E0 == sigAlrm.toUInt32 && m.read32 0x7360 == sigVtalrm.toUInt32 &&
      m.read32 0x73E0 == sigProf.toUInt32 && rEmpty == errnoValue eagain &&
      ((tRd3.find? 1).map (fun q => q.signals.pending) == some 0) &&
      rPPoll == 0 && tPPoll.virtualNs == 410_000_000 &&
      ((tAfterPPoll.find? 1).map (fun q => q.signals.pending) == some (sigBit sigAlrm)) &&
      rClockSleep == 0 && tClockSleep.virtualNs == 450_000_000 &&
      ((tClockSleep.find? 1).map (fun q => q.signals.pending) ==
        some (sigBit sigAlrm ||| sigBit sigProf))
  | none => false

theorem nanosleep_getitimer_setitimer_virtual_time_and_signals :
    itCheck = true := by
  native_decide
