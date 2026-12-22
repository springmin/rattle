-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Coherent clock_gettime/clock_getres/clock_nanosleep semantics integrated
    with virtual time and timerfd clock domains (realtime epoch base plus
    monotonic/boottime elapsed time). -/

def clkDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def clkConstCheck : Bool :=
  sysClockGettime == 113 && sysClockGetres == 114 && sysClockNanosleep == 115 &&
  clockRealtime == 0 && clockMonotonic == 1 && clockBoottime == 7 &&
  timerAbstime == 1 && nanosPerSec == 1000000000 &&
  clockRealtimeBaseNs == 1700000000000000123 && clockResolutionNs == 1 &&
  clockIdSupported clockRealtime && clockIdSupported clockMonotonic &&
  clockIdSupported clockBoottime && !clockIdSupported 2 &&
  clockNowNs clockRealtime 250_000_000 == 1700000000250000123 &&
  clockNowNs clockMonotonic 250_000_000 == 250_000_000 &&
  clockNowNs clockBoottime 250_000_000 == 250_000_000 &&
  decodeSyscall (clkDecodeState 113 clockRealtime 0x7300 0 0) ==
    .clockGettime clockRealtime 0x7300 &&
  decodeSyscall (clkDecodeState 114 clockMonotonic 0x70C0 0 0) ==
    .clockGetres clockMonotonic 0x70C0 &&
  decodeSyscall (clkDecodeState 115 clockRealtime timerAbstime 0x7000 0x70E0) ==
    .clockNanosleep clockRealtime timerAbstime 0x7000 0x70E0

theorem clock_constants_helpers_and_decode : clkConstCheck = true := by
  native_decide

def clkMem : Memory :=
  let m := Memory.zero
  -- 0x7000: relative 250ms
  let m := m.write64 0x7008 250_000_000
  -- 0x7020: absolute monotonic 600ms
  let m := m.write64 0x7028 600_000_000
  -- 0x7040: absolute realtime = base + 800ms
  let m := m.write64 0x7040 1700000000
  let m := m.write64 0x7048 800000123
  -- 0x7060: past absolute monotonic 100ms
  let m := m.write64 0x7068 100_000_000
  -- 0x7080: invalid timespec nsec
  m.write64 0x7088 1_000_000_000

def clkSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := clkMem } } }
  t1

def clkSyscallCheck : Bool :=
  let t := clkSetup
  let (_, rBadClkGet) := t.applySyscall 1 (.clockGettime 2 0x7300)
  let (_, rNullTs) := t.applySyscall 1 (.clockGettime clockRealtime 0)
  let (tRt0, rRt0) := t.applySyscall 1 (.clockGettime clockRealtime 0x7300)
  let (tMono0, rMono0) := tRt0.applySyscall 1 (.clockGettime clockMonotonic 0x7320)
  let (tBoot0, rBoot0) := tMono0.applySyscall 1 (.clockGettime clockBoottime 0x7340)
  let (_, rBadRes) := tBoot0.applySyscall 1 (.clockGetres 2 0x70C0)
  let (_, rNullRes) := tBoot0.applySyscall 1 (.clockGetres clockMonotonic 0)
  let (tRes, rRes) := tBoot0.applySyscall 1 (.clockGetres clockBoottime 0x70C0)
  let (_, rBadSleepClk) := tRes.applySyscall 1
    (.clockNanosleep 2 0 0x7000 0x70E0)
  let (_, rBadSleepFlags) := tRes.applySyscall 1
    (.clockNanosleep clockMonotonic 2 0x7000 0x70E0)
  let (_, rNullReq) := tRes.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0 0x70E0)
  let (_, rBadNsec) := tRes.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x7080 0x70E0)
  let (tRel, rRel) := tRes.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x7000 0x70E0)
  let (tC250Rt, rC250Rt) := tRel.applySyscall 1 (.clockGettime clockRealtime 0x7360)
  let (tC250Mono, rC250Mono) := tC250Rt.applySyscall 1
    (.clockGettime clockMonotonic 0x7380)
  let (tAbs, rAbs) := tC250Mono.applySyscall 1
    (.clockNanosleep clockMonotonic timerAbstime 0x7020 0)
  let (tC600Mono, rC600Mono) := tAbs.applySyscall 1
    (.clockGettime clockMonotonic 0x73A0)
  let (tPast, rPast) := tC600Mono.applySyscall 1
    (.clockNanosleep clockMonotonic timerAbstime 0x7060 0)
  let (tRt800, rRtAbs) := tPast.applySyscall 1
    (.clockNanosleep clockRealtime timerAbstime 0x7040 0x70E0)
  let (tFinal, rFinal) := tRt800.applySyscall 1
    (.clockGettime clockRealtime 0x73C0)
  match tFinal.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rBadClkGet == errnoValue einval && rNullTs == errnoValue efault &&
      rRt0 == 0 && rMono0 == 0 && rBoot0 == 0 &&
      m.read64 0x7300 == 1700000000 && m.read64 0x7308 == 123 &&
      m.read64 0x7320 == 0 && m.read64 0x7328 == 0 &&
      m.read64 0x7340 == 0 && m.read64 0x7348 == 0 &&
      rBadRes == errnoValue einval && rNullRes == 0 && rRes == 0 &&
      m.read64 0x70C0 == 0 && m.read64 0x70C8 == 1 &&
      rBadSleepClk == errnoValue einval &&
      rBadSleepFlags == errnoValue einval &&
      rNullReq == errnoValue efault && rBadNsec == errnoValue einval &&
      rRel == 0 && tRel.virtualNs == 250_000_000 &&
      m.read64 0x70E0 == 0 && m.read64 0x70E8 == 0 &&
      rC250Rt == 0 && rC250Mono == 0 &&
      m.read64 0x7360 == 1700000000 && m.read64 0x7368 == 250000123 &&
      m.read64 0x7380 == 0 && m.read64 0x7388 == 250_000_000 &&
      rAbs == 0 && tAbs.virtualNs == 600_000_000 &&
      rC600Mono == 0 &&
      m.read64 0x73A0 == 0 && m.read64 0x73A8 == 600_000_000 &&
      rPast == 0 && tPast.virtualNs == 600_000_000 &&
      rRtAbs == 0 && tRt800.virtualNs == 800_000_000 &&
      rFinal == 0 &&
      m.read64 0x73C0 == 1700000000 && m.read64 0x73C8 == 800000123
  | none => false

theorem clock_gettime_getres_and_nanosleep : clkSyscallCheck = true := by
  native_decide

def clkTimerMem : Memory :=
  let m := Memory.zero
  -- 0x7000: monotonic timerfd relative 100ms
  let m := m.write64 0x7018 100_000_000
  -- 0x7040: realtime timerfd relative 50ms
  let m := m.write64 0x7058 50_000_000
  -- 0x7080: relative sleep 150ms
  let m := m.write64 0x7088 150_000_000
  -- 0x70A0: relative sleep 60ms
  let m := m.write64 0x70A8 60_000_000
  -- 0x70C0: relative sleep 100ms
  let m := m.write64 0x70C8 100_000_000
  -- 0x70E0: realtime timerfd absolute = base + 300ms
  let m := m.write64 0x70F0 1700000000
  m.write64 0x70F8 300000123

def clkTimerSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := clkTimerMem } } }
  t1

def clkTimerfdIntegrationCheck : Bool :=
  let t := clkTimerSetup
  let (t1, fdMono) := t.applySyscall 1
    (.timerfdCreate clockMonotonic tfdNonblock)
  let (t2, fdRt) := t1.applySyscall 1
    (.timerfdCreate clockRealtime tfdNonblock)
  let (t3, rSetMono) := t2.applySyscall 1
    (.timerfdSettime fdMono 0 0x7000 0)
  let (t4, rSleep150) := t3.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x7080 0)
  let (t5, rReadMono) := t4.applySyscall 1 (.read fdMono 0x7100 8)
  let (t6, rSetRt) := t5.applySyscall 1
    (.timerfdSettime fdRt 0 0x7040 0)
  let (t7, rSleep60) := t6.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x70A0 0)
  let (t8, rReadRt) := t7.applySyscall 1 (.read fdRt 0x7120 8)
  let (t9, rSetRtAbs) := t8.applySyscall 1
    (.timerfdSettime fdRt timerAbstime 0x70E0 0)
  let (t10, rSleep100) := t9.applySyscall 1
    (.clockNanosleep clockMonotonic 0 0x70C0 0)
  let (t11, rReadRtAbs) := t10.applySyscall 1 (.read fdRt 0x7140 8)
  match t11.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      fdMono == 3 && fdRt == 4 &&
      rSetMono == 0 && rSleep150 == 0 && t4.virtualNs == 150_000_000 &&
      rReadMono == 8 && m.read64 0x7100 == 1 &&
      rSetRt == 0 && rSleep60 == 0 && t7.virtualNs == 210_000_000 &&
      rReadRt == 8 && m.read64 0x7120 == 1 &&
      rSetRtAbs == 0 && rSleep100 == 0 && t10.virtualNs == 310_000_000 &&
      rReadRtAbs == 8 && m.read64 0x7140 == 1 &&
      t11.virtualNs == 310_000_000 && t11.timerfds.length == 2
  | none => false

theorem clock_virtual_time_timerfd_integration :
    clkTimerfdIntegrationCheck = true := by
  native_decide
