-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! gettimeofday(169): deterministic realtime timeval output, obsolete
    timezone zeroing, NULL pointer handling and virtual-time advancement. -/

def gtdDecodeState (nr tv tz : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) tv
      |>.set (x 1) tz }

def gtdConstCheck : Bool :=
  sysGettimeofday == 169 &&
  decodeSyscall (gtdDecodeState 169 0x7000 0x7010) ==
    .gettimeofday 0x7000 0x7010

theorem gettimeofday_constants_and_decode : gtdConstCheck = true := by
  native_decide

private def gtdBaseSec : UInt64 := clockRealtimeBaseNs / nanosPerSec
private def gtdBaseUsec : UInt64 := (clockRealtimeBaseNs % nanosPerSec) / 1000

def gtdMem : Memory :=
  let m := Memory.zero
  let m := m.write8 0x6FFF 0xBB
  let m := m.write8 0x7018 0xAA
  let m := m.write64 0x7030 0xFFFFFFFFFFFFFFFF
  let m := m.write64 0x7200 5
  let m := m.write64 0x7208 500_000_000
  m

def gtdSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := gtdMem } } }
  t

def gtdCheck : Bool :=
  let t := gtdSetup
  let (tBoth, rBoth) := t.applySyscall 1 (.gettimeofday 0x7000 0x7010)
  let bothOk := match tBoth.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        m.read64 0x7000 == gtdBaseSec &&
        m.read64 0x7008 == gtdBaseUsec &&
        m.read64 0x7010 == 0 &&
        m.read8 0x6FFF == 0xBB && m.read8 0x7018 == 0xAA
  let (_, rNull) := t.applySyscall 1 (.gettimeofday 0 0)
  let (tTz, rTz) := t.applySyscall 1 (.gettimeofday 0 0x7030)
  let tzOk := match tTz.find? 1 with
    | none => false
    | some p => p.machine.cpu.mem.read64 0x7030 == 0
  let (tTv, rTv) := t.applySyscall 1 (.gettimeofday 0x7020 0)
  let tvOk := match tTv.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        m.read64 0x7020 == gtdBaseSec && m.read64 0x7028 == gtdBaseUsec &&
        m.read64 0x7030 == 0xFFFFFFFFFFFFFFFF
  let (tSleep, rSleep) := t.applySyscall 1 (.nanosleep 0x7200 0)
  let (tAfter, rAfter) := tSleep.applySyscall 1 (.gettimeofday 0x7000 0x7010)
  let afterOk := match tAfter.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        tAfter.virtualNs == 5_500_000_000 &&
        m.read64 0x7000 == 1700000005 &&
        m.read64 0x7008 == 500000 &&
        m.read64 0x7010 == 0 &&
        m.read8 0x6FFF == 0xBB && m.read8 0x7018 == 0xAA
  let (_, rBadPid) := t.applySyscall 99 (.gettimeofday 0x7000 0x7010)
  rBoth == 0 && bothOk && rNull == 0 && rTz == 0 && tzOk &&
  rTv == 0 && tvOk && rSleep == 0 && rAfter == 0 && afterOk &&
  rBadPid == errnoValue esrch

theorem gettimeofday_semantics : gtdCheck = true := by
  native_decide
