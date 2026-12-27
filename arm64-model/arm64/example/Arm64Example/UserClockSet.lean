-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! clock_settime(112)/settimeofday(170): root-only realtime base updates,
    propagation to clock_gettime/gettimeofday and virtual-time advancement,
    obsolete timezone zeroing, timespec/timeval validation and non-root EPERM. -/

def csDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def csConstCheck : Bool :=
  sysClockSettime == 112 && sysSettimeofday == 170 &&
  decodeSyscall (csDecodeState 112 clockRealtime 0x6000) ==
    .clockSettime clockRealtime 0x6000 &&
  decodeSyscall (csDecodeState 170 0x6040 0x6080) ==
    .settimeofday 0x6040 0x6080

theorem clock_settime_settimeofday_constants_and_decode : csConstCheck = true := by
  native_decide

def csMem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x6000 1_750_000_000
  let m := m.write64 0x6008 500_000_000
  let m := m.write64 0x6020 1_750_000_000
  let m := m.write64 0x6028 1_000_000_000
  let m := m.write64 0x6040 1_760_000_000
  let m := m.write64 0x6048 250_000
  let m := m.write64 0x6060 1_760_000_000
  let m := m.write64 0x6068 1_000_000
  let m := m.write64 0x6080 0xAAAAAAAAAAAAAAAA
  m

def csSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := csMem } } }
  t

private def csMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def csCheck : Bool :=
  let t := csSetup
  let (_, rBadClock) := t.applySyscall 1 (.clockSettime clockMonotonic 0x6000)
  let (_, rNullTs) := t.applySyscall 1 (.clockSettime clockRealtime 0)
  let (_, rBadNs) := t.applySyscall 1 (.clockSettime clockRealtime 0x6020)
  let (tSet, rSet) := t.applySyscall 1 (.clockSettime clockRealtime 0x6000)
  let (tGet, rGet) := tSet.applySyscall 1 (.clockGettime clockRealtime 0x6100)
  let mGet := csMemOf tGet
  let (tTod, rTod) := tSet.applySyscall 1 (.gettimeofday 0x6120 0x6140)
  let mTod := csMemOf tTod
  let tAdv := tSet.advanceVirtualTime 2_000_000_000
  let (tGet2, rGet2) := tAdv.applySyscall 1 (.clockGettime clockRealtime 0x6100)
  let mGet2 := csMemOf tGet2
  let (tSetTod, rSetTod) := tSet.applySyscall 1 (.settimeofday 0x6040 0x6080)
  let (tGet3, rGet3) := tSetTod.applySyscall 1 (.gettimeofday 0x6120 0)
  let mGet3 := csMemOf tGet3
  let (_, rBadUsec) := tSet.applySyscall 1 (.settimeofday 0x6060 0)
  let (_, rNullTod) := tSet.applySyscall 1 (.settimeofday 0 0)
  let (tUser, _) := tSet.applySyscall 1 (.setuid 1000)
  let (_, rUserClock) := tUser.applySyscall 1 (.clockSettime clockRealtime 0x6000)
  let (_, rUserTod) := tUser.applySyscall 1 (.settimeofday 0x6040 0)
  rBadClock == errnoValue einval && rNullTs == errnoValue efault &&
  rBadNs == errnoValue einval && rSet == 0 &&
  rGet == 0 && mGet.read64 0x6100 == 1_750_000_000 &&
  mGet.read64 0x6108 == 500_000_000 &&
  rTod == 0 && mTod.read64 0x6120 == 1_750_000_000 &&
  mTod.read64 0x6128 == 500_000 && mTod.read64 0x6140 == 0 &&
  rGet2 == 0 && mGet2.read64 0x6100 == 1_750_000_002 &&
  mGet2.read64 0x6108 == 500_000_000 &&
  rSetTod == 0 && (csMemOf tSetTod).read64 0x6080 == 0 &&
  rGet3 == 0 && mGet3.read64 0x6120 == 1_760_000_000 &&
  mGet3.read64 0x6128 == 250_000 &&
  rBadUsec == errnoValue einval && rNullTod == 0 &&
  rUserClock == errnoValue eperm && rUserTod == errnoValue eperm

theorem clock_settime_settimeofday_semantics : csCheck = true := by
  native_decide
