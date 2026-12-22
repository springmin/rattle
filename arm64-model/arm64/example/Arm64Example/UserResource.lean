-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! umask(166), getrusage(165), sysinfo(179) and times(153): process umask
    save/restore, virtual-time CPU accounting in timeval/tms, deterministic
    sysinfo uptime/memory/process fields and struct validation. -/

def resDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def resConstCheck : Bool :=
  sysUmask == 166 && sysGetrusage == 165 && sysSysinfo == 179 && sysTimes == 153 &&
  umaskDefault == 0x12 && umaskMask == 0x1FF &&
  rusageSelf == 0 && rusageChildren == 0xFFFFFFFFFFFFFFFF && rusageThread == 1 &&
  rusageStructSize == 144 && rusageUtimeOffset == 0 && rusageStimeOffset == 16 &&
  rusageMaxrssOffset == 32 && rusageMinfltOffset == 64 && rusageMajfltOffset == 72 &&
  rusageNsignalsOffset == 120 && rusageNvcswOffset == 128 && rusageNivcswOffset == 136 &&
  sysinfoStructSize == 112 && sysinfoUptimeOffset == 0 && sysinfoLoadsOffset == 8 &&
  sysinfoTotalramOffset == 32 && sysinfoFreeramOffset == 40 && sysinfoProcsOffset == 80 &&
  sysinfoTotalhighOffset == 88 && sysinfoMemUnitOffset == 104 &&
  sysinfoTotalRam == 67108864 && sysinfoFreeRam == 33554432 && sysinfoMemUnit == 1 &&
  clockTck == 100 && tmsStructSize == 32 && tmsUtimeOffset == 0 && tmsStimeOffset == 8 &&
  tmsCutimeOffset == 16 && tmsCstimeOffset == 24 &&
  nsToTicks 1_250_000_000 == 125 && nsToTicks 0 == 0 &&
  decodeSyscall (resDecodeState 166 0x1FF 0) == .umask 0x1FF &&
  decodeSyscall (resDecodeState 165 rusageSelf 0x7080) == .getrusage rusageSelf 0x7080 &&
  decodeSyscall (resDecodeState 179 0x7280 0) == .sysinfo 0x7280 &&
  decodeSyscall (resDecodeState 153 0x7040 0) == .times 0x7040

theorem resource_constants_and_decode : resConstCheck = true := by
  native_decide

def resMem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x7000 1
  m.write64 0x7008 250_000_000

def resSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := resMem } } }
  t1

def resCheck : Bool :=
  let t := resSetup
  -- umask save/restore and masking to 0777.
  let (tU1, rU0) := t.applySyscall 1 (.umask 0x3F)
  let (tU2, rU1) := tU1.applySyscall 1 (.umask 0)
  let (tU3, rU2) := tU2.applySyscall 1 (.umask 0xFFFF)
  let (tU4, rU3) := tU3.applySyscall 1 (.umask umaskDefault)
  -- times before and after a 1.25s virtual sleep.
  let (_, rT0) := tU4.applySyscall 1 (.times 0x7040)
  let (tSleep, rSleep) := tU4.applySyscall 1 (.nanosleep 0x7000 0)
  let (tTimes, rTimes) := tSleep.applySyscall 1 (.times 0x7040)
  let (_, rTimesNull) := tTimes.applySyscall 1 (.times 0)
  -- getrusage validation and per-selftype reports.
  let (_, rRusBad) := tTimes.applySyscall 1 (.getrusage 2 0x7080)
  let (_, rRusNull) := tTimes.applySyscall 1 (.getrusage rusageSelf 0)
  let (tRusSelf, rRusSelf) := tTimes.applySyscall 1 (.getrusage rusageSelf 0x7080)
  let (tRusChild, rRusChild) := tRusSelf.applySyscall 1
    (.getrusage rusageChildren 0x7120)
  let (tRusThread, rRusThread) := tRusChild.applySyscall 1
    (.getrusage rusageThread 0x71C0)
  -- sysinfo validation and fields.
  let (_, rInfoNull) := tRusThread.applySyscall 1 (.sysinfo 0)
  let (tInfo, rInfo) := tRusThread.applySyscall 1 (.sysinfo 0x7280)
  let tFinal := tInfo
  match tFinal.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rU0 == umaskDefault &&
      ((tU1.find? 1).map (fun q => q.umask) == some 0x3F) &&
      rU1 == 0x3F && ((tU2.find? 1).map (fun q => q.umask) == some 0) &&
      rU2 == 0 && ((tU3.find? 1).map (fun q => q.umask) == some umaskMask) &&
      rU3 == umaskMask && p.umask == umaskDefault &&
      rT0 == 0 &&
      rSleep == 0 && tSleep.virtualNs == 1_250_000_000 &&
      rTimes == 125 && rTimesNull == 125 &&
      m.read64 0x7040 == 125 && m.read64 0x7048 == 0 &&
      m.read64 0x7050 == 0 && m.read64 0x7058 == 0 &&
      rRusBad == errnoValue einval && rRusNull == errnoValue efault &&
      rRusSelf == 0 &&
      m.read64 0x7080 == 1 && m.read64 0x7088 == 250_000 &&
      m.read64 0x7090 == 0 && m.read64 0x7098 == 0 &&
      m.read64 0x70A0 == 0 && m.read64 0x70C0 == 0 &&
      m.read64 0x70C8 == 0 && m.read64 0x70F8 == 0 &&
      m.read64 0x7100 == 0 && m.read64 0x7108 == 0 &&
      rRusChild == 0 &&
      m.read64 0x7120 == 0 && m.read64 0x7128 == 0 &&
      m.read64 0x7130 == 0 && m.read64 0x7138 == 0 &&
      rRusThread == 0 &&
      m.read64 0x71C0 == 1 && m.read64 0x71C8 == 250_000 &&
      rInfoNull == errnoValue efault && rInfo == 0 &&
      m.read64 0x7280 == 1 &&
      m.read64 0x7288 == 0 && m.read64 0x7290 == 0 && m.read64 0x7298 == 0 &&
      m.read64 0x72A0 == sysinfoTotalRam &&
      m.read64 0x72A8 == sysinfoFreeRam &&
      m.read64 0x72D0 == 1 &&
      m.read64 0x72D8 == 0 &&
      m.read32 0x72E8 == sysinfoMemUnit.toUInt32 &&
      ((tInfo.find? 1).map (fun q => q.umask) == some umaskDefault)
  | none => false

theorem umask_times_rusage_sysinfo_semantics : resCheck = true := by
  native_decide
