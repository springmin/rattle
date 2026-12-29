-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Misc process/filesystem/syscall core: lookup_dcookie(18), umount2(39),
    mount(40), restart_syscall(128), clock_adjtime(266)/clock_adjtime64(405)
    and kcmp(272). -/

def m2DecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def m2Decode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (m2DecodeState nr a0 a1 a2 a3 a4 a5)

def m2ConstCheck : Bool :=
  sysLookupDcookie == 18 && sysUmount2 == 39 && sysMount == 40 &&
  sysRestartSyscall == 128 && sysClockAdjtime == 266 &&
  sysClockAdjtime64 == 405 && sysKcmp == 272 &&
  mountLegacySupportedFlagsMask == 52431935 && mountRemountFlag == 32 &&
  umount2SupportedFlagsMask == 15 && kcmpFile == 0 && kcmpVm == 1 &&
  kcmpFiles == 2 && kcmpFs == 3 && kcmpSighand == 4 && kcmpIo == 5 &&
  kcmpSysvsem == 6 && kcmpEpollTfd == 7 &&
  adjOffset == 1 && adjFrequency == 2 && adjMaxerror == 4 &&
  adjEsterror == 8 && adjStatus == 16 && adjTimeconst == 32 &&
  adjTai == 128 && adjSetoffset == 256 && adjMicro == 4096 &&
  adjNano == 8192 && adjTick == 16384 && adjOffsetSingleshot == 32769 &&
  adjOffsetSsRead == 40961 && adjBasicModesMask == 29119 &&
  adjModeSupported 0 && adjModeSupported adjOffset &&
  adjModeSupported adjOffsetSingleshot && adjModeSupported adjOffsetSsRead &&
  !adjModeSupported 1048576 &&
  m2Decode 18 0x3000 0x3100 0 0 0 0 ==
    .unknown 18 0x3000 0x3100 0 0 0 0 &&
  m2Decode 39 0x3000 0 0 0 0 0 == .unknown 39 0x3000 0 0 0 0 0 &&
  m2Decode 40 0x3000 0x3100 0x3200 0 0 0 ==
    .unknown 40 0x3000 0x3100 0x3200 0 0 0 &&
  m2Decode 128 0 0 0 0 0 0 == .unknown 128 0 0 0 0 0 0 &&
  m2Decode 266 0 0x4000 0 0 0 0 == .unknown 266 0 0x4000 0 0 0 0 &&
  m2Decode 405 0 0x4000 0 0 0 0 == .unknown 405 0 0x4000 0 0 0 0 &&
  m2Decode 272 1 1 0 0 0 0 == .unknown 272 1 1 0 0 0 0

theorem misc2_constants_and_decode : m2ConstCheck = true := by
  native_decide

def m2PutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def m2Memory : Memory :=
  let m := m2PutCStr Memory.zero 0x3000 "source"
  let m := m2PutCStr m 0x3100 "mnt"
  let m := m2PutCStr m 0x3200 "tmpfs"
  let m := m2PutCStr m 0x3300 "opt"
  let m := m2PutCStr m 0x3400 "missing"
  let m := m2PutCStr m 0x3500 "file"
  let m := (m.write32 0x4000 0).write64 0x4008 0
  let m := (m.write32 0x4028 0).write64 0x4048 0
  let m := m.write64 0x4050 0
  m

def m2MountByPath (t : ProcessTable) (path : String) : Bool :=
  (t.mountFindAttached? path).isSome

def m2Check : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m2Memory } } }
  let tFs := { t0 with directories := ["mnt"], filesystem := [("file", [])] }
  let (tRoot, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000, machine := { cpu := { mem := m2Memory } } }
  -- lookup_dcookie permission/pointer/cookie errors.
  let (_, rDcRoot) := tFs.applySyscall 1
    (.unknown sysLookupDcookie 1 0x3300 16 0 0 0)
  let (_, rDcNull) := tFs.applySyscall 1
    (.unknown sysLookupDcookie 1 0 16 0 0 0)
  let (_, rDcZeroLen) := tFs.applySyscall 1
    (.unknown sysLookupDcookie 1 0x3300 0 0 0 0)
  let (_, rDcUser) := tRoot.applySyscall 1
    (.unknown sysLookupDcookie 1 0x3300 16 0 0 0)
  let dcOk := rDcRoot == errnoValue einval &&
    rDcNull == errnoValue efault && rDcZeroLen == errnoValue erange &&
    rDcUser == errnoValue eperm
  -- restart_syscall returns EINTR in a non-restart context.
  let (_, rRestart) := tFs.applySyscall 1
    (.unknown sysRestartSyscall 0 0 0 0 0 0)
  let restartOk := rRestart == errnoValue eintr
  -- mount legacy create, remount and errors.
  let (tMounted, rMount) := tFs.applySyscall 1
    (.unknown sysMount 0x3000 0x3100 0x3200 0 0 0)
  let mountOk := rMount == 0 && m2MountByPath tMounted "mnt" &&
    (match tMounted.mountFindAttached? "mnt" with
     | some (_, m) => m.sourcePath == "source" && m.fsType == "tmpfs" &&
         m.mountAttr == 0
     | none => false)
  let (tRemount, rRemount) := tMounted.applySyscall 1
    (.unknown sysMount 0x3000 0x3100 0x3200 mountRemountFlag 0 0)
  let remountOk := rRemount == 0 &&
    (match tRemount.mountFindAttached? "mnt" with
     | some (_, m) => m.mountAttr == mountRemountFlag
     | none => false)
  let (_, rMountBadFlags) := tFs.applySyscall 1
    (.unknown sysMount 0x3000 0x3100 0x3200 1073741824 0 0)
  let (_, rMountNull) := tFs.applySyscall 1
    (.unknown sysMount 0 0x3100 0x3200 0 0 0)
  let (_, rMountMissing) := tFs.applySyscall 1
    (.unknown sysMount 0x3000 0x3400 0x3200 0 0 0)
  let (_, rMountFile) := tFs.applySyscall 1
    (.unknown sysMount 0x3000 0x3500 0x3200 0 0 0)
  let (_, rMountEmptyFs) := tFs.applySyscall 1
    (.unknown sysMount 0x3000 0x3100 0x3300 0 0 0)
  let mountErrors := rMountBadFlags == errnoValue einval &&
    rMountNull == errnoValue efault && rMountMissing == errnoValue enoent &&
    rMountFile == errnoValue enotdir && rMountEmptyFs == 0
  -- umount2 removes mount and validates flags/target.
  let (tUmounted, rUmount) := tMounted.applySyscall 1
    (.unknown sysUmount2 0x3100 0 0 0 0 0)
  let umountOk := rUmount == 0 && !m2MountByPath tUmounted "mnt"
  let (_, rUmountAgain) := tUmounted.applySyscall 1
    (.unknown sysUmount2 0x3100 0 0 0 0 0)
  let (_, rUmountBadFlags) := tMounted.applySyscall 1
    (.unknown sysUmount2 0x3100 16 0 0 0 0)
  let (_, rUmountNull) := tMounted.applySyscall 1
    (.unknown sysUmount2 0 0 0 0 0 0)
  let (_, rUmountMissing) := tMounted.applySyscall 1
    (.unknown sysUmount2 0x3400 0 0 0 0 0)
  let umountErrors := rUmountAgain == errnoValue einval &&
    rUmountBadFlags == errnoValue einval && rUmountNull == errnoValue efault &&
    rUmountMissing == errnoValue einval
  -- clock_adjtime query/update and validation, root and non-root.
  let (tClock0, rClock0) := tFs.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let mClock0 := match tClock0.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let clockQueryOk := rClock0 == 0 && tClock0.timexModes == 0 &&
    (mClock0.read64 0x4048).toNat != 0
  -- set modes/offset/status using prepared memory at 0x4000
  let memSet := let m := (m2Memory.write32 0x4000 (adjOffset ||| adjStatus ||| adjMicro).toUInt32)
    let m := m.write64 0x4008 12345
    m.write32 0x4028 7
  let (tFsSet, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memSet } } }
  let (tClockSet, rClockSet) := tFsSet.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let mClockSet := match tClockSet.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let clockSetOk := rClockSet == 0 && tClockSet.timexOffset == 12345 &&
    tClockSet.timexStatus == 7 && (mClockSet.read64 0x4008).toNat == 12345 &&
    (mClockSet.read32 0x4028).toNat == 7
  let (_, rClockAlias) := tFs.applySyscall 1
    (.unknown sysClockAdjtime64 0 0x4000 0 0 0 0)
  let (_, rClockBadClock) := tFs.applySyscall 1
    (.unknown sysClockAdjtime 99 0x4000 0 0 0 0)
  let (_, rClockNull) := tFs.applySyscall 1
    (.unknown sysClockAdjtime 0 0 0 0 0 0)
  let memMicroNano := (m2Memory.write32 0x4000 (adjMicro ||| adjNano).toUInt32)
  let (tFsMn, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memMicroNano } } }
  let (_, rClockMicroNano) := tFsMn.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let memUnsupported := m2Memory.write32 0x4000 1048576
  let (tFsUnsupported, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memUnsupported } } }
  let (_, rClockUnsupported) := tFsUnsupported.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let (_, rUserClock) := tRoot.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let memUserSet := (m2Memory.write32 0x4000 adjOffset.toUInt32)
  let (tRootSet, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000, machine := { cpu := { mem := memUserSet } } }
  let (_, rUserClockSet) := tRootSet.applySyscall 1
    (.unknown sysClockAdjtime 0 0x4000 0 0 0 0)
  let clockErrors := rClockAlias == 0 && rClockBadClock == errnoValue einval &&
    rClockNull == errnoValue efault && rClockMicroNano == errnoValue einval &&
    rClockUnsupported == errnoValue einval && rUserClock == 0 &&
    rUserClockSet == errnoValue eperm
  -- kcmp comparison/validation and permission.
  let (tChild, _) := tFs.spawn {}
  let (tTwo, _) := tChild.spawn {}
  let (_, rKcmpSameVm) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 1 kcmpVm 0 0 0)
  let (_, rKcmpDiffVm) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpVm 0 0 0)
  let (_, rKcmpSameFd) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpFile 0 0 0)
  let (_, rKcmpDiffFd) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpFile 0 1 0)
  let (_, rKcmpBadFd) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpFile 99 0 0)
  let (_, rKcmpBadType) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 8 0 0 0)
  let (_, rKcmpEpoll) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpEpollTfd 0 0 0)
  let (_, rKcmpMissing) := tTwo.applySyscall 1
    (.unknown sysKcmp 1 99 kcmpVm 0 0 0)
  let (tRootTwo, _) := tRoot.spawn { uid := 0 }
  let (_, rKcmpPerm) := tRootTwo.applySyscall 1
    (.unknown sysKcmp 1 2 kcmpVm 0 0 0)
  let kcmpOk := rKcmpSameVm == 0 && rKcmpDiffVm == 3 &&
    rKcmpSameFd == 0 && rKcmpDiffFd == 3 && rKcmpBadFd == errnoValue ebadf &&
    rKcmpBadType == errnoValue einval &&
    rKcmpEpoll == errnoValue eopnotsupp &&
    rKcmpMissing == errnoValue esrch && rKcmpPerm == errnoValue eperm
  dcOk && restartOk && mountOk && remountOk && mountErrors && umountOk &&
  umountErrors && clockQueryOk && clockSetOk && clockErrors && kcmpOk

theorem misc2_core_semantics : m2Check = true := by
  native_decide
