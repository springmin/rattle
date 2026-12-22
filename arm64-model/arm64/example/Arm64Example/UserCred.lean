-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux credential syscalls: setresuid/getresuid, setreuid, setuid,
    setresgid/getresgid, setregid, setgid, setfsuid/setfsgid, and
    getgroups/setgroups with root privilege checks and saved-ID transitions. -/

def credDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def credConstCheck : Bool :=
  sysSetregid == 143 && sysSetgid == 144 && sysSetreuid == 145 &&
  sysSetuid == 146 && sysSetresuid == 147 && sysGetresuid == 148 &&
  sysSetresgid == 149 && sysGetresgid == 150 && sysSetfsuid == 151 &&
  sysSetfsgid == 152 && sysGetgroups == 158 && sysSetgroups == 159 &&
  invalidId == 0xFFFFFFFFFFFFFFFF && maxGroups == 65536 &&
  decodeSyscall (credDecodeState 147 1000 1001 0) == .setresuid 1000 1001 0 &&
  decodeSyscall (credDecodeState 148 0x7000 0x7004 0x7008) ==
    .getresuid 0x7000 0x7004 0x7008 &&
  decodeSyscall (credDecodeState 151 1234 0 0) == .setfsuid 1234 &&
  decodeSyscall (credDecodeState 159 3 0x7020 0) == .setgroups 3 0x7020

theorem credential_constants_and_decode : credConstCheck = true := by
  native_decide

def credMem : Memory :=
  let m := Memory.zero
  let m := m.write32 0x7020 10
  let m := m.write32 0x7024 20
  m.write32 0x7028 30

def credSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := credMem } } }
  t1

def credCheck : Bool :=
  let t := credSetup
  let (_, rUid0) := t.applySyscall 1 .getuid
  let (_, rEuid0) := t.applySyscall 1 .geteuid
  let (_, rGid0) := t.applySyscall 1 .getgid
  let (_, rEgid0) := t.applySyscall 1 .getegid
  -- Privileged split real/effective/saved IDs.
  let (tResUid, rSetResUid) := t.applySyscall 1 (.setresuid 1000 1001 0)
  let (_, rGetUid0) := tResUid.applySyscall 1 .getuid
  let (_, rGetEuid0) := tResUid.applySyscall 1 .geteuid
  let (tResUidOut, rGetResUid) :=
    tResUid.applySyscall 1 (.getresuid 0x7000 0x7004 0x7008)
  let (_, rGetResUidNull) :=
    tResUidOut.applySyscall 1 (.getresuid 0x7000 0 0x7008)
  -- Unprivileged changes are restricted to saved/real/effective values.
  let (_, rUnprivSetUid) := tResUidOut.applySyscall 1 (.setuid 2000)
  let (_, rUnprivSetResUid) :=
    tResUidOut.applySyscall 1 (.setresuid 1000 1001 2000)
  let (_, rUnprivGroups) := tResUidOut.applySyscall 1 (.setgroups 0 0)
  let (tReUid, rSetReUid) := tResUidOut.applySyscall 1 (.setreuid 1000 0)
  let (tRootUid, rRestoreUid) := tReUid.applySyscall 1 (.setresuid 0 0 0)
  -- Filesystem uid/gid setters return the previous value.
  let (tFsUid1, rFsUid1) := tRootUid.applySyscall 1 (.setfsuid 1234)
  let (tFsUid2, rFsUid2) := tFsUid1.applySyscall 1 (.setfsuid 0)
  let (tFsGid1, rFsGid1) := tFsUid2.applySyscall 1 (.setfsgid 4321)
  let (tFsGid2, rFsGid2) := tFsGid1.applySyscall 1 (.setfsgid 0)
  -- GID equivalents.
  let (tResGid, rSetResGid) := tFsGid2.applySyscall 1 (.setresgid 2000 2001 0)
  let (tResGidOut, rGetResGid) :=
    tResGid.applySyscall 1 (.getresgid 0x7010 0x7014 0x7018)
  let (tDropForGid, _) := tResGidOut.applySyscall 1 (.setresuid 1000 1001 0)
  let (_, rUnprivSetGid) := tDropForGid.applySyscall 1 (.setgid 3000)
  let (tReGid, rSetReGid) := tResGidOut.applySyscall 1 (.setregid 2000 0)
  let (tRootGid, rRestoreGid) := tReGid.applySyscall 1 (.setresgid 0 0 0)
  -- Supplementary groups while privileged.
  let (tGrpSet, rSetGroups) := tRootGid.applySyscall 1 (.setgroups 3 0x7020)
  let (_, rGetGroupsCount) := tGrpSet.applySyscall 1 (.getgroups 0 0)
  let (_, rGetGroupsSmall) := tGrpSet.applySyscall 1 (.getgroups 2 0x7060)
  let (tGrpOut, rGetGroupsFull) := tGrpSet.applySyscall 1 (.getgroups 3 0x7060)
  let (_, rSetGroupsBig) := tGrpSet.applySyscall 1 (.setgroups 65537 0)
  let (tGrpClear, rSetGroupsClear) := tGrpOut.applySyscall 1 (.setgroups 0 0)
  let (_, rGetGroupsEmpty) := tGrpClear.applySyscall 1 (.getgroups 0 0)
  let (tGrpRestore, rSetGroupsRestore) := tGrpClear.applySyscall 1 (.setgroups 3 0x7020)
  -- Final privileged setuid/setgid collapse real/effective/saved/filesystem IDs.
  let (tFinalGid, rFinalSetGid) := tGrpRestore.applySyscall 1 (.setgid 600)
  let (tFinal, rFinalSetUid) := tFinalGid.applySyscall 1 (.setuid 500)
  let (_, rFinalGetUid) := tFinal.applySyscall 1 .getuid
  let (_, rFinalGetEuid) := tFinal.applySyscall 1 .geteuid
  let (_, rFinalGetGid) := tFinal.applySyscall 1 .getgid
  let (_, rFinalGetEgid) := tFinal.applySyscall 1 .getegid
  match tFinal.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rUid0 == 0 && rEuid0 == 0 && rGid0 == 0 && rEgid0 == 0 &&
      rSetResUid == 0 && rGetUid0 == 1000 && rGetEuid0 == 1001 &&
      ((tResUid.find? 1).map (fun q => (q.uid, q.euid, q.suid, q.fsuid)) ==
        some (1000, 1001, 0, 1001)) &&
      rGetResUid == 0 &&
      m.read32 0x7000 == 1000 && m.read32 0x7004 == 1001 &&
      m.read32 0x7008 == 0 && rGetResUidNull == errnoValue efault &&
      rUnprivSetUid == errnoValue eperm &&
      rUnprivSetResUid == errnoValue eperm &&
      rUnprivGroups == errnoValue eperm &&
      rSetReUid == 0 &&
      ((tReUid.find? 1).map (fun q => (q.uid, q.euid, q.suid, q.fsuid)) ==
        some (1000, 0, 0, 0)) &&
      rRestoreUid == 0 &&
      ((tRootUid.find? 1).map (fun q => (q.uid, q.euid, q.suid, q.fsuid)) ==
        some (0, 0, 0, 0)) &&
      rFsUid1 == 0 && ((tFsUid1.find? 1).map (fun q => q.fsuid) == some 1234) &&
      rFsUid2 == 1234 && ((tFsUid2.find? 1).map (fun q => q.fsuid) == some 0) &&
      rFsGid1 == 0 && ((tFsGid1.find? 1).map (fun q => q.fsgid) == some 4321) &&
      rFsGid2 == 4321 && ((tFsGid2.find? 1).map (fun q => q.fsgid) == some 0) &&
      rSetResGid == 0 &&
      ((tResGid.find? 1).map (fun q => (q.gid, q.egid, q.sgid, q.fsgid)) ==
        some (2000, 2001, 0, 2001)) &&
      rGetResGid == 0 &&
      m.read32 0x7010 == 2000 && m.read32 0x7014 == 2001 &&
      m.read32 0x7018 == 0 &&
      rUnprivSetGid == errnoValue eperm &&
      rSetReGid == 0 &&
      ((tReGid.find? 1).map (fun q => (q.gid, q.egid, q.sgid, q.fsgid)) ==
        some (2000, 0, 0, 0)) &&
      rRestoreGid == 0 &&
      ((tRootGid.find? 1).map (fun q => (q.gid, q.egid, q.sgid, q.fsgid)) ==
        some (0, 0, 0, 0)) &&
      rSetGroups == 0 && rGetGroupsCount == 3 &&
      rGetGroupsSmall == errnoValue einval && rGetGroupsFull == 3 &&
      m.read32 0x7060 == 10 && m.read32 0x7064 == 20 && m.read32 0x7068 == 30 &&
      rSetGroupsBig == errnoValue einval &&
      rSetGroupsClear == 0 && rGetGroupsEmpty == 0 &&
      rSetGroupsRestore == 0 &&
      rFinalSetUid == 0 && rFinalSetGid == 0 &&
      rFinalGetUid == 500 && rFinalGetEuid == 500 &&
      rFinalGetGid == 600 && rFinalGetEgid == 600 &&
      p.uid == 500 && p.euid == 500 && p.suid == 500 && p.fsuid == 500 &&
      p.gid == 600 && p.egid == 600 && p.sgid == 600 && p.fsgid == 600 &&
      p.groups == [10, 20, 30]
  | none => false

theorem credential_syscalls_and_groups : credCheck = true := by
  native_decide
