-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Filesystem/process miscellaneous core: mknodat(33), linkat(37),
    utimensat(88)/utimensat_time64(412), acct(89), remap_file_pages(234),
    migrate_pages(238), and the ENOSYS placeholders nfsservctl(42) /
    arch_specific_syscall(244). -/

def fmDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def fmDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (fmDecodeState nr a0 a1 a2 a3 a4 a5)

def fmConstCheck : Bool :=
  sysMknodat == 33 && sysLinkat == 37 && sysNfsservctl == 42 &&
  sysUtimensat == 88 && sysAcct == 89 && sysRemapFilePages == 234 &&
  sysMigratePages == 238 && sysArchSpecificSyscall == 244 &&
  sysUtimensatTime64 == 412 && linkatSupportedFlagsMask == 0x1400 &&
  utimensatSupportedFlagsMask == 0x1100 && utimeNow == 0x3FFFFFFF &&
  utimeOmit == 0x3FFFFFFE && statSIFMT == 0xF000 &&
  statSIFIfo == 0x1000 && statSIFChr == 0x2000 && statSIFBlk == 0x6000 &&
  statSIFSock == 0xC000 &&
  mknodTypeValid 0 && mknodTypeValid statSIFReg && mknodTypeValid statSIFChr &&
  !mknodTypeValid statSIFDir &&
  fmDecode 33 atFdcwd 0x3000 33188 0 0 0 ==
    .unknown 33 atFdcwd 0x3000 33188 0 0 0 &&
  fmDecode 37 atFdcwd 0x3000 atFdcwd 0x3100 0 0 ==
    .unknown 37 atFdcwd 0x3000 atFdcwd 0x3100 0 0 &&
  fmDecode 42 0 0 0 0 0 0 == .unknown 42 0 0 0 0 0 0 &&
  fmDecode 88 atFdcwd 0x3000 0x3400 0 0 0 ==
    .unknown 88 atFdcwd 0x3000 0x3400 0 0 0 &&
  fmDecode 89 0x3000 0 0 0 0 0 == .unknown 89 0x3000 0 0 0 0 0 &&
  fmDecode 234 0x2000 0x1000 3 0 0 0 ==
    .unknown 234 0x2000 0x1000 3 0 0 0 &&
  fmDecode 238 1 64 0x3800 0x3808 0 0 ==
    .unknown 238 1 64 0x3800 0x3808 0 0 &&
  fmDecode 244 0 0 0 0 0 0 == .unknown 244 0 0 0 0 0 0 &&
  fmDecode 412 atFdcwd 0x3000 0x3400 0 0 0 ==
    .unknown 412 atFdcwd 0x3000 0x3400 0 0 0

theorem fs_misc_constants_and_decode : fmConstCheck = true := by
  native_decide

def fmPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def fmMemory : Memory :=
  let m := fmPutCStr Memory.zero 0x3000 "newfile"
  let m := fmPutCStr m 0x3100 "hardlink"
  let m := fmPutCStr m 0x3200 "absent"
  let m := fmPutCStr m 0x3300 "dir"
  let m := (m.write64 0x3400 5).write64 0x3408 6
  let m := (m.write64 0x3410 7).write64 0x3418 8
  let m := (m.write64 0x3500 99).write64 0x3508 utimeOmit
  let m := (m.write64 0x3510 99).write64 0x3518 utimeNow
  let m := (m.write64 0x3600 1).write64 0x3608 1000000000
  let m := (m.write64 0x3800 1).write64 0x3808 2
  let m := (m.write64 0x3810 3).write64 0x3818 2
  let m := (m.write64 0x3820 0).write64 0x3828 2
  m

def fmTimes (t : ProcessTable) (path : String) : UInt64 × UInt64 :=
  let atVal := match t.atimes.find? (fun e => e.1 == path) with
    | some e => e.2
    | none => 0
  let mtVal := match t.mtimes.find? (fun e => e.1 == path) with
    | some e => e.2
    | none => 0
  (atVal, mtVal)

def fmCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := fmMemory } } }
  let tFs := { t0 with directories := ["dir"] }
  let (tRoot, _) := ({} : ProcessTable).spawn
    { euid := 1000, machine := { cpu := { mem := fmMemory } } }
  -- mknodat creation, mode/type validation and errors.
  let regMode := (statSIFReg.toUInt64 ||| 420)
  let (tNode, rNode) := tFs.applySyscall 1
    (.unknown sysMknodat atFdcwd 0x3000 regMode 0 0 0)
  let nodeOk := rNode == 0 && (tNode.fsFind? "newfile").isSome &&
    tNode.modeOf "newfile" false == 420 &&
    (tNode.inotifies.isEmpty) -- no watcher registered, entry still created
  let (_, rNodeDup) := tNode.applySyscall 1
    (.unknown sysMknodat atFdcwd 0x3000 regMode 0 0 0)
  let (_, rNodeBadType) := tFs.applySyscall 1
    (.unknown sysMknodat atFdcwd 0x3300
      (statSIFDir.toUInt64 ||| 420) 0 0 0)
  let (_, rNodeBadType2) := tFs.applySyscall 1
    (.unknown sysMknodat atFdcwd 0x3100
      (statSIFLnk.toUInt64 ||| 420) 0 0 0)
  let (tDir, rNodeFifo) := tFs.applySyscall 1
    (.unknown sysMknodat atFdcwd 0x3100
      (statSIFIfo.toUInt64 ||| 420) 0 0 0)
  let (_, rNodeNull) := tFs.applySyscall 1
    (.unknown sysMknodat atFdcwd 0 420 0 0 0)
  let nodeErrors := rNodeDup == errnoValue eexist &&
    rNodeBadType == errnoValue eexist && rNodeBadType2 == errnoValue einval &&
    rNodeNull == errnoValue efault && rNodeFifo == 0 &&
    (tDir.fsFind? "hardlink").isSome
  -- linkat hard-link creation, metadata copy and errors.
  let (tl, rLink) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3000 atFdcwd 0x3100 0 0)
  let linkOk := rLink == 0 && (tl.fsFind? "hardlink").isSome &&
    tl.modeOf "hardlink" false == 420 && fmTimes tl "hardlink" == (0, 0)
  let (_, rLinkAgain) := tl.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3000 atFdcwd 0x3100 0 0)
  let (_, rLinkMissing) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3200 atFdcwd 0x3100 0 0)
  let (_, rLinkDir) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3300 atFdcwd 0x3100 0 0)
  let (_, rLinkBadFlags) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3000 atFdcwd 0x3100 1 0)
  let (_, rLinkNull) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0 atFdcwd 0x3100 0 0)
  let (_, rLinkSelf) := tNode.applySyscall 1
    (.unknown sysLinkat atFdcwd 0x3000 atFdcwd 0x3000 0 0)
  let linkErrors := rLinkAgain == errnoValue eexist &&
    rLinkMissing == errnoValue enoent && rLinkDir == errnoValue eperm &&
    rLinkBadFlags == errnoValue einval && rLinkNull == errnoValue efault &&
    rLinkSelf == errnoValue eexist
  -- utimensat normal, UTIME_OMIT/NOW and utimensat_time64 alias.
  let (tU1, rU1) := tl.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3000 0x3400 0 0 0)
  let u1Ok := rU1 == 0 && fmTimes tU1 "newfile" == (5000000006, 7000000008) &&
    fmTimes tU1 "hardlink" == (0, 0)
  let tU1V := { tU1 with virtualNs := 123456 }
  let (tU2, rU2) := tU1V.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3000 0x3500 0 0 0)
  let u2Ok := rU2 == 0 &&
    fmTimes tU2 "newfile" == (5000000006, 123456)
  let (tU3, rU3) := tNode.applySyscall 1
    (.unknown sysUtimensatTime64 atFdcwd 0x3000 0x3400 0 0 0)
  let u3Ok := rU3 == 0 && fmTimes tU3 "newfile" == (5000000006, 7000000008)
  let (tUNull, rUNull) := tU1.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3100 0 0 0 0)
  let uNullOk := rUNull == 0 && fmTimes tUNull "hardlink" == (0, 0)
  let (_, rUBadFlags) := tU1.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3000 0x3400 1 0 0)
  let (_, rUNullPath) := tU1.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0 0x3400 0 0 0)
  let (_, rUMissing) := tU1.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3200 0x3400 0 0 0)
  let (_, rUBadTime) := tU1.applySyscall 1
    (.unknown sysUtimensat atFdcwd 0x3000 0x3600 0 0 0)
  let uErrors := rUBadFlags == errnoValue einval &&
    rUNullPath == errnoValue efault && rUMissing == errnoValue enoent &&
    rUBadTime == errnoValue einval
  -- acct path state, clearing, validation and privilege.
  let (tAcct, rAcct) := tl.applySyscall 1
    (.unknown sysAcct 0x3000 0 0 0 0 0)
  let acctOk := rAcct == 0 && tAcct.acctPath == "newfile"
  let (tAcctClear, rAcctClear) := tAcct.applySyscall 1
    (.unknown sysAcct 0 0 0 0 0 0)
  let acctClearOk := rAcctClear == 0 && tAcctClear.acctPath == ""
  let (_, rAcctMissing) := tl.applySyscall 1
    (.unknown sysAcct 0x3200 0 0 0 0 0)
  let (_, rAcctDir) := tl.applySyscall 1
    (.unknown sysAcct 0x3300 0 0 0 0 0)
  let (_, rAcctPerm) := tRoot.applySyscall 1
    (.unknown sysAcct 0x3000 0 0 0 0 0)
  let acctErrors := rAcctMissing == errnoValue enoent &&
    rAcctDir == errnoValue eacces && rAcctPerm == errnoValue eperm
  -- remap_file_pages validation.
  let (_, rRemap) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0x2000 0x1000 3 0 0 0)
  let (_, rRemapFlags) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0x2000 0x1000 3 0 1 0)
  let (_, rRemapAddr) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0x2001 0x1000 3 0 0 0)
  let (_, rRemapSize) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0x2000 0 3 0 0 0)
  let (_, rRemapProt) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0x2000 0x1000 8 0 0 0)
  let (_, rRemapOverflow) := t0.applySyscall 1
    (.unknown sysRemapFilePages 0xFFFFFFFFFFFFF000 0x2000 3 0 0 0)
  let remapOk := rRemap == 0 && rRemapFlags == errnoValue einval &&
    rRemapAddr == errnoValue einval && rRemapSize == errnoValue einval &&
    rRemapProt == errnoValue einval && rRemapOverflow == errnoValue enomem
  -- migrate_pages validation and per-process migration mask state.
  let (tMig, rMig) := t0.applySyscall 1
    (.unknown sysMigratePages 1 64 0x3800 0x3808 0 0)
  let migOk := rMig == 0 &&
    (match tMig.find? 1 with
     | some p => p.migrateOldMask == 1 && p.migrateNewMask == 2 &&
         p.migrateMaxNode == 64
     | none => false)
  let (_, rMigMissing) := t0.applySyscall 1
    (.unknown sysMigratePages 99 64 0x3800 0x3808 0 0)
  let (_, rMigZeroMax) := t0.applySyscall 1
    (.unknown sysMigratePages 1 0 0x3800 0x3808 0 0)
  let (_, rMigBigMax) := t0.applySyscall 1
    (.unknown sysMigratePages 1 65 0x3800 0x3808 0 0)
  let (_, rMigNull) := t0.applySyscall 1
    (.unknown sysMigratePages 1 64 0 0x3808 0 0)
  let (_, rMigBadMask) := t0.applySyscall 1
    (.unknown sysMigratePages 1 1 0x3810 0x3818 0 0)
  let (_, rMigZeroMask) := t0.applySyscall 1
    (.unknown sysMigratePages 1 64 0x3820 0x3828 0 0)
  let (_, rMigPerm) := tRoot.applySyscall 1
    (.unknown sysMigratePages 1 64 0x3800 0x3808 0 0)
  let migErrors := rMigMissing == errnoValue esrch &&
    rMigZeroMax == errnoValue einval && rMigBigMax == errnoValue einval &&
    rMigNull == errnoValue efault && rMigBadMask == errnoValue einval &&
    rMigZeroMask == errnoValue einval && rMigPerm == errnoValue eperm
  -- Unimplemented placeholder syscalls report ENOSYS.
  let (_, rNfs) := t0.applySyscall 1
    (.unknown sysNfsservctl 0 0 0 0 0 0)
  let (_, rArch) := t0.applySyscall 1
    (.unknown sysArchSpecificSyscall 0 0 0 0 0 0)
  let enosysOk := rNfs == errnoValue enosys && rArch == errnoValue enosys
  nodeOk && nodeErrors && linkOk && linkErrors && u1Ok && u2Ok && u3Ok &&
  uNullOk && uErrors && acctOk && acctClearOk && acctErrors && remapOk &&
  migOk && migErrors && enosysOk

theorem fs_misc_core_semantics : fmCheck = true := by
  native_decide
