-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Administrative syscall core: chroot(51), pivot_root(41), setns(268),
    ptrace(117), syslog(116), quotactl(60), kexec_load(104),
    kexec_file_load(294), init_module(105), finit_module(313),
    delete_module(106) and move_pages(239). -/

def adDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def adDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (adDecodeState nr a0 a1 a2 a3 a4 a5)

def adConstCheck : Bool :=
  sysChroot == 51 && sysPivotRoot == 41 && sysSetns == 268 &&
  sysPtrace == 117 && sysSyslog == 116 && sysQuotactl == 60 &&
  sysKexecLoad == 104 && sysKexecFileLoad == 294 &&
  sysInitModule == 105 && sysFinitModule == 313 &&
  sysDeleteModule == 106 && sysMovePages == 239 &&
  adDecode 51 0x3000 0 0 0 0 0 == .unknown 51 0x3000 0 0 0 0 0 &&
  adDecode 41 0x3000 0x3050 0 0 0 0 == .unknown 41 0x3000 0x3050 0 0 0 0 &&
  adDecode 268 3 0x4000000 0 0 0 0 == .unknown 268 3 0x4000000 0 0 0 0 &&
  adDecode 117 16 2 0 0 0 0 == .unknown 117 16 2 0 0 0 0 &&
  adDecode 116 10 0 0 0 0 0 == .unknown 116 10 0 0 0 0 0 &&
  adDecode 60 0x80000100 0x3300 0 0 0 0 ==
    .unknown 60 0x80000100 0x3300 0 0 0 0 &&
  adDecode 104 0x4000 1 0x4400 0x00B70000 0 0 ==
    .unknown 104 0x4000 1 0x4400 0x00B70000 0 0 &&
  adDecode 294 3 0xFFFFFFFFFFFFFFFF 0 0 0 0 ==
    .unknown 294 3 0xFFFFFFFFFFFFFFFF 0 0 0 0 &&
  adDecode 105 0x4000 16 0 0 0 0 == .unknown 105 0x4000 16 0 0 0 0 &&
  adDecode 313 3 0 1 0 0 0 == .unknown 313 3 0 1 0 0 0 &&
  adDecode 106 0x3250 0 0 0 0 0 == .unknown 106 0x3250 0 0 0 0 0 &&
  adDecode 239 0 2 0x4400 0x4410 0x4420 0 ==
    .unknown 239 0 2 0x4400 0x4410 0x4420 0

theorem admin_constants_and_decode : adConstCheck = true := by
  native_decide

def adPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def adMemory : Memory :=
  let m := adPutCStr Memory.zero 0x3000 "dir1"
  let m := adPutCStr m 0x3050 "dir2"
  let m := adPutCStr m 0x3100 "file1"
  let m := adPutCStr m 0x3150 "missing"
  let m := adPutCStr m 0x3200 "modfile"
  let m := adPutCStr m 0x3250 "module1"
  let m := adPutCStr m 0x3300 "quotadev"
  let m := adPutCStr m 0x3400 "cmdline"
  let m := adPutCStr m 0x3500 "params"
  let m := m.write64 0x4300 0
  let m := m.write64 0x4400 0x5000
  let m := m.write64 0x4408 0x6000
  let m := m.write32 0x4410 1
  let m := m.write32 0x4414 2
  let m := m.write64 0x4420 0xAAAAAAAAAAAAAAAA
  let m := m.write64 0x4430 0xBBBBBBBBBBBBBBBB
  let m := m.write32 0x4450 64
  let m := m.write64 0x4500 777
  m

def adMem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def adProcFds : FdTable :=
  defaultFdTable ++ [(3, { kind := .file 1, cloexec := false })]

def adBaseTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := adMemory } }, fds := adProcFds }
  { t with
    filesystem := [("file1", []), ("modfile", [])],
    directories := ["dir1", "dir2"],
    modes := [],
    openFiles := [(1, {
      path := "modfile"
      offset := 0
      readable := true
      writable := true
      isDir := false })],
    nextFileId := 2 }

def adNonRootTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000, machine := { cpu := { mem := adMemory } },
      fds := adProcFds }
  { t with
    filesystem := [("file1", []), ("modfile", [])],
    directories := ["dir1", "dir2"],
    openFiles := [(1, {
      path := "modfile"
      offset := 0
      readable := true
      writable := true
      isDir := false })],
    nextFileId := 2 }

def adPtraceTable : ProcessTable :=
  let (t, _) := adBaseTable.spawn
    { parentPid := 1, uid := 0, euid := 0,
      machine := { cpu := { mem := (Memory.zero).write64 0x5000 0x1234 } } }
  t

def adPtracePermTable : ProcessTable :=
  let (t, _) := adNonRootTable.spawn
    { parentPid := 1, uid := 0, euid := 0,
      machine := { cpu := { mem := Memory.zero } } }
  t

def adCheck : Bool :=
  -- chroot.
  let (tC, rC) := adBaseTable.applySyscall 1 (.unknown sysChroot 0x3000 0 0 0 0 0)
  let chrootOk := rC == 0 &&
    (match tC.find? 1 with
     | some p => p.chrootPath == "dir1"
     | none => false)
  let (_, rCMiss) := adBaseTable.applySyscall 1 (.unknown sysChroot 0x3150 0 0 0 0 0)
  let (_, rCFile) := adBaseTable.applySyscall 1 (.unknown sysChroot 0x3100 0 0 0 0 0)
  let (_, rCNull) := adBaseTable.applySyscall 1 (.unknown sysChroot 0 0 0 0 0 0)
  let (_, rCPerm) := adNonRootTable.applySyscall 1 (.unknown sysChroot 0x3000 0 0 0 0 0)
  let chrootErrors := rCMiss == errnoValue enoent && rCFile == errnoValue enotdir &&
    rCNull == errnoValue efault && rCPerm == errnoValue eperm
  -- pivot_root.
  let (tP, rP) := adBaseTable.applySyscall 1
    (.unknown sysPivotRoot 0x3000 0x3050 0 0 0 0)
  let pivotOk := rP == 0 &&
    (match tP.find? 1 with
     | some p => p.chrootPath == "dir1"
     | none => false)
  let (_, rPSame) := adBaseTable.applySyscall 1
    (.unknown sysPivotRoot 0x3000 0x3000 0 0 0 0)
  let (_, rPMiss) := adBaseTable.applySyscall 1
    (.unknown sysPivotRoot 0x3150 0x3050 0 0 0 0)
  let (_, rPFile) := adBaseTable.applySyscall 1
    (.unknown sysPivotRoot 0x3000 0x3100 0 0 0 0)
  let (_, rPNull) := adBaseTable.applySyscall 1
    (.unknown sysPivotRoot 0 0x3050 0 0 0 0)
  let (_, rPPerm) := adNonRootTable.applySyscall 1
    (.unknown sysPivotRoot 0x3000 0x3050 0 0 0 0)
  let pivotErrors := rPSame == errnoValue einval && rPMiss == errnoValue enoent &&
    rPFile == errnoValue enotdir && rPNull == errnoValue efault &&
    rPPerm == errnoValue eperm
  -- setns.
  let (tS, rS) := adBaseTable.applySyscall 1
    (.unknown sysSetns 3 cloneNewUts 0 0 0 0)
  let setnsOk := rS == 0 &&
    (match tS.find? 1 with
     | some p => p.nsMask == cloneNewUts
     | none => false)
  let (_, rSZero) := adBaseTable.applySyscall 1 (.unknown sysSetns 3 0 0 0 0 0)
  let (_, rSBad) := adBaseTable.applySyscall 1 (.unknown sysSetns 3 1 0 0 0 0)
  let (_, rSMulti) := adBaseTable.applySyscall 1
    (.unknown sysSetns 3 (cloneNewUts ||| cloneNewNet) 0 0 0 0)
  let (_, rSFd) := adBaseTable.applySyscall 1 (.unknown sysSetns 99 0 0 0 0 0)
  let (_, rSPerm) := adNonRootTable.applySyscall 1
    (.unknown sysSetns 3 cloneNewUts 0 0 0 0)
  let setnsErrors := rSZero == 0 && rSBad == errnoValue einval &&
    rSMulti == errnoValue einval && rSFd == errnoValue ebadf &&
    rSPerm == errnoValue eperm
  -- ptrace.
  let (tT, rTraceme) := adPtraceTable.applySyscall 1
    (.unknown sysPtrace ptraceTraceme 0 0 0 0 0)
  let tracemeOk := rTraceme == 0 &&
    (match tT.find? 1 with
     | some p => p.ptraceTracer == 1
     | none => false)
  let (tA, rAttach) := adPtraceTable.applySyscall 1
    (.unknown sysPtrace ptraceAttach 2 0 0 0 0)
  let attachOk := rAttach == 0 &&
    (match tA.find? 2 with
     | some p => p.ptraceTracer == 1
     | none => false)
  let (_, rPeek) := tA.applySyscall 1
    (.unknown sysPtrace ptracePeekData 2 0x5000 0 0 0)
  let (tPoke, rPoke) := tA.applySyscall 1
    (.unknown sysPtrace ptracePokeData 2 0x5000 0x5678 0 0)
  let pokeOk := rPoke == 0 &&
    (match tPoke.find? 2 with
     | some p => p.machine.cpu.mem.read64 0x5000 == 0x5678
     | none => false)
  let (_, rPeekUnaligned) := tA.applySyscall 1
    (.unknown sysPtrace ptracePeekData 2 0x5004 0 0 0)
  let (_, rBadReq) := adPtraceTable.applySyscall 1
    (.unknown sysPtrace 99 2 0 0 0 0)
  let (ing, rAttachSelf) := adPtraceTable.applySyscall 1
    (.unknown sysPtrace ptraceAttach 1 0 0 0 0)
  let (tDetach, rDetach) := tA.applySyscall 1
    (.unknown sysPtrace ptraceDetach 2 0 0 0 0)
  let detachOk := rDetach == 0 &&
    (match tDetach.find? 2 with
     | some p => p.ptraceTracer == 0
     | none => false)
  let (_, rAfterDetach) := tDetach.applySyscall 1
    (.unknown sysPtrace ptracePeekData 2 0x5000 0 0 0)
  let (_, rContUntraced) := adPtraceTable.applySyscall 1
    (.unknown sysPtrace ptraceCont 2 0 0 0 0)
  let (_, rPermAttach) := adPtracePermTable.applySyscall 1
    (.unknown sysPtrace ptraceAttach 2 0 0 0 0)
  let ptraceErrors := rPeek == 0x1234 && rPeekUnaligned == errnoValue eio &&
    rBadReq == errnoValue eio && rAttachSelf == errnoValue eperm &&
    rAfterDetach == errnoValue esrch && rContUntraced == errnoValue esrch &&
    rPermAttach == errnoValue eperm
  -- syslog.
  let (_, rBufSize) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionSizeBuffer 0 0 0 0 0)
  let (_, rUnread0) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let (tReadAll, rReadAll) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionReadAll 0x4600 64 0 0 0)
  let mReadAll := adMem tReadAll
  let (_, rUnreadAfterAll) := tReadAll.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let readAllOk := rBufSize == 4096 && rUnread0 == 23 && rReadAll == 23 &&
    mReadAll.read8 0x4600 == 97 && mReadAll.read8 0x4616 == 10 &&
    rUnreadAfterAll == 23
  let (tRead, rRead) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionRead 0x4700 5 0 0 0)
  let mRead := adMem tRead
  let (_, rUnreadAfterRead) := tRead.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let (tReadClear, rReadClear) := tRead.applySyscall 1
    (.unknown sysSyslog syslogActionReadClear 0x4800 64 0 0 0)
  let (_, rUnreadClear) := tReadClear.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let mReadClear := adMem tReadClear
  let readOk := rRead == 5 && rUnreadAfterRead == 18 &&
    mRead.read8 0x4700 == 97 && rReadClear == 18 && rUnreadClear == 0 &&
    mReadClear.read8 0x4800 == 45
  let (tClear, rClear) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionClear 0 0 0 0 0)
  let (_, rUnreadCleared) := tClear.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let (tLevel, rLevel) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionConsoleLevel 0 3 0 0 0)
  let levelOk := rClear == 0 && rUnreadCleared == 0 && rLevel == 0 &&
    tLevel.consoleLevel == 3
  let (_, rLevelBad) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionConsoleLevel 0 9 0 0 0)
  let (tOff, rOff) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionConsoleOff 0 0 0 0 0)
  let (tOn, rOn) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionConsoleOn 0 0 0 0 0)
  let (_, rLogNull) := adBaseTable.applySyscall 1
    (.unknown sysSyslog syslogActionRead 0 5 0 0 0)
  let (_, rLogBad) := adBaseTable.applySyscall 1
    (.unknown sysSyslog 99 0 0 0 0 0)
  let (_, rLogPerm) := adNonRootTable.applySyscall 1
    (.unknown sysSyslog syslogActionSizeUnread 0 0 0 0 0)
  let syslogErrors := rLevelBad == errnoValue einval && rOff == 0 &&
    tOff.consoleLevel == 0 && rOn == 0 && tOn.consoleLevel == 7 &&
    rLogNull == errnoValue efault && rLogBad == errnoValue einval &&
    rLogPerm == errnoValue eperm
  -- quotactl.
  let qSync := (quotaSync <<< quotaCmdShift) ||| 0
  let qOn := (quotaOn <<< quotaCmdShift) ||| 0
  let qOff := (quotaOff <<< quotaCmdShift) ||| 1
  let qGet := (quotaGetQuota <<< quotaCmdShift) ||| 0
  let qSet := (quotaSetQuota <<< quotaCmdShift) ||| 0
  let (_, rQSync) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl qSync 0x3300 0 0 0 0)
  let (tQOn, rQOn) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl qOn 0x3300 1000 0 0 0)
  let (tQOff, rQOff) := tQOn.applySyscall 1
    (.unknown sysQuotactl qOff 0x3300 0 0 0 0)
  let (tQSet, rQSet) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl qSet 0x3300 0 0x4500 0 0)
  let (tQGet, rQGet) := tQSet.applySyscall 1
    (.unknown sysQuotactl qGet 0x3300 0 0x4300 0 0)
  let mQ := adMem tQGet
  let quotaOk := rQSync == 0 && rQOn == 0 && tQOn.quotaEnabled && tQOn.quotaId == 1000 &&
    rQOff == 0 && !tQOff.quotaEnabled && rQSet == 0 && tQSet.quotaId == 777 &&
    rQGet == 0 && mQ.read64 0x4300 == 777 && mQ.read64 0x4308 == 0
  let (_, rQBadType) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl ((quotaSync <<< quotaCmdShift) ||| 3) 0x3300 0 0 0 0)
  let (_, rQBadBase) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl ((0x800099 <<< quotaCmdShift) ||| 0) 0x3300 0 0 0 0)
  let (_, rQNull) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl qSync 0 0 0 0 0)
  let (_, rQAddr) := adBaseTable.applySyscall 1
    (.unknown sysQuotactl qSet 0x3300 0 0 0 0)
  let (_, rQPerm) := adNonRootTable.applySyscall 1
    (.unknown sysQuotactl qSync 0x3300 0 0 0 0)
  let quotaErrors := rQBadType == errnoValue einval &&
    rQBadBase == errnoValue einval && rQNull == errnoValue efault &&
    rQAddr == errnoValue efault && rQPerm == errnoValue eperm
  -- kexec_load.
  let (tK, rK) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 1 0x4400 kexecArchAarch64 0 0)
  let kexecOk := rK == 0 && tK.kexecLoaded
  let (_, rKArch) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 1 0x4400 0x00390000 0 0)
  let (_, rKFlags) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 1 0x4400 (kexecArchAarch64 ||| 8) 0 0)
  let (_, rKNr) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 0 0x4400 0 0 0)
  let (_, rKSeg) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 1 0 0 0 0)
  let (_, rKEntry) := adBaseTable.applySyscall 1
    (.unknown sysKexecLoad 0 1 0x4400 0 0 0)
  let (_, rKPerm) := adNonRootTable.applySyscall 1
    (.unknown sysKexecLoad 0x4000 1 0x4400 0 0 0)
  let kexecErrors := rKArch == errnoValue einval && rKFlags == errnoValue einval &&
    rKNr == errnoValue einval && rKSeg == errnoValue efault &&
    rKEntry == errnoValue einval && rKPerm == errnoValue eperm
  -- kexec_file_load.
  let (tKF, rKF) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 0xFFFFFFFFFFFFFFFF 0 0 0 0)
  let kfileOk := rKF == 0 && tKF.kexecFileLoaded
  let (_, rKFRd) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 3 0 0 0 0)
  let (_, rKFBadFd) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 99 0xFFFFFFFFFFFFFFFF 0 0 0 0)
  let (_, rKFInitrd) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 99 0 0 0 0)
  let (_, rKFCmd) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 0xFFFFFFFFFFFFFFFF 5 0 0 0)
  let (_, rKFFlags) := adBaseTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 0xFFFFFFFFFFFFFFFF 0 0 8 0)
  let (_, rKFPerm) := adNonRootTable.applySyscall 1
    (.unknown sysKexecFileLoad 3 0xFFFFFFFFFFFFFFFF 0 0 0 0)
  let kfileErrors := rKFRd == 0 && rKFBadFd == errnoValue ebadf &&
    rKFInitrd == errnoValue ebadf && rKFCmd == errnoValue efault &&
    rKFFlags == errnoValue einval && rKFPerm == errnoValue eperm
  -- init_module / finit_module / delete_module.
  let (tIM, rIM) := adBaseTable.applySyscall 1
    (.unknown sysInitModule 0x4000 16 0 0 0 0)
  let initModOk := rIM == 0 && tIM.modules.length == 1 &&
    tIM.modules.any (fun e => e.1 == "module1") && tIM.nextModuleId == 2
  let (_, rIMNull) := adBaseTable.applySyscall 1
    (.unknown sysInitModule 0 16 0 0 0 0)
  let (_, rIMLen) := adBaseTable.applySyscall 1
    (.unknown sysInitModule 0x4000 0 0 0 0 0)
  let (_, rIMPerm) := adNonRootTable.applySyscall 1
    (.unknown sysInitModule 0x4000 16 0 0 0 0)
  let initModErrors := rIMNull == errnoValue efault && rIMLen == errnoValue einval &&
    rIMPerm == errnoValue eperm
  let (tFM, rFM) := adBaseTable.applySyscall 1
    (.unknown sysFinitModule 3 0 moduleInitIgnoreModversions 0 0 0)
  let finitOk := rFM == 0 &&
    tFM.modules.any (fun e => e.1 == "modfile" && e.2 == moduleInitIgnoreModversions)
  let (_, rFMDup) := tFM.applySyscall 1
    (.unknown sysFinitModule 3 0 0 0 0 0)
  let (_, rFMBadFd) := adBaseTable.applySyscall 1
    (.unknown sysFinitModule 99 0 0 0 0 0)
  let (_, rFMBadKind) := adBaseTable.applySyscall 1
    (.unknown sysFinitModule 0 0 0 0 0 0)
  let (_, rFMFlags) := adBaseTable.applySyscall 1
    (.unknown sysFinitModule 3 0 8 0 0 0)
  let (_, rFMPerm) := adNonRootTable.applySyscall 1
    (.unknown sysFinitModule 3 0 0 0 0 0)
  let finitErrors := rFMDup == errnoValue eexist && rFMBadFd == errnoValue ebadf &&
    rFMBadKind == errnoValue ebadf && rFMFlags == errnoValue einval &&
    rFMPerm == errnoValue eperm
  let (tDM, rDM) := tIM.applySyscall 1
    (.unknown sysDeleteModule 0x3250 0 0 0 0 0)
  let delModOk := rDM == 0 && tDM.modules.isEmpty
  let (_, rDMMiss) := adBaseTable.applySyscall 1
    (.unknown sysDeleteModule 0x3150 0 0 0 0 0)
  let (_, rDMNull) := adBaseTable.applySyscall 1
    (.unknown sysDeleteModule 0 0 0 0 0 0)
  let (_, rDMFlags) := adBaseTable.applySyscall 1
    (.unknown sysDeleteModule 0x3250 1 0 0 0 0)
  let (_, rDMPerm) := adNonRootTable.applySyscall 1
    (.unknown sysDeleteModule 0x3250 0 0 0 0 0)
  let delModErrors := rDMMiss == errnoValue enoent && rDMNull == errnoValue efault &&
    rDMFlags == errnoValue einval && rDMPerm == errnoValue eperm
  -- move_pages.
  let (tMP, rMP) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 2 0x4400 0x4410 0x4420 0)
  let mMP := adMem tMP
  let moveOk := rMP == 0 && mMP.read32 0x4420 == 0 && mMP.read32 0x4424 == 0
  let (_, rMPQuery) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 2 0x4400 0 0x4430 0)
  let (_, rMPBadFlags) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 2 0x4400 0x4410 0x4420 1)
  let (_, rMPBadPid) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 99 2 0x4400 0x4410 0x4420 0)
  let (_, rMPBadNode) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 1 0x4400 0x4450 0x4420 0)
  let (_, rMPCount0) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 0 0 0 0 0)
  let (_, rMPCountBig) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 1025 0x4400 0x4410 0x4420 0)
  let (_, rMPPages) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 2 0 0x4410 0x4420 0)
  let (_, rMPStatus) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 0 2 0x4400 0x4410 0 0)
  let (tMPPerm, rMPPerm) := adPtracePermTable.applySyscall 1
    (.unknown sysMovePages 2 1 0x4400 0x4410 0x4420 0)
  let (_, rMPPerm2) := adBaseTable.applySyscall 1
    (.unknown sysMovePages 99 1 0x4400 0x4410 0x4420 0)
  let moveErrors := rMPQuery == 0 && rMPBadFlags == errnoValue einval &&
    rMPBadPid == errnoValue esrch && rMPBadNode == errnoValue einval &&
    rMPCount0 == 0 && rMPCountBig == errnoValue einval &&
    rMPPages == errnoValue efault && rMPStatus == errnoValue efault &&
    rMPPerm == errnoValue eperm && rMPPerm2 == errnoValue esrch
  chrootOk && chrootErrors && pivotOk && pivotErrors && setnsOk && setnsErrors &&
  tracemeOk && attachOk && pokeOk && detachOk && ptraceErrors &&
  readAllOk && readOk && levelOk && syslogErrors &&
  quotaOk && quotaErrors && kexecOk && kexecErrors && kfileOk && kfileErrors &&
  initModOk && initModErrors && finitOk && finitErrors && delModOk && delModErrors &&
  moveOk && moveErrors

theorem admin_core_semantics : adCheck = true := by
  native_decide
