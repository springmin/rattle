-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! clone3(435) clone_args parsing/validation/thread+process cloning and
    execveat(281) path/dirfd/AT_EMPTY_PATH/AT_SYMLINK_NOFOLLOW execution. -/

def ceDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def ceConstCheck : Bool :=
  sysClone3 == 435 && sysExecveat == 281 &&
  clone3ArgsSizeVer0 == 64 && clone3ArgsSizeVer1 == 80 &&
  clone3ArgsSizeVer2 == 88 && clone3ArgsMaxSize == 4096 &&
  clone3SupportedFlagsMask == 0x1390F00 &&
  execveatSupportedFlagsMask == 0x1100 &&
  decodeSyscall (ceDecodeState 435 0x6800 88 0 0 0) ==
    .clone3 0x6800 88 &&
  decodeSyscall (ceDecodeState 281 3 0x6020 0x6B00 0x6B20 0x1000) ==
    .execveat 3 0x6020 0x6B00 0x6B20 0x1000

theorem clone3_execveat_constants_and_decode : ceConstCheck = true := by
  native_decide

def cePutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def ceBaseMem : Memory :=
  let m := Memory.zero
  let m := cePutCStr m 0x6000 "target"
  let m := cePutCStr m 0x6010 "dir"
  let m := cePutCStr m 0x6020 "missing"
  let m := cePutCStr m 0x6030 "link"
  let m := cePutCStr m 0x6040 ""
  let m := cePutCStr m 0x6050 "arg1"
  let m := cePutCStr m 0x6060 "E=1"
  let m := m.write64 0x6B00 0x6000
  let m := m.write64 0x6B08 0x6050
  let m := m.write64 0x6B10 0
  let m := m.write64 0x6B20 0x6060
  let m := m.write64 0x6B28 0
  m

def ceArgsMem (flags exitSignal stack stackSize tls setTidSize : UInt64) : Memory :=
  let m := ceBaseMem
  let m := m.write64 0x6800 flags
  let m := m.write64 0x6808 0
  let m := m.write64 0x6810 0x6A08
  let m := m.write64 0x6818 0x6A00
  let m := m.write64 0x6820 exitSignal
  let m := m.write64 0x6828 stack
  let m := m.write64 0x6830 stackSize
  let m := m.write64 0x6838 tls
  let m := m.write64 0x6840 0
  let m := m.write64 0x6848 setTidSize
  let m := m.write64 0x6850 0
  m

def lePut (arr : Array UInt8) (off v n : Nat) : Array UInt8 := Id.run do
  let mut a := arr
  for i in [:n] do
    a := a.set! (off + i) (UInt8.ofNat ((v / (2 ^ (8 * i))) % 256))
  return a

def ceTinyElf : ByteArray := Id.run do
  let mut a := (List.replicate 120 (0 : UInt8)).toArray
  a := a.set! 0 0x7f
  a := a.set! 1 0x45
  a := a.set! 2 0x4c
  a := a.set! 3 0x46
  a := a.set! 4 2
  a := a.set! 5 1
  a := a.set! 6 1
  a := lePut a 16 2 2
  a := lePut a 18 183 2
  a := lePut a 20 1 4
  a := lePut a 24 0x400000 8
  a := lePut a 32 64 8
  a := lePut a 52 64 2
  a := lePut a 54 56 2
  a := lePut a 56 1 2
  a := lePut a 64 1 4
  a := lePut a 68 5 4
  a := lePut a 72 0 8
  a := lePut a 80 0x400000 8
  a := lePut a 88 0 8
  a := lePut a 96 0 8
  a := lePut a 104 0x1000 8
  a := lePut a 112 0x1000 8
  return ByteArray.mk a

def ceTable (mem : Memory) : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("target", ceTinyElf.toList), ("dir/target", ceTinyElf.toList)],
      directories := ["dir"], symlinks := [("link", "target")] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := mem } } }
  t

private def ceSpOf (t : ProcessTable) (pid : UInt64) : UInt64 :=
  match t.find? pid with
  | some p => p.machine.cpu.sp
  | none => 0

private def ceMemOf (t : ProcessTable) (pid : UInt64) : Memory :=
  match t.find? pid with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def cePcOf (t : ProcessTable) (pid : UInt64) : UInt64 :=
  match t.find? pid with
  | some p => p.machine.cpu.pc
  | none => 0

def ceExecArgsCheck (t : ProcessTable) (pid : UInt64) : Bool :=
  let mem := ceMemOf t pid
  let sp := ceSpOf t pid
  mem.read64 sp == 2 &&
  mem.read64 (sp + 24) == 0 &&
  mem.read64 (sp + 40) == 0 &&
  addressOfString mem sp "target" == some (mem.read64 (sp + 8)) &&
  addressOfString mem sp "arg1" == some (mem.read64 (sp + 16)) &&
  addressOfString mem sp "E=1" == some (mem.read64 (sp + 32))

def ceClone3Check : Bool :=
  let threadFlags :=
    cloneVm ||| cloneSighand ||| cloneThread ||| cloneSetTls |||
    cloneParentSetTid ||| cloneChildClearTid ||| cloneChildSetTid
  let t := ceTable (ceArgsMem threadFlags 17 0x70000 0x1000 0x9000 0)
  let (t1, rThread) := t.applySyscall 1 (.clone3 0x6800 88)
  let parent := t1.find? 1
  let (_, rBadSizeSmall) := t.applySyscall 1 (.clone3 0x6800 63)
  let (_, rBadSizeBig) := t.applySyscall 1 (.clone3 0x6800 4097)
  let (_, rNull) := t.applySyscall 1 (.clone3 0 64)
  let tCsignal := ceTable (ceArgsMem (cloneVm ||| 17) 0 0 0 0 0)
  let (_, rCsignal2) := tCsignal.applySyscall 1 (.clone3 0x6800 88)
  let tUnknown := ceTable (ceArgsMem 0x200000000 0 0 0 0 0)
  let (_, rUnknown) := tUnknown.applySyscall 1 (.clone3 0x6800 88)
  let tExit := ceTable (ceArgsMem cloneVm 65 0 0 0 0)
  let (_, rExit) := tExit.applySyscall 1 (.clone3 0x6800 88)
  let tStack := ceTable (ceArgsMem cloneVm 17 0 0x1000 0 0)
  let (_, rStack) := tStack.applySyscall 1 (.clone3 0x6800 88)
  let tSetTid := ceTable (ceArgsMem cloneVm 17 0 0 0 1)
  let (_, rSetTid) := tSetTid.applySyscall 1 (.clone3 0x6800 80)
  let procFlags := cloneVm
  let tProc := ceTable (ceArgsMem procFlags 17 0x70000 0x1000 0x9000 0)
  let (t2, rProcess) := tProc.applySyscall 1 (.clone3 0x6800 clone3ArgsSizeVer2)
  let childProc := t2.find? 2
  let mem1 := ceMemOf t1 1
  rThread == 2 &&
  (match parent with
   | some p =>
       p.threads.length == 1 &&
       p.threads.any (fun th => th.tid == 2 && th.sp == 0x71000 && th.tls == 0x9000 &&
         th.clearChildTid == some 0x6A08) &&
       mem1.read32 0x6A00 == 2 && mem1.read32 0x6A08 == 2
   | none => false) &&
  rBadSizeSmall == errnoValue einval && rBadSizeBig == errnoValue e2big &&
  rNull == errnoValue efault && rCsignal2 == errnoValue einval && rUnknown == errnoValue einval &&
  rExit == errnoValue einval && rStack == errnoValue einval &&
  rSetTid == errnoValue einval &&
  rProcess == 2 &&
  (match childProc with
   | some c =>
       c.pid == 2 && c.parentPid == 1 && c.vmId == 1 &&
       c.machine.cpu.sp == 0x71000 && c.threads.isEmpty
   | none => false)

theorem clone3_thread_process_and_validation : ceClone3Check = true := by
  native_decide

def ceExecveatCheck : Bool :=
  let t := ceTable (ceArgsMem 0 0 0 0 0 0)
  let (_, rBadFlags) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6000 0x6B00 0x6B20 0x800)
  let (_, rNullPath) :=
    t.applySyscall 1 (.execveat atFdcwd 0 0x6B00 0x6B20 0)
  let (_, rMissing) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6020 0x6B00 0x6B20 0)
  let (_, rEmptyNoFlag) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6040 0x6B00 0x6B20 0)
  let (_, rEmptyFdcwd) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6040 0x6B00 0x6B20 atEmptyPath)
  let (_, rEmptyBadFd) :=
    t.applySyscall 1 (.execveat 999 0x6040 0x6B00 0x6B20 atEmptyPath)
  let (_, rLinkNofollow) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6030 0x6B00 0x6B20 atSymlinkNofollow)
  let (_, rBadDirfd) :=
    t.applySyscall 1 (.execveat 999 0x6000 0x6B00 0x6B20 0)
  let (tPath, rPath) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6000 0x6B00 0x6B20 0)
  let (tLink, rLink) :=
    t.applySyscall 1 (.execveat atFdcwd 0x6030 0x6B00 0x6B20 0)
  let (tDirOpen, fdDir) :=
    t.applySyscall 1 (.openat atFdcwd 0x6010 oRdonly 0)
  let (tDirRel, rDirRel) :=
    tDirOpen.applySyscall 1 (.execveat fdDir 0x6000 0x6B00 0x6B20 0)
  let (_, rEmptyDir) :=
    tDirOpen.applySyscall 1 (.execveat fdDir 0x6040 0x6B00 0x6B20 atEmptyPath)
  let (tFileOpen, fdFile) :=
    t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tFileEmpty, rFileEmpty) :=
    tFileOpen.applySyscall 1 (.execveat fdFile 0x6040 0x6B00 0x6B20 atEmptyPath)
  let (tExecve, rExecve) :=
    t.applySyscall 1 (.execve 0x6000 0x6B00 0x6B20)
  let (_, rExecveMissing) :=
    t.applySyscall 1 (.execve 0x6020 0x6B00 0x6B20)
  rBadFlags == errnoValue einval && rNullPath == errnoValue efault &&
  rMissing == errnoValue enoent && rEmptyNoFlag == errnoValue enoent &&
  rEmptyFdcwd == errnoValue eacces && rEmptyBadFd == errnoValue ebadf &&
  rLinkNofollow == errnoValue eloop && rBadDirfd == errnoValue ebadf &&
  rPath == 0 && cePcOf tPath 1 == 0x400000 && ceExecArgsCheck tPath 1 &&
  rLink == 0 && cePcOf tLink 1 == 0x400000 &&
  fdDir == 3 && rDirRel == 0 && cePcOf tDirRel 1 == 0x400000 &&
  ceExecArgsCheck tDirRel 1 && rEmptyDir == errnoValue eacces &&
  fdFile == 3 && rFileEmpty == 0 && cePcOf tFileEmpty 1 == 0x400000 &&
  ceExecArgsCheck tFileEmpty 1 &&
  rExecve == 0 && cePcOf tExecve 1 == 0x400000 && ceExecArgsCheck tExecve 1 &&
  rExecveMissing == errnoValue enoent

theorem execveat_and_execve_paths : ceExecveatCheck = true := by
  native_decide
