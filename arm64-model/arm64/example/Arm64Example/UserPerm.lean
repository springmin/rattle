-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux file permission semantics: creation mode/umask, chmod/fchmod/
    fchmodat mode updates, DAC checks in faccessat/openat/chdir, and
    permission bits reported by fstat/fstatat/statx. -/

def permDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def permConstCheck : Bool :=
  sysFchmod == 52 && sysFchmodat == 53 && statPermMask == 0xFFF &&
  statSIFReg == 0x8000 && statSIFDir == 0x4000 && statSIFLnk == 0xA000 &&
  defaultFilePerm == 0x1A4 && defaultDirPerm == 0x1ED &&
  permRead == 4 && permWrite == 2 && permExec == 1 &&
  dacPermAllows 0 0 0x1A4 1000 1000 [] permRead &&
  !dacPermAllows 0 0 0x1A4 1000 1000 [] permWrite &&
  dacPermAllows 0 0 0x1A4 0 0 [] (permRead ||| permWrite ||| permExec) &&
  decodeSyscall (permDecodeState 52 3 0x1A4 0) == .fchmod 3 0x1A4 &&
  decodeSyscall (permDecodeState 53 atFdcwd 0x6000 0x1A4) ==
    .fchmodat atFdcwd 0x6000 0x1A4

theorem perm_constants_decode_dac : permConstCheck = true := by
  native_decide

def permPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def permMem : Memory :=
  let m := Memory.zero
  let m := permPutCStr m 0x6000 "file.txt"
  let m := permPutCStr m 0x6010 "dir"
  let m := permPutCStr m 0x6020 "ro.txt"
  let m := permPutCStr m 0x6030 "new.txt"
  let m := permPutCStr m 0x6040 "missing"
  let m := permPutCStr m 0x6050 "dir/new.txt"
  let m := permPutCStr m 0x6060 "new2.txt"
  m

def permTable : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := permMem } } }
  { t1 with
      directories := ["dir"]
      filesystem := [("file.txt", [1, 2, 3]), ("ro.txt", [9])],
      modes := [("file.txt", 0x1A4), ("ro.txt", 0x180), ("dir", 0x1ED)] }

def permNonRootTable : ProcessTable :=
  let (t1, _) := permTable.applySyscall 1 (.setuid 1000)
  t1

def permRootChmodCheck : Bool :=
  let t := permTable
  let (_, rBadMode) := t.applySyscall 1 (.fchmod 99 0x1A4)
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t2, rChmod) := t1.applySyscall 1 (.fchmod fd 0x180)
  let (t3, rInvalid) := t2.applySyscall 1 (.fchmod fd 0x1000)
  let (t4, rStat) := t3.applySyscall 1 (.fstat fd 0x7000)
  let (t5, rAt) := t3.applySyscall 1 (.fchmodat atFdcwd 0x6000 0x1A4)
  let (t6, rAtStat) := t5.applySyscall 1 (.fstatat atFdcwd 0x6000 0x7100 0)
  let (_, rMissing) := t3.applySyscall 1 (.fchmodat atFdcwd 0x6040 0x1A4)
  let (t7, rDir) := t3.applySyscall 1 (.fchmodat atFdcwd 0x6010 0x1C0)
  let (t7a, rDirStat) := t7.applySyscall 1 (.fstatat atFdcwd 0x6010 0x7200 0)
  match t4.find? 1, t6.find? 1, t7a.find? 1 with
  | some p4, some p6, some p7 =>
      let m4 := p4.machine.cpu.mem
      let m6 := p6.machine.cpu.mem
      let m7 := p7.machine.cpu.mem
      rBadMode == errnoValue ebadf && fd == 3 && rChmod == 0 &&
      rInvalid == errnoValue einval && rStat == 0 &&
      m4.read32 (0x7000 + UInt64.ofNat statModeOffset) == 0x8180 &&
      rAt == 0 && rAtStat == 0 &&
      m6.read32 (0x7100 + UInt64.ofNat statModeOffset) == 0x81A4 &&
      rMissing == errnoValue enoent && rDir == 0 && rDirStat == 0 &&
      m7.read32 (0x7200 + UInt64.ofNat statModeOffset) == 0x41C0
  | _, _, _ => false

theorem perm_fchmod_fchmodat_root : permRootChmodCheck = true := by
  native_decide

def permDacCheck : Bool :=
  let t := permNonRootTable
  let (_, rRead) := t.applySyscall 1
    (.faccessat atFdcwd 0x6000 faccessRok)
  let (_, rWrite) := t.applySyscall 1
    (.faccessat atFdcwd 0x6000 faccessWok)
  let (_, rExec) := t.applySyscall 1
    (.faccessat atFdcwd 0x6000 faccessXok)
  let (_, rRoRead) := t.applySyscall 1
    (.faccessat atFdcwd 0x6020 faccessRok)
  let (t1, rReadOpen) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rWriteOpen) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (_, rChmod) := t1.applySyscall 1 (.fchmod 3 0x1FF)
  let (_, rChmodAt) := t.applySyscall 1
    (.fchmodat atFdcwd 0x6000 0x1FF)
  let (t2, rDirChdir) := t.applySyscall 1 (.chdir 0x6010)
  let (_, rNewOpen) := t.applySyscall 1
    (.openat atFdcwd 0x6050 (oCreat ||| oRdwr) 0x1A4)
  let (_, rRoOpen) := t.applySyscall 1 (.openat atFdcwd 0x6020 oRdonly 0)
  rRead == 0 && rWrite == errnoValue eacces &&
  rExec == errnoValue eacces && rRoRead == errnoValue eacces &&
  rReadOpen == 3 && rWriteOpen == errnoValue eacces &&
  rChmod == errnoValue eperm && rChmodAt == errnoValue eperm &&
  rDirChdir == 0 && rNewOpen == errnoValue eacces &&
  rRoOpen == errnoValue eacces && t2.entries.length == 1

theorem perm_nonroot_dac_checks : permDacCheck = true := by
  native_decide

def permCreateModeCheck : Bool :=
  let t := permTable
  let (t1, fd1) := t.applySyscall 1
    (.openat atFdcwd 0x6030 (oCreat ||| oRdwr) 0o777)
  let (t1a, rStat1) := t1.applySyscall 1 (.fstat fd1 0x7000)
  let (t2, oldMask) := t1a.applySyscall 1 (.umask 0)
  let (t3, fd2) := t2.applySyscall 1
    (.openat atFdcwd 0x6060 (oCreat ||| oRdwr) 0o777)
  let (t3a, rStat2) := t3.applySyscall 1 (.fstat fd2 0x7100)
  match t3a.find? 1 with
  | none => false
  | some p =>
      let m := p.machine.cpu.mem
      rStat1 == 0 && rStat2 == 0 && oldMask == 0x12 &&
      m.read32 (0x7000 + UInt64.ofNat statModeOffset) == 0x81ED &&
      m.read32 (0x7100 + UInt64.ofNat statModeOffset) == 0x81FF

theorem perm_create_mode_umask : permCreateModeCheck = true := by
  native_decide
