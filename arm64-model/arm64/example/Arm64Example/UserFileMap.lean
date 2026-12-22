-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Regular-file descriptor operations (openat/lseek/fstatat/read/write) and
    file-backed mmap snapshot semantics in the Arm64User model. -/

def fileDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def fileConstCheck : Bool :=
  sysOpenat == 56 && sysLseek == 62 && sysNewfstatat == 79 && sysMmap == 222 &&
  oRdonly == 0 && oWronly == 1 && oRdwr == 2 && oAccmode == 3 &&
  oCreat == 0x40 && oTrunc == 0x200 && oCloexec == 0x80000 &&
  openatSupportedFlagsMask == 0x80243 &&
  atFdcwd == 0xFFFFFFFFFFFFFF9C && seekSet == 0 && seekCur == 1 && seekEnd == 2 &&
  mapAnonymous == 0x20 && mapPrivate == 2 && mapShared == 1 &&
  statStructSize == 128 && statModeOffset == 16 && statNlinkOffset == 20 &&
  statSizeOffset == 48 && statBlksizeOffset == 56 && statBlocksOffset == 64 &&
  statFileModeReg == 0x81A4 && espipe == 29 && eacces == 13 &&
  decodeSyscall (fileDecodeState 56 atFdcwd 0x6000 0x80000 0 0 0) ==
    .openat atFdcwd 0x6000 0x80000 0 &&
  decodeSyscall (fileDecodeState 62 3 1 1 0 0 0) == .lseek 3 1 1 &&
  decodeSyscall (fileDecodeState 79 atFdcwd 0x6000 0x7100 0 0 0) ==
    .fstatat atFdcwd 0x6000 0x7100 0 &&
  decodeSyscall (fileDecodeState 222 0 0x1000 1 2 3 0) ==
    .mmap 0 0x1000 1 2 3 0

theorem file_constants_and_decode : fileConstCheck = true := by
  native_decide

def filePathMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x6000 "data.txt".toUTF8.toList
  m.write8 0x6008 0

def fileTestProcess : Process :=
  { machine := { cpu := { mem := filePathMem } } }

def fileSetupTable : ProcessTable :=
  let t0 : ProcessTable := { filesystem := [("data.txt", [97, 98, 99, 100, 101, 102])] }
  let (t1, _) := t0.spawn fileTestProcess
  t1

def fileOpenReadStatCheck : Bool :=
  let t := fileSetupTable
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 0 0)
  let (t2, rRead1) := t1.applySyscall 1 (.read fd 0x7000 3)
  let (t3, pos1) := t2.applySyscall 1 (.lseek fd 1 seekCur)
  let (t4, rRead2) := t3.applySyscall 1 (.read fd 0x7000 5)
  let (t5, rEof) := t4.applySyscall 1 (.read fd 0x7000 5)
  let (t6, rEnd) := t5.applySyscall 1 (.lseek fd 0 seekEnd)
  let (t7, rStat) := t6.applySyscall 1 (.fstatat atFdcwd 0x6000 0x7100 0)
  let (_, rWrite) := t6.applySyscall 1 (.write fd 0x7000 1)
  match t1.find? 1, t7.find? 1 with
  | some p1, some p7 =>
      let mem := p7.machine.cpu.mem
      fd == 3 && rRead1 == 3 && pos1 == 4 && rRead2 == 2 && rEof == 0 &&
      rEnd == 6 && rStat == 0 && rWrite == errnoValue ebadf &&
      p1.fds.lookup fd == some { kind := .file 1, cloexec := false } &&
      t1.openFiles.lookup 1 == some
        { path := "data.txt", offset := 0, readable := true, writable := false } &&
      fdReadBytesAt mem 0x7000 2 == [101, 102] &&
      mem.read64 (0x7100 + UInt64.ofNat statInoOffset) == 1 &&
      mem.read32 (0x7100 + UInt64.ofNat statModeOffset) == 0x81A4 &&
      mem.read32 (0x7100 + UInt64.ofNat statNlinkOffset) == 1 &&
      mem.read64 (0x7100 + UInt64.ofNat statSizeOffset) == 6 &&
      mem.read32 (0x7100 + UInt64.ofNat statBlksizeOffset) == 4096 &&
      mem.read64 (0x7100 + UInt64.ofNat statBlocksOffset) == 1
  | _, _ => false

theorem file_openat_read_lseek_fstatat : fileOpenReadStatCheck = true := by
  native_decide

def fileCreateWriteCheck : Bool :=
  let t := fileSetupTable
  let mem := fdWriteBytesAt ((t.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero)
    0x6200 "new.txt".toUTF8.toList
  let mem := mem.write8 0x6207 0
  let mem := fdWriteBytesAt mem 0x7000 [120, 121]
  let t1 :=
    { t with entries := t.entries.map (fun (e : UInt64 × Process) =>
        if e.1 == 1 then
          (e.1, { e.2 with machine := { e.2.machine with
            cpu := { e.2.machine.cpu with mem := mem } } })
        else e) }
  let (t2, fd) := t1.applySyscall 1 (.openat atFdcwd 0x6200 (oRdwr ||| oCreat ||| oCloexec) 0)
  let (t3, rWr) := t2.applySyscall 1 (.write fd 0x7000 2)
  let (t4, pos0) := t3.applySyscall 1 (.lseek fd 0 seekSet)
  let (t5, rRd) := t4.applySyscall 1 (.read fd 0x7100 2)
  let (t6, rStat) := t5.applySyscall 1 (.fstatat atFdcwd 0x6200 0x7200 0)
  let (_, rMiss) := t.applySyscall 1 (.openat atFdcwd 0x6200 0 0)
  match t2.find? 1, t5.find? 1, t6.find? 1 with
  | some p2, some p5, some p6 =>
      let m5 := p5.machine.cpu.mem
      let m6 := p6.machine.cpu.mem
      fd == 3 && p2.fds.lookup 3 == some { kind := .file 1, cloexec := true } &&
      rWr == 2 && pos0 == 0 && rRd == 2 &&
      fdReadBytesAt m5 0x7100 2 == [120, 121] &&
      rStat == 0 && m6.read64 (0x7200 + UInt64.ofNat statSizeOffset) == 2 &&
      rMiss == errnoValue enoent
  | _, _, _ => false

theorem file_openat_create_write_lseek_stat : fileCreateWriteCheck = true := by
  native_decide

def fileMmapCheck : Bool :=
  let t := fileSetupTable
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 0 0)
  let (t2, base) := t1.applySyscall 1 (.mmap 0 0x1000 protRead (mapPrivate ||| 0) fd 0)
  let (_, rUnaligned) := t1.applySyscall 1 (.mmap 0 0x1000 protRead mapPrivate fd 1)
  let (_, rBadFd) := t1.applySyscall 1 (.mmap 0 0x1000 protRead mapPrivate 99 0)
  let (_, rSharedRo) := t1.applySyscall 1
    (.mmap 0 0x1000 (protRead ||| protWrite) mapShared fd 0)
  match t2.find? 1 with
  | none => false
  | some p =>
      let mem := p.machine.cpu.mem
      base == 0x20000000 && p.mmapNext == 0x20001000 &&
      mem.read8 base == 97 && mem.read8 (base + 5) == 102 &&
      mem.read8 (base + 6) == 0 &&
      rUnaligned == errnoValue einval && rBadFd == errnoValue ebadf &&
      rSharedRo == errnoValue eacces

theorem file_mmap_loads_file_contents : fileMmapCheck = true := by
  native_decide
