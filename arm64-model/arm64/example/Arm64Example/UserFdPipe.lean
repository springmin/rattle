-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Per-process file-descriptor table, pipe2, close, dup/dup3 and pipe
    read/write semantics in the Arm64User model. -/

def fdDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

theorem fd_constants_and_decode :
    sysDup = 23 ∧ sysDup3 = 24 ∧ sysClose = 57 ∧
    sysPipe2 = 59 ∧ sysRead = 63 ∧ sysWrite = 64 ∧
    oCloexec = 0x80000 ∧ oNonblock = 0x800 ∧
    pipe2SupportedFlagsMask = 0x80000 ∧ dup3SupportedFlagsMask = 0x80000 ∧
    emfile = 24 ∧ epipe = 32 ∧
    decodeSyscall (fdDecodeState 23 1 0 0) = .dup 1 ∧
    decodeSyscall (fdDecodeState 24 1 5 0x80000) = .dup3 1 5 0x80000 ∧
    decodeSyscall (fdDecodeState 59 0x6000 0x80000 0) = .pipe2 0x6000 0x80000 ∧
    decodeSyscall (fdDecodeState 57 3 0 0) = .close 3 ∧
    defaultFdTable.lookup 0 = some { kind := .stdin, cloexec := false } ∧
    defaultFdTable.lookup 1 = some { kind := .stdout, cloexec := false } ∧
    defaultFdTable.lookup 2 = some { kind := .stderr, cloexec := false } ∧
    defaultFdTable.lookup 3 = none := by
  decide +kernel

def fdProcess : Process := { pid := 7, tid := 7 }

def fdDupCheck : Bool :=
  let (p1, r1) := fdProcess.applySyscall (.dup 1)
  let (p2, r2) := p1.applySyscall (.dup3 1 5 oCloexec)
  let (p3, r3) := p2.applySyscall (.dup3 5 5 0)
  let (p4, r4) := p2.applySyscall (.dup3 1 6 0x400)
  let (p5, r5) := p2.applySyscall (.dup3 1 1024 0)
  let (p6, r6) := p2.applySyscall (.dup 99)
  let (p7, r7) := fdProcess.applySyscall (.close 2)
  let (_, r8) := p7.applySyscall (.close 2)
  r1 == 3 && p1.fds.lookup 3 == some { kind := .stdout, cloexec := false } &&
  r2 == 5 && p2.fds.lookup 5 == some { kind := .stdout, cloexec := true } &&
  r3 == errnoValue einval && p3.fds.lookup 5 == some { kind := .stdout, cloexec := true } &&
  r4 == errnoValue einval && p4.fds.lookup 5 == some { kind := .stdout, cloexec := true } &&
  r5 == errnoValue ebadf && p5.fds.lookup 1024 == none &&
  r6 == errnoValue ebadf &&
  p6.fds.lookup 3 == some { kind := .stdout, cloexec := false } &&
  r7 == 0 && p7.fds.lookup 2 == none &&
  r8 == errnoValue ebadf

theorem fd_dup_dup3_and_close : fdDupCheck = true := by
  native_decide

def pipeParentProcess : Process :=
  { machine := { cpu := { mem := fdWriteBytesAt Memory.zero 0x7000 [104, 101, 108, 108, 111] } } }

def fdPipeBasicCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn pipeParentProcess
  let (t2, r0) := t1.applySyscall parent (.pipe2 0x6000 0)
  match t2.find? parent with
  | none => false
  | some p =>
      let rd := (p.machine.cpu.mem.read32 0x6000).toUInt64
      let wr := (p.machine.cpu.mem.read32 0x6004).toUInt64
      let (t3, rW) := t2.applySyscall parent (.write wr 0x7000 5)
      let (t4, rR) := t3.applySyscall parent (.read rd 0x7100 5)
      let (t5, rAgain) := t4.applySyscall parent (.read rd 0x7100 5)
      let (t6, rClose) := t5.applySyscall parent (.close wr)
      let (_, rEof) := t6.applySyscall parent (.read rd 0x7100 5)
      let (_, rBadWr) := t6.applySyscall parent (.write wr 0x7000 1)
      r0 == 0 && rd == 3 && wr == 4 && t2.pipes.length == 1 && t2.nextPipeId == 2 &&
      t2.pipes.head?.map (fun e => e.1) == some 1 &&
      rW == 5 && rR == 5 &&
      (t4.find? parent).map (fun q =>
        fdReadBytesAt q.machine.cpu.mem 0x7100 5 == [104, 101, 108, 108, 111]) == some true &&
      p.fds.lookup rd == some { kind := .pipeRead 1, cloexec := false } &&
      p.fds.lookup wr == some { kind := .pipeWrite 1, cloexec := false } &&
      rAgain == errnoValue eagain &&
      rClose == 0 && rEof == 0 && rBadWr == errnoValue ebadf

theorem fd_pipe2_write_read_close_eof : fdPipeBasicCheck = true := by
  native_decide

def fdPipeDupRefCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn pipeParentProcess
  let (t2, _) := t1.applySyscall parent (.pipe2 0x6000 0)
  match t2.find? parent with
  | none => false
  | some p =>
      let rd := (p.machine.cpu.mem.read32 0x6000).toUInt64
      let wr := (p.machine.cpu.mem.read32 0x6004).toUInt64
      let (t3, dupWr) := t2.applySyscall parent (.dup wr)
      let (t4, rClose) := t3.applySyscall parent (.close wr)
      let (t5, rEmpty) := t4.applySyscall parent (.read rd 0x7100 5)
      let (t6, rWr) := t5.applySyscall parent (.write dupWr 0x7000 2)
      let (t7, rRead) := t6.applySyscall parent (.read rd 0x7100 2)
      let (t8, rCloseDup) := t7.applySyscall parent (.close dupWr)
      let (t9, rEof) := t8.applySyscall parent (.read rd 0x7100 2)
      let (t10, rPipeCloseRd) := t9.applySyscall parent (.close rd)
      let (_, rEpipe) := t10.applySyscall parent (.write wr 0x7000 1)
      dupWr == 5 && rClose == 0 && rEmpty == errnoValue eagain &&
      rWr == 2 && rRead == 2 &&
      (t7.find? parent).map (fun q =>
        fdReadBytesAt q.machine.cpu.mem 0x7100 2 == [104, 101]) == some true &&
      rCloseDup == 0 && rEof == 0 && rPipeCloseRd == 0 &&
      rEpipe == errnoValue ebadf

theorem fd_pipe_dup_refcount_eof_and_closed_fd : fdPipeDupRefCheck = true := by
  native_decide

def fdPipeEpipeCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn pipeParentProcess
  let (t2, _) := t1.applySyscall parent (.pipe2 0x6000 0)
  match t2.find? parent with
  | none => false
  | some p =>
      let rd := (p.machine.cpu.mem.read32 0x6000).toUInt64
      let wr := (p.machine.cpu.mem.read32 0x6004).toUInt64
      let (t3, rClose) := t2.applySyscall parent (.close rd)
      let (_, rWr) := t3.applySyscall parent (.write wr 0x7000 2)
      rClose == 0 && rWr == errnoValue epipe

theorem fd_pipe_write_without_reader_epipe : fdPipeEpipeCheck = true := by
  native_decide

def fdPipeEmfileCheck : Bool :=
  let p := { pipeParentProcess with
    rlimits := rlimitSet defaultRlimits rlimitNofile { cur := 3, max := 3 } }
  let (t1, parent) := ({} : ProcessTable).spawn p
  let (t2, r) := t1.applySyscall parent (.pipe2 0x6000 0)
  r == errnoValue emfile && t2.pipes.isEmpty && t2.nextPipeId == 1

theorem fd_pipe2_nofile_limit_emfile : fdPipeEmfileCheck = true := by
  native_decide

def fdPipeForkCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn pipeParentProcess
  let (t2, _) := t1.applySyscall parent (.pipe2 0x6000 0)
  match t2.find? parent with
  | none => false
  | some p =>
      let rd := (p.machine.cpu.mem.read32 0x6000).toUInt64
      let wr := (p.machine.cpu.mem.read32 0x6004).toUInt64
      match t2.fork parent with
      | none => false
      | some (t3, child) =>
          let (t4, rW) := t3.applySyscall parent (.write wr 0x7000 5)
          let (t5, rR) := t4.applySyscall child (.read rd 0x7100 5)
          let (t6, rCloseChildWr) := t5.applySyscall child (.close wr)
          let (t7, rOpen) := t6.applySyscall parent (.read rd 0x7100 5)
          let (t8, rCloseParentWr) := t7.applySyscall parent (.close wr)
          let (t9, rEof) := t8.applySyscall parent (.read rd 0x7100 5)
          rW == 5 && rR == 5 &&
          (t5.find? child).map (fun q =>
            fdReadBytesAt q.machine.cpu.mem 0x7100 5 == [104, 101, 108, 108, 111]) == some true &&
          rCloseChildWr == 0 && rOpen == errnoValue eagain &&
          rCloseParentWr == 0 && rEof == 0 &&
          (t9.find? parent).map (fun q => q.fds.lookup rd) ==
            some (some { kind := .pipeRead 1, cloexec := false })

theorem fd_pipe_shared_across_fork_and_eof : fdPipeForkCheck = true := by
  native_decide
