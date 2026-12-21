-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux execve image replacement, initial argv/envp stack layout and state reset. -/

theorem decode_execve_syscall :
    let regs : RegFile := (((RegFile.zero.set (x 8) 221).set (x 0) 0x1000).set (x 1) 0x2000).set (x 2) 0x3000
    decodeSyscall { regs := regs } = .execve 0x1000 0x2000 0x3000 := by
  decide +kernel

def execveTinyImage : Arm64User.Elf.Image :=
  { entry := 0x400000, sp := 0x7FFF_F000,
    mem := Memory.zero.write32 0x400000 (encode (.movz (x 0) 7 0)),
    segments := [ { vaddr := 0x400000, memsz := 0x1000, flags := 5 } ] }

def execveStackLayoutCheck : Bool :=
  let (mem, sp) := setupUserStack Memory.zero ["prog", "arg1"] ["ENV=1"] 0x7FFF_F000
  let argc := mem.read64 sp
  let argv0 := mem.read64 (sp + 8)
  let argv1 := mem.read64 (sp + 16)
  let argvNull := mem.read64 (sp + 24)
  let envp0 := mem.read64 (sp + 32)
  let envpNull := mem.read64 (sp + 40)
  argc == 2 &&
  (sp &&& 0xF) == 0 &&
  argvNull == 0 &&
  envpNull == 0 &&
  addressOfString mem sp "prog" == some argv0 &&
  addressOfString mem sp "arg1" == some argv1 &&
  addressOfString mem sp "ENV=1" == some envp0

theorem execve_initial_stack_layout :
    execveStackLayoutCheck = true := by
  native_decide

def execveChildProcess : Process :=
  { pid := 2, tid := 2, parentPid := 1, pgid := 2, sid := 1,
    handlers := [
      (10, { handler := 0x4000, flags := 0 }),
      (12, { handler := sigIgn, flags := 0 }) ],
    altStack := { sp := 0x7000, size := 0x100, flags := 1 },
    threads := [{ tid := 3, pc := 0x2000, sp := 0x7000 }],
    exitCode := some 9,
    machine := { cpu := ({ pc := 0x2000, mem := Memory.zero.write32 0x2000 (encode .nop) } : State) } }

def execveParentProcess : Process :=
  { pid := 1, tid := 1, pgid := 1, sid := 1,
    machine := { cpu := ({ pc := 0x1000, mem := Memory.zero.write32 0x1000 0x11223344 } : State) } }

def execveTableCheck : Bool :=
  let t : ProcessTable :=
    { nextPid := 3, nextTid := 4,
      entries := [(1, execveParentProcess), (2, execveChildProcess)] }
  match t.execve 2 execveTinyImage ["newprog", "arg1"] ["ENV=1"] with
  | none => false
  | some t' =>
      match t'.find? 2, t'.find? 1 with
      | some c, some p =>
          c.pid == 2 && c.tid == 2 && c.parentPid == 1 && c.pgid == 2 && c.sid == 1 &&
          c.machine.cpu.pc == 0x400000 &&
          (c.machine.cpu.sp &&& 0xF) == 0 &&
          c.machine.cpu.mem.read32 0x400000 == encode (.movz (x 0) 7 0) &&
          c.machine.cpu.mem.read64 c.machine.cpu.sp == 2 &&
          addressOfString c.machine.cpu.mem c.machine.cpu.sp "newprog" ==
            some (c.machine.cpu.mem.read64 (c.machine.cpu.sp + 8)) &&
          addressOfString c.machine.cpu.mem c.machine.cpu.sp "arg1" ==
            some (c.machine.cpu.mem.read64 (c.machine.cpu.sp + 16)) &&
          addressOfString c.machine.cpu.mem c.machine.cpu.sp "ENV=1" ==
            some (c.machine.cpu.mem.read64 (c.machine.cpu.sp + 32)) &&
          c.machine.cpu.mem.read64 (c.machine.cpu.sp + 24) == 0 &&
          c.machine.cpu.mem.read64 (c.machine.cpu.sp + 40) == 0 &&
          c.handlers == [(12, { handler := sigIgn, flags := 0 })] &&
          c.altStack == {} &&
          c.threads == [] &&
          c.exitCode.isNone &&
          c.brkCurrent == 0x10000000 &&
          c.mmapNext == 0x20000000 &&
          p.machine.cpu.pc == 0x1000 &&
          p.machine.cpu.mem.read32 0x1000 == 0x11223344 &&
          p.machine.cpu.mem.read32 0x400000 == 0
      | _, _ => false

theorem execve_replaces_target_and_resets_state :
    execveTableCheck = true := by
  native_decide

def execveMissingPidCheck : Bool :=
  ({} : ProcessTable).execve 99 execveTinyImage ["x"] [] |>.isNone

theorem execve_missing_pid_returns_none :
    execveMissingPidCheck = true := by
  decide +kernel
