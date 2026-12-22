-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux prlimit64(2) resource-limit semantics: defaults, get/set rlimit64
    structs, validation and cross-process target limits with caller buffers. -/

def prlimitDecodeState (pid resource newLimit oldLimit : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) 261
      |>.set (x 0) pid
      |>.set (x 1) resource
      |>.set (x 2) newLimit
      |>.set (x 3) oldLimit }

theorem prlimit_constants_and_decode :
    sysPrlimit64 = 261 ∧
    rlimitCpu = 0 ∧ rlimitStack = 3 ∧ rlimitNofile = 7 ∧
    rlimitNlimits = 16 ∧ prlimitStructSize = 16 ∧
    rlimInfinity = 0xFFFFFFFFFFFFFFFF ∧
    defaultRlimit rlimitNofile = { cur := 1024, max := 4096 } ∧
    defaultRlimit rlimitStack = { cur := 0x800000, max := rlimInfinity } ∧
    defaultRlimit rlimitCpu = { cur := rlimInfinity, max := rlimInfinity } ∧
    decodeSyscall (prlimitDecodeState 0 7 0x5000 0x5100) =
      .prlimit64 0 7 0x5000 0x5100 := by
  decide +kernel

def prlimitProcessMem : Memory :=
  let mem := Memory.zero
  let mem := mem.write64 0x5000 256
  let mem := mem.write64 0x5008 512
  let mem := mem.write64 0x5200 512
  mem.write64 0x5208 256

def prlimitProcess : Process :=
  { pid := 5, tid := 5, machine := { cpu := { mem := prlimitProcessMem } } }

theorem prlimit_get_default_and_set :
    let (p0, r0) := prlimitProcess.applySyscall (.prlimit64 0 rlimitNofile 0 0x5100)
    let (p1, r1) := p0.applySyscall (.prlimit64 0 rlimitNofile 0x5000 0x5300)
    let (p2, r2) := p0.applySyscall (.prlimit64 0 rlimitNofile 0 0x5400)
    r0 = 0 ∧ p0.machine.cpu.mem.read64 0x5100 = 1024 ∧
    p0.machine.cpu.mem.read64 0x5108 = 4096 ∧
    r1 = 0 ∧ rlimitGet p1.rlimits rlimitNofile = { cur := 256, max := 512 } ∧
    p1.machine.cpu.mem.read64 0x5300 = 1024 ∧
    p1.machine.cpu.mem.read64 0x5308 = 4096 ∧
    r2 = 0 ∧ p2.machine.cpu.mem.read64 0x5400 = 1024 ∧
    p2.machine.cpu.mem.read64 0x5408 = 4096 := by
  decide +kernel

theorem prlimit_validation :
    let (_, rBadLim) := prlimitProcess.applySyscall (.prlimit64 0 rlimitNofile 0x5200 0x5500)
    let (_, rBadRes) := prlimitProcess.applySyscall (.prlimit64 0 rlimitNlimits 0 0x5500)
    let (_, rBadPid) := prlimitProcess.applySyscall (.prlimit64 99 rlimitNofile 0 0x5500)
    let (pAfter, rNoPtrs) := prlimitProcess.applySyscall (.prlimit64 0 rlimitNofile 0 0)
    rBadLim = errnoValue einval ∧
    rBadRes = errnoValue einval ∧
    rBadPid = errnoValue esrch ∧
    rNoPtrs = 0 ∧ rlimitGet pAfter.rlimits rlimitNofile = { cur := 1024, max := 4096 } := by
  decide +kernel

def prlimitParent : Process :=
  { machine := { cpu := { mem := (Memory.zero.write64 0x5000 128).write64 0x5008 256 } } }

def prlimitCrossCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn prlimitParent
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let (t3, r1) := t2.applySyscall parent (.prlimit64 child rlimitNofile 0x5000 0x5100)
      let (t4, r2) := t3.applySyscall parent (.prlimit64 child rlimitNofile 0 0x5200)
      let (_, r3) := t3.applySyscall parent (.prlimit64 12345 rlimitNofile 0 0x5200)
      r1 == 0 && r2 == 0 && r3 == errnoValue esrch &&
      (t3.find? parent).map (fun p => p.machine.cpu.mem.read64 0x5100) == some 1024 &&
      (t3.find? parent).map (fun p => p.machine.cpu.mem.read64 0x5108) == some 4096 &&
      (t3.find? child).map (fun p => rlimitGet p.rlimits rlimitNofile) ==
        some { cur := 128, max := 256 } &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x5200) == some 128 &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x5208) == some 256

theorem prlimit_cross_process_limits_and_caller_buffer :
    prlimitCrossCheck = true := by
  native_decide
