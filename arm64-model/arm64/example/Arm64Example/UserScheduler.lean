-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-- Program fragment used by the scheduler tests: `movz x0, #7; nop; nop; ...`. -/
def schedulerProgramMemory (base : UInt64) : Memory :=
  let mem := Memory.zero.write32 base (encode (.movz (x 0) 7 0))
  let mem := mem.write32 (base + 4) (encode .nop)
  mem.write32 (base + 8) (encode .nop)

def schedulerProcessAt (base : UInt64) : Process :=
  { machine := { cpu := { pc := base, mem := schedulerProgramMemory base } } }

def schedulerStepCheck : Bool :=
  let s0 : Scheduler := {}
  let (s1, pid1) := s0.spawn (schedulerProcessAt 0x400000)
  let (s2, pid2) := s1.spawn (schedulerProcessAt 0x500000)
  let s3 := s2.pickNext
  let (s4, out1) := s3.stepCurrent
  let (s5, out2) := s4.stepCurrent
  let (s6, out3) := s5.stepCurrent
  let (s7, out4) := s6.stepCurrent
  let okOutcome : Option SystemOutcome → Bool
    | some (.running _) => true
    | _ => false
  pid1 == 1 && pid2 == 2 &&
  s3.current == some pid1 &&
  s4.current == some pid1 && s4.quantumLeft == 1 &&
  s5.current == some pid1 && s5.quantumLeft == 0 &&
  s6.current == some pid2 && s6.quantumLeft == 1 &&
  s7.current == some pid2 && s7.quantumLeft == 0 &&
  (s5.table.find? pid1).map (fun p => p.machine.cpu.pc) == some 0x400008 &&
  (s6.table.find? pid1).map (fun p => p.machine.cpu.pc) == some 0x400008 &&
  (s7.table.find? pid2).map (fun p => p.machine.cpu.pc) == some 0x500008 &&
  (s5.table.find? pid1).map (fun p => p.machine.cpu.getReg (x 0)) == some 7 &&
  okOutcome out1 && okOutcome out2 && okOutcome out3 && okOutcome out4

theorem scheduler_step_current_rotates_quantum : schedulerStepCheck = true := by
  native_decide

/-- A halted process records its exit code and is rotated out. -/
def schedulerHaltedCheck : Bool :=
  let haltedProcess : Process :=
    { machine := { cpu := { halted := true, exitCode := 5 } } }
  let s0 : Scheduler := {}
  let (s1, pid1) := s0.spawn (schedulerProcessAt 0x400000)
  let (s2, pid2) := s1.spawn haltedProcess
  let s3 := s2.pickNext
  let (s4, _) := s3.stepCurrent
  let (s5, _) := s4.stepCurrent
  let (s6, out) := s5.stepCurrent
  let isHalted : Option SystemOutcome → Bool
    | some (.halted 5) => true
    | _ => false
  pid1 == 1 && pid2 == 2 &&
  s6.current == some pid1 &&
  (s6.table.find? pid2).map (fun p => p.exitCode) == some (some 5) &&
  isHalted out

theorem scheduler_halted_process_records_exit : schedulerHaltedCheck = true := by
  native_decide

/-- `ProcessTable.execve` replaces only the selected pid image and installs a fresh stack/vDSO. -/
def tableExecveMemory : Memory :=
  Memory.zero.write32 0x400000 (encode (.movz (x 0) 3 0))

def execveImage : Arm64User.Elf.Image :=
  { entry := 0x400000, sp := 0x7FFF_F000, mem := tableExecveMemory }

def tableExecveCheck : Bool :=
  let t0 : ProcessTable := {}
  let (t1, pid1) := t0.spawn { machine := { cpu := { pc := 0x11110000 } } }
  let (t2, pid2) := t1.spawn { machine := { cpu := { pc := 0x22220000 } } }
  match t2.execve pid1 execveImage ["newprog", "x"] ["A=B"] with
  | none => false
  | some t3 =>
      match t3.find? pid1, t3.find? pid2 with
      | some p1, some p2 =>
          p1.machine.cpu.pc == 0x400000 &&
          p1.machine.sys.currentEl == .el0 &&
          p1.vdso.valid &&
          p1.machine.cpu.mem.read32 0x400000 == encode (.movz (x 0) 3 0) &&
          p1.machine.cpu.mem.read32 (p1.vdso.base + VdsoFunction.clockGettime.offset) == 0xD2800E28 &&
          (addressOfString p1.machine.cpu.mem p1.machine.cpu.sp "newprog").isSome &&
          p2.machine.cpu.pc == 0x22220000
      | _, _ => false

theorem process_table_execve_replaces_only_target : tableExecveCheck = true := by
  native_decide

def tableExecveMissingPidCheck : Bool :=
  let t0 : ProcessTable := {}
  (t0.execve 99 execveImage ["x"] []).isNone

theorem process_table_execve_missing_pid : tableExecveMissingPidCheck = true := by
  decide
