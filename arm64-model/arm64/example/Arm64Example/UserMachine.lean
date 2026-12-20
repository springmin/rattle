-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

def syscallTestState : State :=
  { pc := 0x400000,
    regs := RegFile.zero.set (x 8) 64 |>.set (x 0) 1 |>.set (x 1) 0x401000 |>.set (x 2) 13 }

theorem decode_write :
    decodeSyscall syscallTestState = .write 1 0x401000 13 := by
  decide +kernel

theorem exit_group_number : sysExitGroup = 94 := by decide

theorem errno_enoent : errnoValue enoent = 0xFFFFFFFFFFFFFFFE := by decide

theorem errno_roundtrip : errnoOf (errnoValue enoent) = enoent := by decide

def processTest : Process := {}

theorem brk_grows :
    (processTest.applyBrk 0x10010000).2 = 0x10010000 ∧
    (processTest.applyBrk 0x10010000).1.brkCurrent = 0x10010000 := by
  decide +kernel

theorem mmap_is_page_aligned :
    let (p, a) := processTest.applyMmap 0 0x1234 3 0x22 0 0
    a = 0x20000000 ∧ p.mmapNext = 0x20002000 := by
  decide +kernel

theorem mmap_fixed :
    (processTest.applyMmap 0x30000000 0x1000 3 0x12 0 0).2 = 0x30000000 := by
  decide +kernel

theorem exit_sets_code :
    (processTest.applySyscall (.exitGroup 7)).1.exitCode = some 7 := by
  decide +kernel

#eval decodeSyscall syscallTestState

theorem vdso_install_process :
    (processTest.installVdso 0x7FFF_2000).vdso.valid = true ∧
    (processTest.installVdso 0x7FFF_2000).vdso.base = 0x7FFF_2000 := by decide

theorem signal_delivery_process :
    let p := ((processTest.raiseSignal 11).raiseSignal 17)
    p.signals.nextDeliverable? = some 11 ∧
    (p.signals.takeDeliverable).1 = some 11 ∧
    (p.signals.takeDeliverable).2.pending &&& sigBit 11 = 0 := by decide

def processTestTable : ProcessTable := {}

theorem process_table_spawn :
    let (t, pid1) := processTestTable.spawn {}
    let (t, pid2) := t.spawn {}
    pid1 = 1 ∧ pid2 = 2 ∧ t.entries.length = 2 := by decide


theorem process_table_signal :
    let (t, pid) := processTestTable.spawn {}
    let t' := t.deliverSignal pid 15
    t'.hasPendingSignal pid 15 = true := by
  decide

theorem sigprocmask_block :
    let mem := Memory.zero.write64 0x5000 (sigBit 2)
    let p : Process := { machine := { cpu := { mem := mem } } }
    let (p', r) := p.applySyscall (.rtSigprocmask 0 0x5000 0)
    r = 0 ∧ p'.signals.blocked &&& sigBit 2 ≠ 0 := by
  decide

def signalFrameCheck : Bool :=
  let p0 : Process := { machine := { cpu := { pc := 0x400100, sp := 0x7FFF_F000 } } }
  let p1 := p0.raiseSignal sigTerm
  match p1.deliverNextSignal with
  | none => false
  | some (frame, p2) =>
      frame.signo == sigTerm && frame.savedPc == 0x400100 && frame.savedSp == 0x7FFF_F000 &&
      p2.signals.pending == 0 && (p2.signals.blocked &&& sigBit sigTerm) != 0 &&
      (p2.restoreSignalFrame frame).signals.blocked == p1.signals.blocked

theorem signal_frame_roundtrip : signalFrameCheck = true := by decide

def forkCheck : Bool :=
  let (t, pid1) := processTestTable.spawn { machine := { cpu := { pc := 0x5000 } } }
  match t.fork pid1 with
  | none => false
  | some (t', pid2) =>
      pid2 == 2 && t'.nextPid == 3 &&
      (t'.find? pid2).map (fun p => p.machine.cpu.pc) == some 0x5000

theorem process_table_fork : forkCheck = true := by decide

theorem vdso_page_entry :
    let v := ({} : VdsoState).install 0x7FFF_1234
    v.pageBase = some 0x7FFF_1000 ∧
    v.entryFor .clockGettime = some 0x7FFF_1040 := by
  decide

def execveTestImage : Arm64User.Elf.Image :=
  { entry := 0x400000, sp := 0x7FFF_F000, mem := Memory.zero }

def execveTestProcess : Process :=
  ({} : Process).execve execveTestImage ["prog", "arg1"] ["ENV=1"]

theorem execve_sets_entry_and_stack :
    execveTestProcess.machine.cpu.pc = 0x400000 ∧
    (execveTestProcess.machine.cpu.sp &&& 0xF) = 0 ∧
    execveTestProcess.machine.cpu.mem.read64 execveTestProcess.machine.cpu.sp = 2 := by
  native_decide

theorem execve_writes_argv_strings :
    (addressOfString execveTestProcess.machine.cpu.mem execveTestProcess.machine.cpu.sp "prog").isSome = true ∧
    (addressOfString execveTestProcess.machine.cpu.mem execveTestProcess.machine.cpu.sp "arg1").isSome = true ∧
    (addressOfString execveTestProcess.machine.cpu.mem execveTestProcess.machine.cpu.sp "ENV=1").isSome = true := by
  native_decide

def signalFrameMemoryCheck : Bool :=
  let f : SignalFrame := { signo := 15, savedPc := 0x400100, savedSp := 0x7FFF_F000,
                           savedBlocked := sigBit 2 }
  let m := f.writeToMemory Memory.zero 0x1000
  let g := SignalFrame.readFromMemory m 0x1000
  g.signo == 15 && g.savedPc == 0x400100 && g.savedSp == 0x7FFF_F000 && g.savedBlocked == sigBit 2

theorem signal_frame_memory_layout : signalFrameMemoryCheck = true := by decide

def schedulerCheck : Bool :=
  let s0 : Scheduler := {}
  let (s1, pid1) := s0.spawn {}
  let (s2, pid2) := s1.spawn {}
  let s3 := s2.pickNext
  let s4 := s3.pickNext
  pid1 == 1 && pid2 == 2 &&
  s3.current == some pid1 && s4.current == some pid2 &&
  (s4.ready == [pid1]) && (s4.table.entries.length == 2)

theorem scheduler_round_robin : schedulerCheck = true := by decide

def handlerDeliveryCheck : Bool :=
  let p0 : Process :=
    { machine := { cpu := { pc := 0x400100, sp := 0x7FFF_F000, mem := Memory.zero } } }
  let p1 := (p0.registerSignalHandler sigTerm 0x5000).raiseSignal sigTerm
  match p1.deliverSignalToHandler with
  | none => false
  | some (_, p2) =>
      let frameAddr := p2.machine.cpu.sp
      let memFrame := SignalFrame.readFromMemory p2.machine.cpu.mem frameAddr
      p2.machine.cpu.pc == 0x5000 &&
      p2.machine.cpu.sp == 0x7FFF_EFE0 &&
      memFrame.signo == sigTerm &&
      memFrame.savedPc == 0x400100 &&
      memFrame.savedSp == 0x7FFF_F000 &&
      p2.signals.pending == 0 &&
      (p2.signals.blocked &&& sigBit sigTerm) != 0 &&
      let p3 := p2.returnFromSignalHandler frameAddr
      p3.machine.cpu.pc == 0x400100 &&
      p3.machine.cpu.sp == 0x7FFF_F000 &&
      p3.signals.blocked == p1.signals.blocked

theorem signal_handler_stack_delivery : handlerDeliveryCheck = true := by decide

def vdsoPageMemory : Memory :=
  (({} : VdsoState).install 0x7FFF_1000).writePage Memory.zero

theorem vdso_page_code :
    vdsoPageMemory.read32 (0x7FFF_1000 + VdsoFunction.clockGettime.offset) = 0xD2800E28 ∧
    vdsoPageMemory.read32 (0x7FFF_1000 + VdsoFunction.clockGettime.offset + 4) = 0xD4000001 ∧
    vdsoPageMemory.read32 (0x7FFF_1000 + VdsoFunction.clockGettime.offset + 8) = 0xD65F03C0 := by
  native_decide

def schedulerQuantumCheck : Bool :=
  let s0 : Scheduler := {}
  let (s1, _pid1) := s0.spawn {}
  let (s2, _pid2) := s1.spawn {}
  let s3 := s2.pickNext
  let s4 := s3.tick
  let s5 := s4.tick
  let s6 := s5.tick
  s3.current == some 1 && s3.quantumLeft == 2 &&
  s4.quantumLeft == 1 && s5.quantumLeft == 0 &&
  s6.current == some 2 && s6.quantumLeft == 2

theorem scheduler_quantum_round_robin : schedulerQuantumCheck = true := by decide

def clockGettimeCheck : Bool :=
  let ts : UInt64 := 0x6000
  let p : Process := { machine := { cpu := { mem := Memory.zero } } }
  let (p', r) := p.applySyscall (.clockGettime 0 ts)
  r == 0 &&
  p'.machine.cpu.mem.read64 ts == 1700000000 &&
  p'.machine.cpu.mem.read64 (ts + 8) == 123

theorem clock_gettime_writes_timespec : clockGettimeCheck = true := by decide

theorem execve_installs_vdso_page :
    execveTestProcess.vdso.valid = true ∧
    execveTestProcess.machine.cpu.mem.read32 (0x7FFF_0000 + VdsoFunction.clockGettime.offset) = 0xD2800E28 := by
  native_decide
