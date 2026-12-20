-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def mmuExecMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0x123456789ABCDEF0
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  mem.write32 0x400004 (encode (.ldr64 (x 2) (x 1) 0))

def mmuExecStart : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mmuExecMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuStepOk (o : SystemOutcome) : MachineState :=
  match o with
  | .running m => m
  | _ => {}

def mmuStep1 := mmuStepOk (stepSystemMmu mmuExecStart)
def mmuStep2 := mmuStepOk (stepSystemMmu mmuStep1)

theorem mmu_exec_movz :
    mmuStep1.cpu.getReg (x 1) = 0x1000 ∧ mmuStep1.cpu.pc = 0x400004 := by
  decide +kernel

theorem mmu_exec_ldr_translated :
    mmuStep2.cpu.getReg (x 2) = 0x123456789ABCDEF0 ∧
    mmuStep2.cpu.pc = 0x400008 ∧
    mmuStep2.tlb.entries.length = 1 := by
  decide +kernel

def mmuFaultStart : MachineState :=
  { cpu := { pc := 0x400004, sp := 0x7FFF_F000, mem := mmuExecMemory,
             regs := RegFile.zero.set (x 1) 0x9000 }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuFaultStep := mmuStepOk (stepSystemMmu mmuFaultStart)

theorem mmu_exec_fault_vector :
    mmuFaultStep.cpu.pc = 0x500200 ∧
    mmuFaultStep.sys.farEl1 = 0x9000 ∧
    mmuFaultStep.sys.elrEl1 = 0x400004 ∧
    mmuFaultStep.sys.esrEl1 = 0x90000004 ∧
    mmuFaultStep.sys.currentEl = .el1 ∧
    mmuFaultStep.sys.pstate.d = true := by
  decide +kernel

#eval mmuStep2.cpu.getReg (x 2)
