-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def mmuPermMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write32 0x400000 (encode (.ldr64 (x 2) (x 1) 0))
  mem.write8 0x8000 0xAA

def mmuPermStart : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mmuPermMemory,
             regs := RegFile.zero.set (x 1) 0x1000 }
    sys := { currentEl := .el0, pstate := { el := .el0, spSel := false, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuPermOk (o : SystemOutcome) : MachineState :=
  match o with
  | .running m => m
  | _ => {}

def mmuPermStep := mmuPermOk (stepSystemMmu mmuPermStart)

theorem mmu_user_permission_fault_vector :
    mmuPermStep.cpu.pc = 0x500400 ∧
    mmuPermStep.sys.farEl1 = 0x1000 ∧
    mmuPermStep.sys.elrEl1 = 0x400000 ∧
    mmuPermStep.sys.esrEl1 = 0x9000000F ∧
    mmuPermStep.sys.currentEl = .el1 ∧
    mmuPermStep.sys.pstate.i = true := by
  decide +kernel

#eval mmuPermStep.sys.esrEl1
