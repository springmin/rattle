-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def mmuScalarMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0x0123456789ABCDEF
  let mem := mem.write8 0x8000 0x80
  let mem := mem.write8 0x8002 0xFE
  let mem := mem.write8 0x8003 0xFF
  let mem := mem.write8 0x8004 0xFC
  let mem := mem.write8 0x8005 0xFF
  let mem := mem.write8 0x8006 0xFF
  let mem := mem.write8 0x8007 0xFF
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  let mem := mem.write32 0x400004 (encode (.ldrsb64 (x 2) (x 1) 0))
  let mem := mem.write32 0x400008 (encode (.ldrh (x 3) (x 1) 1))
  let mem := mem.write32 0x40000C (encode (.ldrsw (x 4) (x 1) 1))
  let mem := mem.write32 0x400010 (encode (.ldr64Post (x 5) (x 1) 8))
  mem.write32 0x400014 (encode .nop)

def mmuScalarStart : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mmuScalarMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuScalarStepOk (o : SystemOutcome) : MachineState :=
  match o with
  | .running m => m
  | _ => {}

def ms0 := mmuScalarStart
def ms1 := mmuScalarStepOk (stepSystemMmu ms0)
def ms2 := mmuScalarStepOk (stepSystemMmu ms1)
def ms3 := mmuScalarStepOk (stepSystemMmu ms2)
def ms4 := mmuScalarStepOk (stepSystemMmu ms3)
def ms5 := mmuScalarStepOk (stepSystemMmu ms4)

theorem mmu_scalar_signed_byte :
    ms2.cpu.getReg (x 2) = 0xFFFFFFFFFFFFFF80 := by decide +kernel

theorem mmu_scalar_half :
    ms3.cpu.getReg (x 3) = 0xFFFE := by decide +kernel

theorem mmu_scalar_signed_word :
    ms4.cpu.getReg (x 4) = 0xFFFFFFFFFFFFFFFC := by decide +kernel

theorem mmu_scalar_post_index_translated :
    ms5.cpu.getReg (x 5) = 0xFFFFFFFCFFFECD80 ∧
    ms5.cpu.getReg (x 1) = 0x1008 ∧
    ms5.cpu.pc = 0x400014 ∧
    ms5.tlb.entries.length = 1 := by
  decide +kernel

#eval ms5.cpu.getReg (x 5)
