-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def mmuVecMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0x0123456789ABCDEF
  let mem := mem.write64 0x8008 0xFEDCBA9876543210
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  let mem := mem.write32 0x400004 (encode (.ldrQ (x 0) (x 1) 0))
  let mem := mem.write32 0x400008 (encode (.strQ (x 0) (x 1) 1))
  let mem := mem.write32 0x40000C (encode (.ldr64 (x 2) (x 1) 2))
  mem.write32 0x400010 (encode (.ldr64 (x 3) (x 1) 3))

def mmuVecStart : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mmuVecMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuVecOk (o : SystemOutcome) : MachineState :=
  match o with
  | .running m => m
  | _ => {}

def mv1 := mmuVecOk (stepSystemMmu mmuVecStart)
def mv2 := mmuVecOk (stepSystemMmu mv1)
def mv3 := mmuVecOk (stepSystemMmu mv2)
def mv4 := mmuVecOk (stepSystemMmu mv3)
def mv5 := mmuVecOk (stepSystemMmu mv4)

theorem mmu_vec_q_roundtrip :
    mv5.cpu.getReg (x 2) = 0x0123456789ABCDEF ∧
    mv5.cpu.getReg (x 3) = 0xFEDCBA9876543210 ∧
    mv5.cpu.pc = 0x400014 ∧
    mv5.tlb.entries.length = 1 := by
  decide +kernel

#eval mv5.cpu.getReg (x 3)

def mmuPairMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0x1111222233334444
  let mem := mem.write64 0x8008 0x5555666677778888
  let mem := mem.write64 0x8010 0x9999AAAABBBBCCCC
  let mem := mem.write64 0x8018 0xDDDDEEEEFFFF0000
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  let mem := mem.write32 0x400004 (encode (.ldpQ (x 0) (x 1) (x 1) 0))
  let mem := mem.write32 0x400008 (encode (.stpQ (x 0) (x 1) (x 1) 1))
  let mem := mem.write32 0x40000C (encode (.ldr64 (x 2) (x 1) 4))
  mem.write32 0x400010 (encode (.ldr64 (x 3) (x 1) 5))

def mmuPairStart : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mmuPairMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mp1 := mmuVecOk (stepSystemMmu mmuPairStart)
def mp2 := mmuVecOk (stepSystemMmu mp1)
def mp3 := mmuVecOk (stepSystemMmu mp2)
def mp4 := mmuVecOk (stepSystemMmu mp3)
def mp5 := mmuVecOk (stepSystemMmu mp4)

theorem mmu_ldp_stp_q_roundtrip :
    mp5.cpu.getReg (x 2) = 0x9999AAAABBBBCCCC ∧
    mp5.cpu.getReg (x 3) = 0xDDDDEEEEFFFF0000 ∧
    mp5.cpu.pc = 0x400014 := by
  decide +kernel

#eval mp5.cpu.getReg (x 2)
