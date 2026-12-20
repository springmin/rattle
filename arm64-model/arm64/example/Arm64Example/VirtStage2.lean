-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def stage2GuestMem : Memory :=
  -- Stage-1 tables: VA 0x1000 -> IPA 0x5000, VA 0x2000 -> IPA 0x6000
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x5403
  let mem := mem.write64 0x4010 0x6403
  -- Stage-2 tables: IPA 0x5000 -> PA 0x9000; IPA 0x6000 is unmapped
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  let mem := mem.write64 0x33028 0x9403
  -- Guest code/data
  let mem := mem.write64 0x9000 0xCAFEBABE12345678
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  let mem := mem.write32 0x400004 (encode (.ldr64 (x 2) (x 1) 0))
  let mem := mem.write32 0x400008 (encode (.str64 (x 2) (x 1) 1))
  let mem := mem.write32 0x40000C (encode (.ldr64 (x 3) (x 1) 1))
  let mem := mem.write32 0x400010 (encode (.movz (x 4) 0x2000 0))
  let mem := mem.write32 0x400014 (encode (.ldr64 (x 5) (x 4) 0))
  let mem := mem.write32 0x400020 (encode (.movz (x 1) 0x3000 0))
  mem.write32 0x400024 (encode (.ldr64 (x 2) (x 1) 0))

def stage2Start : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := stage2GuestMem }
        sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
                 vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000, inGuest := true }
    vgic := {}
    vtimer := {} }

def vstepOk (o : VirtOutcome) : VirtMachineState :=
  match o with
  | .running v => v
  | _ => {}

def stage2_1 := vstepOk (vstep stage2Start)
def stage2_2 := vstepOk (vstep stage2_1)
def stage2_3 := vstepOk (vstep stage2_2)
def stage2_4 := vstepOk (vstep stage2_3)
def stage2_5 := vstepOk (vstep stage2_4)
def stage2_6 := vstepOk (vstep stage2_5)

theorem stage2_guest_load_store_tlb :
    stage2_4.host.cpu.getReg (x 2) = 0xCAFEBABE12345678 ∧
    stage2_4.host.cpu.getReg (x 3) = 0xCAFEBABE12345678 ∧
    stage2_4.host.cpu.mem.read64 0x9008 = 0xCAFEBABE12345678 ∧
    stage2_4.host.cpu.pc = 0x400010 ∧
    stage2_4.vstlb.entries.length = 1 ∧
    stage2_4.el2.inGuest = true := by
  native_decide

theorem stage2_fault_traps_to_el2 :
    stage2_6.host.sys.currentEl = .el2 ∧
    stage2_6.host.cpu.pc = 0x800400 ∧
    stage2_6.el2.inGuest = false ∧
    stage2_6.el2.elrEl2 = 0x400014 ∧
    stage2_6.el2.farEl2 = 0x2000 ∧
    stage2_6.el2.esrEl2 = 0x90000004 ∧
    stage2_6.vstlb.entries.length = 1 := by
  native_decide

def stage1FaultStart : VirtMachineState :=
  { stage2Start with
      host := { stage2Start.host with
        cpu := { stage2Start.host.cpu with pc := 0x400020, regs := RegFile.zero } },
      vstlb := {} }

def stage1_fault_1 := vstepOk (vstep stage1FaultStart)
def stage1_fault_2 := vstepOk (vstep stage1_fault_1)

theorem stage1_fault_enters_el1 :
    stage1_fault_2.host.sys.currentEl = .el1 ∧
    stage1_fault_2.host.cpu.pc = 0x500200 ∧
    stage1_fault_2.host.sys.elrEl1 = 0x400024 ∧
    stage1_fault_2.host.sys.farEl1 = 0x3000 ∧
    stage1_fault_2.host.sys.esrEl1 = 0x90000004 ∧
    stage1_fault_2.el2.inGuest = true := by
  native_decide

def stage2TLBInvalidatedCheck : Bool :=
  let vInv := { stage2_2 with vstlb := stage2_2.vstlb.invalidateAll }
  let vNext := vstepOk (vstep vInv)
  vInv.vstlb.entries.length == 0 &&
  vNext.host.cpu.mem.read64 0x9008 == 0xCAFEBABE12345678 &&
  vNext.host.cpu.pc == 0x40000C &&
  vNext.vstlb.entries.length == 1

theorem stage2_tlb_invalidation_rebuilds :
    stage2TLBInvalidatedCheck = true := by
  native_decide

def stage2ReadOnlyMem : Memory :=
  let mem := stage2GuestMem
  mem.write64 0x33028 0x9483

def stage2WriteFaultStart : VirtMachineState :=
  let v := stage2_2
  let mem := stage2ReadOnlyMem
  { v with host := { v.host with cpu := { v.host.cpu with mem := mem } }, vstlb := {} }

def stage2WriteFault := vstepOk (vstep stage2WriteFaultStart)

theorem stage2_write_permission_fault_to_el2 :
    stage2WriteFault.host.sys.currentEl = .el2 ∧
    stage2WriteFault.host.cpu.pc = 0x800400 ∧
    stage2WriteFault.el2.inGuest = false ∧
    stage2WriteFault.el2.farEl2 = 0x1008 ∧
    stage2WriteFault.el2.esrEl2 = 0x9000000F ∧
    stage2WriteFault.host.cpu.mem.read64 0x9008 = 0 := by
  native_decide

#eval stage2_6.el2.esrEl2
