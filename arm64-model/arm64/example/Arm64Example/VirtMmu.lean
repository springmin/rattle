-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def virtMmuMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0xCAFEBABE12345678
  let mem := mem.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  mem.write32 0x400004 (encode (.ldr64 (x 2) (x 1) 0))

def virtMmuStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := virtMmuMemory }
        sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true },
                 vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }
    el2 := ((({ hcrEl2 := 1 } : El2State).forceVirtualIrq) |> fun e => { e with inGuest := true })
    vgic := {}
    vtimer := {} }

def vstepOk (o : VirtOutcome) : VirtMachineState :=
  match o with
  | .running v => v
  | _ => {}

def virtMmu1 := vstepOk (vstep virtMmuStart)
def virtMmu2 := vstepOk (vstep virtMmu1)

theorem virt_mmu_ldr_translated :
    virtMmu2.host.cpu.getReg (x 2) = 0xCAFEBABE12345678 ∧
    virtMmu2.host.cpu.pc = 0x400008 ∧
    virtMmu2.host.tlb.entries.length = 1 ∧
    virtMmu2.el2.hasForcedVirtualIrq = true := by
  decide +kernel

theorem hcr_forced_virtual_irq_bits :
    hcrViBit = 128 ∧ hcrVfBit = 64 ∧
    (({ hcrEl2 := 1 } : El2State).forceVirtualFiq).hasForcedVirtualFiq = true ∧
    (({ hcrEl2 := 1 } : El2State).forceVirtualFiq).hasForcedVirtualIrq = false := by
  decide

#eval virtMmu2.host.cpu.getReg (x 2)
