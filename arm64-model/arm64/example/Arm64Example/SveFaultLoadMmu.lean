-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! System-level SVE LDFF1/LDNF1 fault model with stage-1 MMU translation,
    TLB caching, permission/translation fault routing and MemSingleNF-style
    Device-memory fault suppression. -/

def sflFullPred : PReg := svePtrueMask 31 8 128

def sflPageTable (normalLeaf deviceLeaf : UInt64) (instr : UInt32) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 normalLeaf
  let mem := mem.write64 0x4010 deviceLeaf
  let mem := mem.write8 0x8000 0x01
  let mem := mem.write8 0x8001 0x02
  let mem := mem.write8 0x8002 0x03
  let mem := mem.write8 0x8003 0x04
  let mem := mem.write8 0x8FFE 0x11
  let mem := mem.write8 0x8FFF 0x22
  let mem := mem.write8 0x9000 0x33
  let mem := mem.write8 0x9001 0x44
  mem.write32 0x400000 instr

def sflMmuState (instr : UInt32) (base : UInt64) (normalLeaf deviceLeaf : UInt64)
    (el : ExceptionLevel := .el1) : MachineState :=
  let pstate : PState :=
    { el := el, spSel := el == .el1, i := false }
  { cpu := { pc := 0x400000,
             regs := RegFile.zero.set (x 1) base,
             mem := sflPageTable normalLeaf deviceLeaf instr,
             sve := { vl := 128,
                      p := fun j => if j.val = 0 then sflFullPred else PReg.zero,
                      ffr := sflFullPred,
                      z := fun _ => ZReg.zero.setLane 32 0 0xDEADBEEF } }
    sys := { currentEl := el, pstate := pstate,
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             sctlrEl1 := 1, ttbr0El1 := 0x1000, mairEl1 := 0xFF00,
             vbarEl1 := 0x500000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def sflStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def sflLdff1B32 : Instr :=
  .vFp (.misc (.sveFaultLoad false false 8 32 0 (x 0) (x 1) false (x 0) 0))
def sflLdnf1B32 : Instr :=
  .vFp (.misc (.sveFaultLoad true false 8 32 0 (x 0) (x 1) false (x 0) 0))

def sflNormalLeaf : UInt64 := 0x8407  -- PA 0x8000, AF, attrIdx=1(Normal), page
def sflDeviceLeaf : UInt64 := 0x9403  -- PA 0x9000, AF, attrIdx=0(Device), page

theorem ldff1_mmu_normal_then_device_page_suppression :
    let instr := encode sflLdff1B32
    let s := sflStep (sflMmuState instr 0x1FFE sflNormalLeaf sflDeviceLeaf)
    s.sys.currentEl = .el1 ∧
    s.cpu.pc = 0x400004 ∧
    s.cpu.sve.vl = 128 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0x11 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 1 = 0x22 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 2 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 3 = 0 ∧
    s.cpu.sve.ffr.getBit 7 = true ∧
    s.cpu.sve.ffr.getBit 8 = false ∧
    s.cpu.sve.ffr.getBit 15 = false ∧
    s.tlb.entries.length = 2 := by
  native_decide

theorem ldff1_mmu_first_device_access_then_suppresses :
    let instr := encode sflLdff1B32
    let s := sflStep (sflMmuState instr 0x2000 sflNormalLeaf sflDeviceLeaf)
    s.cpu.pc = 0x400004 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0x33 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 1 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 2 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 3 = 0 ∧
    s.cpu.sve.ffr.getBit 3 = true ∧
    s.cpu.sve.ffr.getBit 4 = false ∧
    s.cpu.sve.ffr.getBit 15 = false ∧
    s.tlb.entries.length = 1 := by
  native_decide

theorem ldnf1_mmu_device_suppresses_all_lanes :
    let instr := encode sflLdnf1B32
    let s := sflStep (sflMmuState instr 0x2000 sflNormalLeaf sflDeviceLeaf)
    s.cpu.pc = 0x400004 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 1 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 2 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 3 = 0 ∧
    s.cpu.sve.ffr.getBit 0 = false ∧
    s.cpu.sve.ffr.getBit 7 = false ∧
    s.cpu.sve.ffr.getBit 8 = false ∧
    s.cpu.sve.ffr.getBit 15 = false ∧
    s.tlb.entries.length = 1 := by
  native_decide

theorem ldnf1_mmu_normal_all_lanes_loaded :
    let instr := encode sflLdnf1B32
    let s := sflStep (sflMmuState instr 0x1000 sflNormalLeaf 0)
    s.cpu.pc = 0x400004 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 1 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 1 = 2 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 2 = 3 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 3 = 4 ∧
    s.cpu.sve.ffr.getBit 0 = true ∧
    s.cpu.sve.ffr.getBit 15 = true ∧
    s.tlb.entries.length = 1 := by
  native_decide

theorem ldff1_mmu_translation_fault_suppressed_after_first :
    let instr := encode sflLdff1B32
    let s := sflStep (sflMmuState instr 0x1FFE sflNormalLeaf 0)
    s.cpu.pc = 0x400004 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0x11 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 1 = 0x22 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 2 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 3 = 0 ∧
    s.cpu.sve.ffr.getBit 7 = true ∧
    s.cpu.sve.ffr.getBit 8 = false ∧
    s.cpu.sve.ffr.getBit 15 = false ∧
    s.tlb.entries.length = 1 := by
  native_decide

theorem ldnf1_mmu_translation_fault_suppresses_all :
    let instr := encode sflLdnf1B32
    let s := sflStep (sflMmuState instr 0x2000 sflNormalLeaf 0)
    s.cpu.pc = 0x400004 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 15 = 0 ∧
    s.cpu.sve.ffr.getBit 0 = false ∧
    s.cpu.sve.ffr.getBit 127 = false ∧
    s.tlb.entries.length = 0 := by
  native_decide

theorem ldff1_mmu_first_active_translation_fault_aborts :
    let instr := encode sflLdff1B32
    let s := sflStep (sflMmuState instr 0x3000 sflNormalLeaf sflDeviceLeaf)
    s.sys.currentEl = .el1 ∧
    s.cpu.pc = 0x500200 ∧
    s.sys.elrEl1 = 0x400000 ∧
    s.sys.farEl1 = 0x3000 ∧
    s.sys.esrEl1 = dataAbortEsrInvalidDescriptor ∧
    s.sys.pstate.i = true ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0xDEADBEEF ∧
    s.tlb.entries.length = 0 := by
  native_decide

theorem ldff1_mmu_el0_permission_fault_aborts :
    let instr := encode sflLdff1B32
    -- Kernel-only leaf (AP=00) accessed from EL0 -> permission fault.
    let s := sflStep (sflMmuState instr 0x1000 0x8403 0 .el0)
    s.sys.currentEl = .el1 ∧
    s.cpu.pc = 0x500400 ∧
    s.sys.elrEl1 = 0x400000 ∧
    s.sys.farEl1 = 0x1000 ∧
    s.sys.esrEl1 = dataAbortEsrPermission ∧
    s.sys.pstate.i = true ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0xDEADBEEF := by
  native_decide
