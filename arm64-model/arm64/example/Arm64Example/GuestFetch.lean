-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Guest instruction fetch translation and Instruction Abort routing:
    stage-1 and stage-2 execute-permission walks, translated instruction word
    override and post-step clearing, stage-2 AF writeback on fetch, stage-1
    same-EL/lower-EL Instruction Aborts (EC 0x21/0x20, IFSC preservation and
    invalid-descriptor faults), stage-2 Instruction Aborts trapping to EL2, and
    the default-off compatibility switch preserving legacy physical fetch. -/

def guestFetchStage2Tables400000 (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32010 0x33003
  mem.write64 0x33000 leaf

def guestFetchStage2Tables600000 (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32018 0x33003
  mem.write64 0x33000 leaf

def guestFetchStage1Map400000 (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x11003
  let mem := mem.write64 0x11000 0x12003
  let mem := mem.write64 0x12010 0x13003
  mem.write64 0x13000 leaf

/-- Combined stage-1 mapping VA 0x400000 -> IPA 0x600000 and stage-2 mapping
    IPA 0x600000 -> PA 0x900000, with translated guest code at PA 0x900000. -/
def guestFetchCombinedMem (s1leaf s2leaf : UInt64) : Memory :=
  let mem := guestFetchStage1Map400000 s1leaf
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32018 0x33003
  let mem := mem.write64 0x33000 s2leaf
  let mem := mem.write32 0x900000 (encode (.movz (x 1) 0x1234 0))
  mem.write32 0x900004 (encode (.movz (x 2) 0x5678 0))

def guestFetchCombinedVirt (s1leaf s2leaf vtcr : UInt64)
    (currentEl : ExceptionLevel := .el1) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
                 mem := guestFetchCombinedMem s1leaf s2leaf }
        sys := { currentEl := currentEl
                 pstate := { el := currentEl, spSel := currentEl != .el0, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 1, ttbr0El1 := 0x1000 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcr, inGuest := true }
    vgic := {}
    vtimer := {}
    guestFetchTranslate := true }

def guestFetchStep (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

theorem guest_fetch_bytes_and_esr_constants :
    instructionAbortEsrBase = 0x80000000 ∧
    instructionAbortEsrSameElBase = 0x84000000 ∧
    instructionAbortEsrInvalidDescriptor = 0x80000004 ∧
    instructionAbortEsrPermission = 0x8000000F ∧
    instructionAbortEsr .invalidDescriptor = 0x80000004 ∧
    instructionAbortEsr .permission = 0x8000000F ∧
    instructionAbortEsrSameEl .permission = 0x8400000F ∧
    ({ host := {} } : VirtMachineState).guestFetchTranslate = false ∧
    ({ host := {} } : VirtMachineState).stage2Active = false := by
  decide +kernel

theorem guest_fetch_translated_stage1_stage2_executes :
    let v0 := guestFetchCombinedVirt 0x600403 0x900003 vtcrEl2HaBit
    let v1 := guestFetchStep v0
    let v2 := guestFetchStep v1
    v1.host.sys.currentEl = .el1 ∧
    v1.el2.inGuest = true ∧
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.cpu.getReg (x 1) = 0x1234 ∧
    v1.host.cpu.getReg (x 2) = 0 ∧
    v1.host.cpu.fetchedInstr = none ∧
    v1.host.cpu.mem.read64 0x33000 = 0x900403 ∧
    v1.host.cpu.mem.read64 0x30000 = 0x31003 ∧
    v2.host.cpu.pc = 0x400008 ∧
    v2.host.cpu.getReg (x 1) = 0x1234 ∧
    v2.host.cpu.getReg (x 2) = 0x5678 ∧
    v2.host.cpu.fetchedInstr = none ∧
    v2.el2.inGuest = true := by
  native_decide

theorem guest_fetch_stage1_only_executes :
    let s1 := guestFetchStage1Map400000 0x900403
    let mem := (s1.write32 0x900000 (encode (.movz (x 3) 0x4321 0))).write32
      0x900004 (encode .nop)
    let v0 : VirtMachineState :=
      { host :=
          { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem }
            sys := { currentEl := .el1
                     pstate := { el := .el1, spSel := true, i := true }
                     vbarEl1 := 0x500000, vbarEl2 := 0x800000
                     sctlrEl1 := 1, ttbr0El1 := 0x1000 } }
        el2 := { hcrEl2 := 0, vbarEl2 := 0x800000, vttbrEl2 := 0, inGuest := true }
        guestFetchTranslate := true }
    let v1 := guestFetchStep v0
    let v2 := guestFetchStep v1
    v0.stage2Active = false ∧
    v1.host.cpu.getReg (x 3) = 0x4321 ∧
    v1.host.cpu.pc = 0x400004 ∧
    v2.host.cpu.pc = 0x400008 ∧
    v2.host.cpu.fetchedInstr = none ∧
    v2.el2.inGuest := by
  native_decide

theorem guest_fetch_stage1_instruction_abort_el1_lower :
    let vtcr := vtcrEl2HaBit
    let pxn : UInt64 := (1 : UInt64) <<< 53
    let uxn : UInt64 := (1 : UInt64) <<< 54
    let vEl1 := guestFetchStep
      (guestFetchCombinedVirt (0x600403 ||| pxn) 0x900003 vtcr .el1)
    let vEl0 := guestFetchStep
      (guestFetchCombinedVirt (0x600403 ||| uxn) 0x900003 vtcr .el0)
    vEl1.host.sys.currentEl = .el1 ∧
    vEl1.host.cpu.pc = 0x500200 ∧
    vEl1.host.sys.elrEl1 = 0x400000 ∧
    vEl1.host.sys.farEl1 = 0x400000 ∧
    vEl1.host.sys.esrEl1 = 0x8400000F ∧
    vEl1.el2.inGuest = true ∧
    vEl1.host.cpu.getReg (x 1) = 0 ∧
    vEl0.host.sys.currentEl = .el1 ∧
    vEl0.host.cpu.pc = 0x500400 ∧
    vEl0.host.sys.elrEl1 = 0x400000 ∧
    vEl0.host.sys.farEl1 = 0x400000 ∧
    vEl0.host.sys.esrEl1 = 0x8000000F ∧
    vEl0.el2.inGuest = true := by
  native_decide

theorem guest_fetch_stage1_invalid_descriptor_abort :
    let v0 := guestFetchCombinedVirt 0 0x900003 vtcrEl2HaBit
    let v1 := guestFetchStep v0
    v1.host.sys.currentEl = .el1 ∧
    v1.host.cpu.pc = 0x500200 ∧
    v1.host.sys.elrEl1 = 0x400000 ∧
    v1.host.sys.farEl1 = 0x400000 ∧
    v1.host.sys.esrEl1 = 0x84000004 ∧
    v1.el2.inGuest = true := by
  native_decide

theorem guest_fetch_stage2_instruction_abort_traps_el2 :
    let pxn : UInt64 := (1 : UInt64) <<< 53
    let memPxn := guestFetchStage2Tables400000 (0x900403 ||| pxn)
    let mk (mem : Memory) : VirtMachineState :=
      { host :=
          { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem }
            sys := { currentEl := .el1
                     pstate := { el := .el1, spSel := true, i := true }
                     vbarEl1 := 0x500000, vbarEl2 := 0x800000 } }
        el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
                 vtcrEl2 := 0, inGuest := true }
        guestFetchTranslate := true }
    let vEl1 := guestFetchStep (mk memPxn)
    let vUnmapped := guestFetchStep (mk (guestFetchStage2Tables400000 0))
    vEl1.host.sys.currentEl = .el2 ∧
    vEl1.host.cpu.pc = 0x800400 ∧
    vEl1.el2.inGuest = false ∧
    vEl1.el2.elrEl2 = 0x400000 ∧
    vEl1.el2.farEl2 = 0x400000 ∧
    vEl1.el2.esrEl2 = 0x8000000F ∧
    vEl1.host.sys.esrEl2 = 0x8000000F ∧
    vEl1.host.cpu.getReg (x 1) = 0 ∧
    vUnmapped.host.sys.currentEl = .el2 ∧
    vUnmapped.host.cpu.pc = 0x800400 ∧
    vUnmapped.el2.inGuest = false ∧
    vUnmapped.el2.elrEl2 = 0x400000 ∧
    vUnmapped.el2.farEl2 = 0x400000 ∧
    vUnmapped.el2.esrEl2 = 0x80000004 := by
  native_decide

theorem guest_fetch_stage2_af_update_on_execute :
    let v0 := guestFetchCombinedVirt 0x600403 0x900003 vtcrEl2HaBit
    let r := v0.fetchGuestInstruction
    let okCheck : Bool :=
      match r with
      | .ok v1 w =>
          w == encode (.movz (x 1) 0x1234 0) &&
            v1.host.cpu.fetchedInstr == some w &&
            v1.host.cpu.mem.read64 0x33000 == 0x900403 &&
            v1.host.cpu.pc == 0x400000
      | .fault _ => false
    okCheck := by
  native_decide

theorem guest_fetch_legacy_switch_preserves_physical_fetch :
    let mem := (guestFetchCombinedMem 0x600403 0x900003).write32
      0x400000 (encode (.movz (x 1) 0xAAAA 0))
    let v0 :=
      { guestFetchCombinedVirt 0x600403 0x900003 vtcrEl2HaBit with
          host := { (guestFetchCombinedVirt 0x600403 0x900003 vtcrEl2HaBit).host with
            cpu := { (guestFetchCombinedVirt 0x600403 0x900003 vtcrEl2HaBit).host.cpu with
              mem := mem } }
          guestFetchTranslate := false }
    let v1 := guestFetchStep v0
    v1.host.sys.currentEl = .el1 ∧
    v1.el2.inGuest = true ∧
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.cpu.getReg (x 1) = 0xAAAA ∧
    v1.host.cpu.fetchedInstr = none ∧
    v1.host.cpu.mem.read64 0x33000 = 0x900003 := by
  native_decide
