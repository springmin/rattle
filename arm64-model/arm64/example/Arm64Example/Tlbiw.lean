-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TLBIW stage-2 dirty-state TLBI VMALLWS2E1/IS/OS:
    encodings, EL2/EL3 execution, stage-2 dirty-bit clearing, EL1 UNDEFINED,
    and guest-TLB propagation in the virtual machine model. -/

abbrev tlbiwInstr (op2 : UInt32) : Instr :=
  .vFp (.misc (.tlbiOp op2 false (x 31)))

theorem tlbiw_encodings :
    encode (tlbiwInstr 0x500) = 0xD50C865F ∧
    encode (tlbiwInstr 0x501) = 0xD50C825F ∧
    encode (tlbiwInstr 0x502) = 0xD50C855F ∧
    decode? 0xD50C865F = some (tlbiwInstr 0x500) ∧
    decode? 0xD50C825F = some (.vFp (.misc (.tlbiOp 0x501 true (x 31)))) ∧
    decode? 0xD50C855F = some (tlbiwInstr 0x502) ∧
    decode? 0xD50C865E = none := by
  decide +kernel

def tlbiwTlb : TlbState :=
  let t1 := ({ } : TlbState).insertStage2 0x1000 0x8000 0x483 true false
  let t2 := t1.insertStage2 0x2000 0x9000 0x483 false false
  let t3 := t2.insertStage2 0x3000 0xA000 0x403 false true
  t3.insert 0x4000 0xB000 0x80

theorem tlbiw_clear_stage2_dirty_state :
    let t := tlbiwTlb.clearStage2Dirty
    (t.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    (t.lookup 0x2000).map (fun e => e.attrs) = some 0x483 ∧
    (t.lookup 0x3000).map (fun e => e.attrs) = some 0x483 ∧
    (t.lookup 0x4000).map (fun e => e.attrs) = some 0x80 ∧
    t.entries.length = 4 := by
  native_decide

def tlbiwProgram (op2 : UInt32) : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (tlbiwInstr op2))
  mem.write32 0x2004 (encode .nop)

def tlbiwState (el : ExceptionLevel) (op2 : UInt32)
    (tlb : TlbState := tlbiwTlb) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := tlbiwProgram op2 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbiwRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem tlbiw_el2_el3_execution :
    let el2 := tlbiwRun (tlbiwState .el2 0x500)
    let is := tlbiwRun (tlbiwState .el2 0x501)
    let os := tlbiwRun (tlbiwState .el3 0x502)
    el2.sys.currentEl = .el2 ∧ el2.cpu.pc = 0x2004 ∧
    (el2.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    (el2.tlb.lookup 0x2000).map (fun e => e.attrs) = some 0x483 ∧
    (el2.tlb.lookup 0x3000).map (fun e => e.attrs) = some 0x483 ∧
    (el2.tlb.lookup 0x4000).map (fun e => e.attrs) = some 0x80 ∧
    is.cpu.pc = 0x2004 ∧
    (is.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    os.sys.currentEl = .el3 ∧ os.cpu.pc = 0x2004 ∧
    (os.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 := by
  native_decide

theorem tlbiw_el1_undefined_even_with_ttlb :
    let r := tlbiwRun (tlbiwState .el1 0x500 (hcr := hcrTtlbBit))
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400000 ∧
    r.sys.esrEl1 = esrForUndefinedInstruction ∧
    (r.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x483 ∧
    r.tlb.entries.length = 4 := by
  native_decide

def tlbiwVirtTlb : TlbState :=
  let t1 := ({ } : TlbState).insertStage2 0x1000 0x8000 0x483 true false
  t1.insertStage2 0x2000 0x9000 0x403 false true

def tlbiwVirtState : VirtMachineState :=
  { host := { cpu := { pc := 0x2000, mem := tlbiwProgram 0x500 }
              sys := { currentEl := .el2, pstate := { el := .el2 } } }
    el2 := { hcrEl2 := 1, vttbrEl2 := 0x1000, inGuest := false }
    vstlb := tlbiwVirtTlb }

def tlbiwVirtRun (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

theorem tlbiw_clears_guest_stage2_tlb_dirty_state :
    let r := tlbiwVirtRun tlbiwVirtState
    r.host.cpu.pc = 0x2004 ∧
    (r.vstlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    (r.vstlb.lookup 0x2000).map (fun e => e.attrs) = some 0x483 ∧
    r.vstlb.entries.length = 2 := by
  native_decide
