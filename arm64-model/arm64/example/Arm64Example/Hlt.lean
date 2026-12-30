-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HLT #imm16 decode/encode and architectural behavior: with halting debug
    disabled HLT is UNDEFINED (raised to the current EL / TGE target), while
    BRK still raises the debug software-breakpoint exception. -/

abbrev hltInstr (imm16 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.brk ((0x10000 : UInt32) ||| imm16))))

theorem hlt_encodings :
    encode (hltInstr 0) = 0xD4400000 ∧
    encode (hltInstr 0x1234) = 0xD4424680 ∧
    encode (hltInstr 0xFFFF) = 0xD45FFFE0 ∧
    decode? 0xD4400000 = some (hltInstr 0) ∧
    decode? 0xD4424680 = some (hltInstr 0x1234) ∧
    decode? 0xD45FFFE0 = some (hltInstr 0xFFFF) ∧
    decode? 0xD4224680 = some (.vFp (.misc (.smeZtOp (.brk 0x1234)))) ∧
    encode (.vFp (.misc (.smeZtOp (.brk 0x1234)))) = 0xD4224680 := by
  decide +kernel

def hltMachine (el : ExceptionLevel) (spSel : Bool := true)
    (hcr : UInt64 := 0) (mdscr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 (encode (hltInstr 0x1234))).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := spSel },
             hcrEl2 := hcr, mdscrEl1 := mdscr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def hltRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hlt_disabled_is_undefined :
    let el1 := hltRun (hltMachine .el1)
    let el1Dbg := hltRun (hltMachine .el1 (mdscr := dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let el0 := hltRun (hltMachine .el0 (spSel := false))
    let el0Tge := hltRun (hltMachine .el0 (spSel := false) (hcr := hcrTgeBit))
    let el2 := hltRun (hltMachine .el2)
    el1.sys.currentEl = .el1 ∧ el1.cpu.pc = 0x400200 ∧
    el1.sys.elrEl1 = 0x2000 ∧
    el1.sys.esrEl1 = esrForUndefinedInstruction ∧
    el1Dbg.sys.currentEl = .el1 ∧ el1Dbg.cpu.pc = 0x400200 ∧
    el1Dbg.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0.sys.currentEl = .el1 ∧ el0.cpu.pc = 0x400400 ∧
    el0.sys.elrEl1 = 0x2000 ∧
    el0.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0Tge.sys.currentEl = .el2 ∧ el0Tge.cpu.pc = 0x800400 ∧
    el0Tge.sys.elrEl2 = 0x2000 ∧
    el0Tge.sys.esrEl2 = esrForUndefinedInstruction ∧
    el2.sys.currentEl = .el2 ∧ el2.cpu.pc = 0x800200 ∧
    el2.sys.elrEl2 = 0x2000 ∧
    el2.sys.esrEl2 = esrForUndefinedInstruction := by
  native_decide

theorem hlt_pure_step_faults :
    (match step { pc := 0x2000,
                  mem := Memory.zero.write32 0x2000 (encode (hltInstr 0x1234)) } with
     | .fault _ => true
     | _ => false) = true := by
  native_decide
