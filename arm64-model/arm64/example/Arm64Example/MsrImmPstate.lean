-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MSR (immediate) DAIFSet/DAIFClr/SPSel: encodings, EL0 UMA/trap rules,
    and PSTATE updates including SPSR/DAIF synchronization. -/

abbrev msrPstateImm (field : PstateImmField) (imm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.msrPstateImm field imm)))

theorem msr_imm_pstate_encodings :
    encode (msrPstateImm .daifset 1) = 0xD50341DF ∧
    encode (msrPstateImm .daifset 15) = 0xD5034FDF ∧
    encode (msrPstateImm .daifclr 5) = 0xD50345FF ∧
    encode (msrPstateImm .spsel 0) = 0xD50040BF ∧
    encode (msrPstateImm .spsel 1) = 0xD50041BF ∧
    encode (msrPstateImm .spsel 15) = 0xD5004FBF ∧
    decode? 0xD50341DF = some (msrPstateImm .daifset 1) ∧
    decode? 0xD5034FDF = some (msrPstateImm .daifset 15) ∧
    decode? 0xD50345FF = some (msrPstateImm .daifclr 5) ∧
    decode? 0xD50040BF = some (msrPstateImm .spsel 0) ∧
    decode? 0xD50041BF = some (msrPstateImm .spsel 1) ∧
    decode? 0xD5004FBF = some (msrPstateImm .spsel 15) ∧
    sctlrUmaBit = (1 : UInt64) <<< 9 ∧
    esrForDaifImmTrap false 0 = 0x620793E0 ∧
    esrForDaifImmTrap false 3 = 0x620793E6 ∧
    esrForDaifImmTrap true 5 = 0x6207D3EA := by
  decide +kernel

def msrImmState (el : ExceptionLevel) (w : UInt32)
    (sctlr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el,
             pstate := { el := el, d := true, a := false, i := false, f := true },
             sctlrEl1 := sctlr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def msrImmRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem msr_imm_pstate_execution :
    let setIF := msrImmRun (msrImmState .el1 (encode (msrPstateImm .daifset 3)))
    let clrF := msrImmRun (msrImmState .el1
      (encode (msrPstateImm .daifclr 1)))
    let sp1 := msrImmRun (msrImmState .el1 (encode (msrPstateImm .spsel 1)))
    let sp0 := msrImmRun (msrImmState .el1 (encode (msrPstateImm .spsel 0)))
    let el0Uma := msrImmRun (msrImmState .el0
      (encode (msrPstateImm .daifset 3)) (sctlr := sctlrUmaBit))
    setIF.sys.pstate.i = true ∧ setIF.sys.pstate.f = true ∧
    setIF.sys.pstate.d = true ∧ setIF.sys.pstate.a = false ∧
    setIF.cpu.pc = 0x2004 ∧
    clrF.sys.pstate.d = true ∧ clrF.sys.pstate.a = false ∧
    clrF.sys.pstate.i = false ∧ clrF.sys.pstate.f = false ∧
    sp1.sys.pstate.spSel = true ∧ sp1.cpu.spSel = true ∧
    readSysReg sp1 .spsel = 1 ∧ readSysReg sp1 .daif = 0x240 ∧
    sp0.sys.pstate.spSel = false ∧ sp0.cpu.spSel = false ∧
    el0Uma.sys.currentEl = .el0 ∧ el0Uma.sys.pstate.i = true ∧
    el0Uma.sys.pstate.f = true ∧ el0Uma.cpu.pc = 0x2004 := by
  native_decide

def msrTrapState (el : ExceptionLevel) (sctlr hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := { el := el },
             sctlrEl1 := sctlr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem msr_imm_pstate_access_traps :
    let el0 := msrTrapState .el0 0 0
    let el0Uma := msrTrapState .el0 sctlrUmaBit 0
    let el0Tge := msrTrapState .el0 0 hcrTgeBit
    let el0UmaTge := msrTrapState .el0 sctlrUmaBit hcrTgeBit
    let el1 := msrTrapState .el1 0 0
    accessTrapOfMisc? el0 (.smeZtOp (.msrPstateImm .daifset 3)) =
      some { kind := .systemRegisterTrap 0x620793E6, target := .el1 } ∧
    accessTrapOfMisc? el0 (.smeZtOp (.msrPstateImm .daifclr 5)) =
      some { kind := .systemRegisterTrap 0x6207D3EA, target := .el1 } ∧
    accessTrapOfMisc? el0 (.smeZtOp (.msrPstateImm .spsel 1)) =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? el0Uma (.smeZtOp (.msrPstateImm .daifset 3)) = none ∧
    accessTrapOfMisc? el0Uma (.smeZtOp (.msrPstateImm .daifclr 5)) = none ∧
    accessTrapOfMisc? el0Uma (.smeZtOp (.msrPstateImm .spsel 1)) =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? el0Tge (.smeZtOp (.msrPstateImm .daifset 3)) =
      some { kind := .systemRegisterTrap 0x620793E6, target := .el2 } ∧
    accessTrapOfMisc? el0Tge (.smeZtOp (.msrPstateImm .spsel 1)) =
      some { kind := .undefinedInstruction, target := .el2 } ∧
    accessTrapOfMisc? el0UmaTge (.smeZtOp (.msrPstateImm .daifset 3)) = none ∧
    accessTrapOfMisc? el1 (.smeZtOp (.msrPstateImm .daifset 3)) = none ∧
    accessTrapOfMisc? el1 (.smeZtOp (.msrPstateImm .spsel 1)) = none := by
  native_decide
