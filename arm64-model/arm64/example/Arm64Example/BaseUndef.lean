-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Permanently undefined UDF #imm16 and debug-state-only DCPS1/2/3 #imm16
    and DRPS: encodings, decode/encode round trips, invalid-encoding
    rejection, and UNDEFINED exception routing in non-debug state at
    EL0/EL1/EL2/EL3 (including EL0 with HCR_EL2.TGE). -/

def udfInstr (imm16 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.udf imm16))))

def dcpsInstr (level imm16 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.dcps level imm16))))

def drpsInstr : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt .drps)))

theorem base_undef_encodings :
    encode (udfInstr 0) = 0 ∧
    decode? 0 = some (udfInstr 0) ∧
    encode (udfInstr 0x1234) = 0x00001234 ∧
    decode? 0x00001234 = some (udfInstr 0x1234) ∧
    encode (udfInstr 0xFFFF) = 0x0000FFFF ∧
    decode? 0x0000FFFF = some (udfInstr 0xFFFF) ∧
    encode (udfInstr 0x10000) = 0 ∧
    encode (dcpsInstr 1 0) = 0xD4A00001 ∧
    decode? 0xD4A00001 = some (dcpsInstr 1 0) ∧
    encode (dcpsInstr 1 0x1234) = 0xD4A24681 ∧
    decode? 0xD4A24681 = some (dcpsInstr 1 0x1234) ∧
    encode (dcpsInstr 2 0) = 0xD4A00002 ∧
    decode? 0xD4A00002 = some (dcpsInstr 2 0) ∧
    encode (dcpsInstr 2 0xABCD) = 0xD4B579A2 ∧
    decode? 0xD4B579A2 = some (dcpsInstr 2 0xABCD) ∧
    encode (dcpsInstr 3 0xFFFF) = 0xD4BFFFE3 ∧
    decode? 0xD4BFFFE3 = some (dcpsInstr 3 0xFFFF) ∧
    encode (dcpsInstr 0 0) = 0 ∧
    encode (dcpsInstr 4 0) = 0 ∧
    encode (dcpsInstr 1 0x10000) = 0 ∧
    decode? 0xD4A00000 = none ∧
    encode drpsInstr = 0xD6BF03E0 ∧
    decode? 0xD6BF03E0 = some drpsInstr ∧
    decode? 0xD6BF03E1 = none := by
  decide +kernel

def undefState (el : ExceptionLevel) (instr : Instr) (hcr : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def undefRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem base_undef_undefined_exception_routing :
    let udf0 := undefRun (undefState .el0 (udfInstr 0x1234))
    let udf1 := undefRun (undefState .el1 (udfInstr 0x1234))
    let udf2 := undefRun (undefState .el2 (udfInstr 0x1234))
    let udf3 := undefRun (undefState .el3 (udfInstr 0x1234))
    let udf0Tge := undefRun
      (undefState .el0 (udfInstr 0x1234) hcrTgeBit)
    let dcps1El0 := undefRun (undefState .el0 (dcpsInstr 1 0x1234))
    let dcps1El1 := undefRun (undefState .el1 (dcpsInstr 1 0x1234))
    let dcps2El2 := undefRun (undefState .el2 (dcpsInstr 2 0xABCD))
    let dcps3El3 := undefRun (undefState .el3 (dcpsInstr 3 0xFFFF))
    let drpsEl0 := undefRun (undefState .el0 drpsInstr)
    let drpsEl1 := undefRun (undefState .el1 drpsInstr)
    udf0.sys.currentEl = .el1 ∧ udf0.cpu.pc = 0x400400 ∧
    udf0.sys.esrEl1 = esrForUndefinedInstruction ∧
    udf0.sys.elrEl1 = 0x2000 ∧
    udf1.sys.currentEl = .el1 ∧ udf1.cpu.pc = 0x400200 ∧
    udf1.sys.esrEl1 = esrForUndefinedInstruction ∧
    udf1.sys.elrEl1 = 0x2000 ∧
    udf2.sys.currentEl = .el2 ∧ udf2.cpu.pc = 0x800200 ∧
    udf2.sys.esrEl2 = esrForUndefinedInstruction ∧
    udf2.sys.elrEl2 = 0x2000 ∧
    udf3.sys.currentEl = .el3 ∧ udf3.cpu.pc = 0x600200 ∧
    udf3.sys.esrEl3 = esrForUndefinedInstruction ∧
    udf3.sys.elrEl3 = 0x2000 ∧
    udf0Tge.sys.currentEl = .el2 ∧ udf0Tge.cpu.pc = 0x800400 ∧
    udf0Tge.sys.esrEl2 = esrForUndefinedInstruction ∧
    udf0Tge.sys.elrEl2 = 0x2000 ∧
    dcps1El0.sys.currentEl = .el1 ∧ dcps1El0.cpu.pc = 0x400400 ∧
    dcps1El0.sys.esrEl1 = esrForUndefinedInstruction ∧
    dcps1El1.sys.currentEl = .el1 ∧ dcps1El1.cpu.pc = 0x400200 ∧
    dcps1El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    dcps2El2.sys.currentEl = .el2 ∧ dcps2El2.cpu.pc = 0x800200 ∧
    dcps2El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    dcps3El3.sys.currentEl = .el3 ∧ dcps3El3.cpu.pc = 0x600200 ∧
    dcps3El3.sys.esrEl3 = esrForUndefinedInstruction ∧
    drpsEl0.sys.currentEl = .el1 ∧ drpsEl0.cpu.pc = 0x400400 ∧
    drpsEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    drpsEl1.sys.currentEl = .el1 ∧ drpsEl1.cpu.pc = 0x400200 ∧
    drpsEl1.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide
