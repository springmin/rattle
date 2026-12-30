-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! LDRA/LDRAB load with pointer authentication: encoding, APDA/APDB
    base-pointer authentication with zero modifier, signed scaled offset,
    optional writeback, and load result. -/

def ldraInstr (keyB wb : Bool) (rt rn : Reg) (raw10 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivMem true 64 false true true keyB wb rt rn raw10)))

def ldraEncodingSamples : List (Instr × UInt32) :=
  [ (ldraInstr false false (x 0) (x 1) 0, 0xF8200420)
  , (ldraInstr false false (x 0) (x 1) 1, 0xF8201420)
  , (ldraInstr false false (x 0) (x 1) 0x3FF, 0xF87FF420)
  , (ldraInstr false true (x 0) (x 1) 1, 0xF8201C20)
  , (ldraInstr true false (x 0) (x 1) 0, 0xF8A00420)
  , (ldraInstr true false (x 0) (x 1) 0x3FE, 0xF8FFE420)
  , (ldraInstr true true (x 0) (x 1) 1, 0xF8A01C20)
  , (ldraInstr false false (x 2) (x 3) 32, 0xF8220462)
  , (ldraInstr false false (x 2) (x 3) 0x3E0, 0xF87E0462)
  , (ldraInstr false true (x 2) (x 3) 0x3E0, 0xF87E0C62)
  ]

theorem ldra_encodings :
    ldraEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def ldraPauthState : PauthState :=
  { apdaLo := 0x1111222233334444, apdaHi := 0xAAAABBBBCCCCDDDD
    apdbLo := 0x2222333344445555, apdbHi := 0xBBBBCCCCDDDDEEEE
    enDA := true, enDB := true }

def ldraMem : Memory :=
  let m0 := Memory.zero.write64 0x5000 0xCAFEBABE00000001
  let m1 := m0.write64 0x5008 0xCAFEBABE00000002
  let m2 := m1.write64 0x4F00 0xCAFEBABE00000003
  let m3 := m2.write64 0x5010 0xCAFEBABE00000004
  m3.write64 0x5018 0xCAFEBABE00000005

def ldraBaseState : State :=
  { pc := 0x2000, sp := 0x7FFF_F000
    pauth := ldraPauthState, mem := ldraMem }

def ldraRun (st : State) (i : Instr) : State :=
  match exec st i with
  | .running s' => s'
  | _ => {}

theorem ldra_ldrab_execution :
    let p := ldraPauthState
    let base : UInt64 := 0x5000
    let signedA := p.execPauth .pacda base 0 0
    let signedB := p.execPauth .pacdb base 0 0
    let sA := ldraBaseState.setReg (x 1) signedA true
    let sB := ldraBaseState.setReg (x 1) signedB true
    let rOff := ldraRun sA (ldraInstr false false (x 0) (x 1) 1)
    let rWb := ldraRun sA (ldraInstr false true (x 0) (x 1) 1)
    let rB := ldraRun sB (ldraInstr true false (x 0) (x 1) 2)
    let rNeg := ldraRun sA (ldraInstr false false (x 0) (x 1) 0x3E0)
    let rNegWb := ldraRun sA
      (ldraInstr false true (x 0) (x 1) 0x3E0)
    rOff.pc = 0x2004 ∧
    rOff.getReg (x 0) = 0xCAFEBABE00000002 ∧
    rOff.getReg (x 1) = signedA ∧
    rWb.getReg (x 0) = 0xCAFEBABE00000002 ∧
    rWb.getReg (x 1) = 0x5008 ∧
    rB.getReg (x 0) = 0xCAFEBABE00000004 ∧
    rNeg.getReg (x 0) = 0xCAFEBABE00000003 ∧
    rNegWb.getReg (x 0) = 0xCAFEBABE00000003 ∧
    rNegWb.getReg (x 1) = 0x4F00 := by
  native_decide
