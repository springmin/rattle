-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MTE pointer subtraction: SUBP, SUBPS and the CMPP alias with
    56-bit address sign extension, SP source operands, XZR destination
    discard, NZCV flag updates, and encode/decode round trips. -/

def mteSubpInstr (setFlags : Bool) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteSubp setFlags rd rn rm)))

def mteSubpEncodingSamples : List (Instr × UInt32) :=
  [ (mteSubpInstr false (x 0) (x 1) (x 2), 0x9AC20020)
  , (mteSubpInstr false (x 0) (x 31) (x 31), 0x9ADF03E0)
  , (mteSubpInstr true (x 0) (x 1) (x 2), 0xBAC20020)
  , (mteSubpInstr true (x 31) (x 1) (x 2), 0xBAC2003F)
  , (mteSubpInstr true (x 3) (x 5) (x 7), 0xBAC700A3)
  ]

theorem mte_subp_encodings :
    mteSubpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (mteSubpInstr false (x 0) (x 1) (x 2)) = 0x9AC20020 ∧
    encode (mteSubpInstr true (x 31) (x 1) (x 2)) = 0xBAC2003F ∧
    decode? 0xBAC2003F =
      some (mteSubpInstr true (x 31) (x 1) (x 2)) := by
  decide +kernel

def mteSubpRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem mte_subp_exec :
    let s0 : State :=
      ({ pc := 0x2000,
         flags := { n := false, z := false, c := false, v := false } } : State)
        |>.setReg (x 1) 0x0A80000000001234
        |>.setReg (x 2) 0x0700000000000010
    let rSubp := mteSubpRun s0 (mteSubpInstr false (x 0) (x 1) (x 2))
    let rSubps := mteSubpRun s0 (mteSubpInstr true (x 0) (x 1) (x 2))
    let sBHigh : State :=
      ({ pc := 0x2000,
         flags := { n := false, z := false, c := true, v := false } } : State)
        |>.setReg (x 1) 0x0000000000000100
        |>.setReg (x 2) 0x0A80000000000000
    let rBHigh := mteSubpRun sBHigh (mteSubpInstr true (x 3) (x 1) (x 2))
    let sSame : State :=
      ({ pc := 0x2000 } : State)
        |>.setReg (x 1) 0x0A80000000000000
        |>.setReg (x 2) 0x0A80000000000000
    let rSame := mteSubpRun sSame (mteSubpInstr true (x 0) (x 1) (x 2))
    let sSp : State :=
      ({ pc := 0x2000, sp := 0x0000000000002222,
         flags := { n := true, z := true, c := false, v := true } } : State)
        |>.setReg (x 1) 0x0B00000000000000
        |>.setReg (x 2) 0x0900000000000010
    let rCmp := mteSubpRun sSp (mteSubpInstr true (x 31) (x 1) (x 2))
    let sSpSrc : State :=
      ({ pc := 0x2000, sp := 0x0000000000001000 } : State)
        |>.setReg (x 7) 0x0000000000000020
    let rSpSrc := mteSubpRun sSpSrc (mteSubpInstr false (x 4) (x 31) (x 7))
    rSubp.pc = 0x2004 ∧
    rSubp.getReg (x 0) false = 0xFF80000000001224 ∧
    rSubp.getReg (x 2) false = 0x0700000000000010 ∧
    rSubp.flags.n = false ∧ rSubp.flags.z = false ∧
    rSubp.flags.c = false ∧ rSubp.flags.v = false ∧
    rSubps.getReg (x 0) false = 0xFF80000000001224 ∧
    rSubps.flags.n = true ∧ rSubps.flags.z = false ∧
    rSubps.flags.c = true ∧ rSubps.flags.v = false ∧
    rBHigh.getReg (x 3) false = 0x0080000000000100 ∧
    rBHigh.flags.n = false ∧ rBHigh.flags.z = false ∧
    rBHigh.flags.c = false ∧ rBHigh.flags.v = false ∧
    rSame.getReg (x 0) false = 0 ∧
    rSame.flags.n = false ∧ rSame.flags.z = true ∧
    rSame.flags.c = true ∧ rSame.flags.v = false ∧
    rCmp.getReg (x 31) false = 0 ∧
    rCmp.sp = 0x0000000000002222 ∧
    rCmp.flags.n = true ∧ rCmp.flags.z = false ∧
    rCmp.flags.c = false ∧ rCmp.flags.v = false ∧
    rSpSrc.getReg (x 4) false = 0x0000000000000FE0 ∧
    rSpSrc.sp = 0x0000000000001000 := by
  native_decide
