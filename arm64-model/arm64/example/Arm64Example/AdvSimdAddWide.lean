-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD widening add/subtract SADDW/UADDW/SSUBW/USUBW (low and high). -/

def advAddWide (isUnsigned subtract high : Bool) (srcBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAddWide isUnsigned subtract high srcBits vd vn vm)))

def addWideEncodingSamples : List (Instr × UInt32) :=
  [ (advAddWide false false false 8 (x 0) (x 1) (x 2), 0x0E221020)
  , (advAddWide false false true 8 (x 0) (x 1) (x 2), 0x4E221020)
  , (advAddWide false false false 16 (x 0) (x 1) (x 2), 0x0E621020)
  , (advAddWide false false true 16 (x 0) (x 1) (x 2), 0x4E621020)
  , (advAddWide false false false 32 (x 0) (x 1) (x 2), 0x0EA21020)
  , (advAddWide false false true 32 (x 0) (x 1) (x 2), 0x4EA21020)
  , (advAddWide true false false 8 (x 0) (x 1) (x 2), 0x2E221020)
  , (advAddWide true false true 8 (x 0) (x 1) (x 2), 0x6E221020)
  , (advAddWide true false false 16 (x 0) (x 1) (x 2), 0x2E621020)
  , (advAddWide true false true 16 (x 0) (x 1) (x 2), 0x6E621020)
  , (advAddWide true false false 32 (x 0) (x 1) (x 2), 0x2EA21020)
  , (advAddWide true false true 32 (x 0) (x 1) (x 2), 0x6EA21020)
  , (advAddWide false true false 8 (x 0) (x 1) (x 2), 0x0E223020)
  , (advAddWide false true true 8 (x 0) (x 1) (x 2), 0x4E223020)
  , (advAddWide false true false 16 (x 0) (x 1) (x 2), 0x0E623020)
  , (advAddWide false true true 16 (x 0) (x 1) (x 2), 0x4E623020)
  , (advAddWide false true false 32 (x 0) (x 1) (x 2), 0x0EA23020)
  , (advAddWide false true true 32 (x 0) (x 1) (x 2), 0x4EA23020)
  , (advAddWide true true false 8 (x 0) (x 1) (x 2), 0x2E223020)
  , (advAddWide true true true 8 (x 0) (x 1) (x 2), 0x6E223020)
  , (advAddWide true true false 16 (x 0) (x 1) (x 2), 0x2E623020)
  , (advAddWide true true true 16 (x 0) (x 1) (x 2), 0x6E623020)
  , (advAddWide true true false 32 (x 0) (x 1) (x 2), 0x2EA23020)
  , (advAddWide true true true 32 (x 0) (x 1) (x 2), 0x6EA23020)
  ]

theorem adv_add_wide_encodings :
    addWideEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_add_wide_invalid_decoding :
    decode? 0x0EE21020 = none := by
  native_decide

def addWideFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def addWideRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def addWideState : FpState :=
  addWideFp [
    (1, { lo := 0x7FFFFFFF80000001, hi := 0x8000FFFF00010000 }),
    (2, { lo := 0xFE02810001FF7F80, hi := 0xF01055AAFF01807F })
  ]

theorem adv_add_wide_execution :
    let r1 := addWideRun addWideState (advAddWide false false false 8 (x 3) (x 1) (x 2))
    let r2 := addWideRun addWideState (advAddWide false false true 8 (x 4) (x 1) (x 2))
    let r3 := addWideRun addWideState (advAddWide true false false 8 (x 5) (x 1) (x 2))
    let r4 := addWideRun addWideState (advAddWide false true false 8 (x 6) (x 1) (x 2))
    let r5 := addWideRun addWideState (advAddWide true true true 8 (x 7) (x 1) (x 2))
    let r6 := addWideRun addWideState (advAddWide false false false 16 (x 8) (x 1) (x 2))
    let r7 := addWideRun addWideState (advAddWide false false true 16 (x 9) (x 1) (x 2))
    let r8 := addWideRun addWideState (advAddWide true false true 16 (x 10) (x 1) (x 2))
    let r9 := addWideRun addWideState (advAddWide false true true 16 (x 11) (x 1) (x 2))
    let r10 := addWideRun addWideState (advAddWide false false false 32 (x 12) (x 1) (x 2))
    let r11 := addWideRun addWideState (advAddWide true false false 32 (x 13) (x 1) (x 2))
    let r12 := addWideRun addWideState (advAddWide true true true 32 (x 14) (x 1) (x 2))
    r1.getV (x 3) = { lo := 0x8000FFFE807FFF81, hi := 0x7FFE0001FF820000 } ∧
    r2.getV (x 4) = { lo := 0x7FFE00007F800080, hi := 0x7FF0000F0056FFAA } ∧
    r3.getV (x 5) = { lo := 0x800000FE807F0081, hi := 0x80FE000100820000 } ∧
    r4.getV (x 6) = { lo := 0x7FFE00007F810081, hi := 0x8002FFFD00800000 } ∧
    r5.getV (x 7) = { lo := 0x7F00FFFE7F80FF82, hi := 0x7F10FFEFFFACFF56 } ∧
    r6.getV (x 8) = { lo := 0x800001FE80007F81, hi := 0x8000FE0100008100 } ∧
    r7.getV (x 9) = { lo := 0x7FFFFF007FFF8080, hi := 0x8000F00F000155AA } ∧
    r8.getV (x 10) = { lo := 0x8000FF0080008080, hi := 0x8001F00F000155AA } ∧
    r9.getV (x 11) = { lo := 0x800000FE80007F82, hi := 0x80010FEF0000AA56 } ∧
    r10.getV (x 12) = { lo := 0x7FFFFFFF81FF7F81, hi := 0x8000FFFEFE038100 } ∧
    r11.getV (x 13) = { lo := 0x7FFFFFFF81FF7F81, hi := 0x8000FFFFFE038100 } ∧
    r12.getV (x 14) = { lo := 0x7FFFFFFE80FE7F82, hi := 0x8000FFFE0FF0AA56 } := by
  native_decide
