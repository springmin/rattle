-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP16 vector arithmetic: 4H/8H FADD/FSUB/FMUL/FDIV/FMAX/FMIN/
    FMAXNM/FMINNM, FMLA/FMLS and FABS/FNEG/FSQRT. -/

def advFpHBin (size : VecSize) (op : VecFpBinKind) (rd rn rm : Reg) : Instr :=
  .vFp (.bin size op rd rn rm)

def advFpHUnary (size : VecSize) (op : VecFpUnaryKind) (rd rn : Reg) : Instr :=
  .vFp (.unary size op rd rn)

def advFpHMla (size : VecSize) (sub : Bool) (rd rn rm : Reg) : Instr :=
  .vFp (.mla size sub rd rn rm)

def fpHVectorEncodingSamples : List (Instr × UInt32) :=
  [ (advFpHBin .h4 .fadd (x 0) (x 1) (x 2), 0x0E421420)
  , (advFpHBin .h8 .fadd (x 0) (x 1) (x 2), 0x4E421420)
  , (advFpHBin .h4 .fsub (x 0) (x 1) (x 2), 0x0EC21420)
  , (advFpHBin .h8 .fsub (x 0) (x 1) (x 2), 0x4EC21420)
  , (advFpHBin .h4 .fmul (x 0) (x 1) (x 2), 0x2E421C20)
  , (advFpHBin .h8 .fmul (x 0) (x 1) (x 2), 0x6E421C20)
  , (advFpHBin .h4 .fdiv (x 0) (x 1) (x 2), 0x2E423C20)
  , (advFpHBin .h8 .fdiv (x 0) (x 1) (x 2), 0x6E423C20)
  , (advFpHBin .h4 .fmax (x 0) (x 1) (x 2), 0x0E423420)
  , (advFpHBin .h8 .fmax (x 0) (x 1) (x 2), 0x4E423420)
  , (advFpHBin .h4 .fmin (x 0) (x 1) (x 2), 0x0EC23420)
  , (advFpHBin .h8 .fmin (x 0) (x 1) (x 2), 0x4EC23420)
  , (advFpHBin .h4 .fmaxnm (x 0) (x 1) (x 2), 0x0E420420)
  , (advFpHBin .h8 .fmaxnm (x 0) (x 1) (x 2), 0x4E420420)
  , (advFpHBin .h4 .fminnm (x 0) (x 1) (x 2), 0x0EC20420)
  , (advFpHBin .h8 .fminnm (x 0) (x 1) (x 2), 0x4EC20420)
  , (advFpHMla .h4 false (x 0) (x 1) (x 2), 0x0E420C20)
  , (advFpHMla .h8 false (x 0) (x 1) (x 2), 0x4E420C20)
  , (advFpHMla .h4 true (x 0) (x 1) (x 2), 0x0EC20C20)
  , (advFpHMla .h8 true (x 0) (x 1) (x 2), 0x4EC20C20)
  , (advFpHUnary .h4 .fabs (x 0) (x 1), 0x0EF8F820)
  , (advFpHUnary .h8 .fabs (x 0) (x 1), 0x4EF8F820)
  , (advFpHUnary .h4 .fneg (x 0) (x 1), 0x2EF8F820)
  , (advFpHUnary .h8 .fneg (x 0) (x 1), 0x6EF8F820)
  , (advFpHUnary .h4 .fsqrt (x 0) (x 1), 0x2EF9F820)
  , (advFpHUnary .h8 .fsqrt (x 0) (x 1), 0x6EF9F820)
  ]

theorem adv_fp16_vector_encodings :
    fpHVectorEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fp16VecFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fp16VecRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fp16VecState : FpState :=
  fp16VecFp [
    (1, { lo := 0x80003800C0003C00, hi := 0x4200B80044003400 }),
    (2, { lo := 0x00000000BC004000, hi := 0xBC003C00FC007C00 }),
    (3, { lo := 0x80007C0B3C007E0A, hi := 0xC200400080000000 }),
    (4, { lo := 0x3E00040003FF0001, hi := 0xC50045000100BE00 })
  ]

theorem adv_fp16_vector_binary_execution :
    let p1 := fp16VecRun fp16VecState (advFpHBin .h4 .fadd (x 20) (x 1) (x 2))
    let p2 := fp16VecRun fp16VecState (advFpHBin .h8 .fadd (x 21) (x 1) (x 2))
    let p3 := fp16VecRun fp16VecState (advFpHBin .h4 .fsub (x 22) (x 1) (x 2))
    let p4 := fp16VecRun fp16VecState (advFpHBin .h8 .fmul (x 23) (x 1) (x 2))
    let p5 := fp16VecRun fp16VecState (advFpHBin .h4 .fdiv (x 24) (x 1) (x 2))
    let p6 := fp16VecRun fp16VecState (advFpHBin .h4 .fmax (x 25) (x 1) (x 2))
    let p7 := fp16VecRun fp16VecState (advFpHBin .h8 .fmin (x 26) (x 1) (x 2))
    let p8 := fp16VecRun fp16VecState
      (advFpHBin .h4 .fmaxnm (x 27) (x 2) (x 3))
    let p9 := fp16VecRun fp16VecState
      (advFpHBin .h4 .fmaxnm (x 28) (x 3) (x 4))
    let p10 := fp16VecRun fp16VecState
      (advFpHBin .h4 .fadd (x 29) (x 3) (x 4))
    p1.getV (x 20) = { lo := 0x00003800C2004200, hi := 0 } ∧
    p2.getV (x 21) = { lo := 0x00003800C2004200, hi := 0x40003800FC007C00 } ∧
    p3.getV (x 22) = { lo := 0x80003800BC00BC00, hi := 0 } ∧
    p4.getV (x 23) = { lo := 0x8000000040004000, hi := 0xC200B800FC007C00 } ∧
    p5.getV (x 24) = { lo := 0x7E007C0040003800, hi := 0 } ∧
    p6.getV (x 25) = { lo := 0x00003800BC004000, hi := 0 } ∧
    p7.getV (x 26) = { lo := 0x80000000C0003C00, hi := 0xBC00B800FC003400 } ∧
    p8.getV (x 27) = { lo := 0x00007E0B3C004000, hi := 0 } ∧
    p9.getV (x 28) = { lo := 0x3E007E0B3C000001, hi := 0 } ∧
    p10.getV (x 29) = { lo := 0x3E007E0B3C007E0A, hi := 0 } := by
  native_decide

theorem adv_fp16_vector_unary_mla_execution :
    let u1 := fp16VecRun fp16VecState (advFpHUnary .h8 .fabs (x 20) (x 1))
    let u2 := fp16VecRun fp16VecState (advFpHUnary .h4 .fneg (x 21) (x 1))
    let u3 := fp16VecRun fp16VecState (advFpHUnary .h4 .fsqrt (x 22) (x 1))
    let u4 := fp16VecRun fp16VecState (advFpHUnary .h4 .fsqrt (x 23) (x 2))
    let m1 := fp16VecRun fp16VecState
      (advFpHMla .h4 false (x 3) (x 1) (x 2))
    let m2 := fp16VecRun fp16VecState
      (advFpHMla .h8 true (x 3) (x 1) (x 2))
    u1.getV (x 20) = { lo := 0x0000380040003C00, hi := 0x4200380044003400 } ∧
    u2.getV (x 21) = { lo := 0x0000B8004000BC00, hi := 0 } ∧
    u3.getV (x 22) = { lo := 0x800039A87E003C00, hi := 0 } ∧
    u4.getV (x 23) = { lo := 0x000000007E003DA8, hi := 0 } ∧
    m1.getV (x 3) = { lo := 0x80007E0B42007E0A, hi := 0 } ∧
    m2.getV (x 3) = { lo := 0x00007E0BBC007E0A, hi := 0x000041007C00FC00 } := by
  native_decide
