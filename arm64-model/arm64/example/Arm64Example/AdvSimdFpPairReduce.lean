-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD floating-point pairwise operations (FADDP/FMAXP/FMINP/FMAXNMP/
    FMINNMP) for FP16/FP32/FP64 and across-lane FMAXV/FMINV/FMAXNMV/FMINNMV
    reductions for FP16/FP32. -/

def advFpPair (op : VecFpBinKind) (size : VecSize) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpPair op size vd vn vm)))

def advFpAddp (size : VecSize) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.faddp size vd vn vm))

def advFpReduce (kind : VReduceKind) (size : VecSize) (rd rn : Reg) : Instr :=
  .vFp (.misc (.reduce kind size rd rn))

def fpPairEncodingSamples : List (Instr × UInt32) :=
  [ (advFpAddp .h4 (x 0) (x 1) (x 2), 0x2E421420)
  , (advFpAddp .h8 (x 0) (x 1) (x 2), 0x6E421420)
  , (advFpPair .fmax .h4 (x 0) (x 1) (x 2), 0x2E423420)
  , (advFpPair .fmax .h8 (x 0) (x 1) (x 2), 0x6E423420)
  , (advFpPair .fmin .h4 (x 0) (x 1) (x 2), 0x2EC23420)
  , (advFpPair .fmin .h8 (x 0) (x 1) (x 2), 0x6EC23420)
  , (advFpPair .fmaxnm .h4 (x 0) (x 1) (x 2), 0x2E420420)
  , (advFpPair .fmaxnm .h8 (x 0) (x 1) (x 2), 0x6E420420)
  , (advFpPair .fminnm .h4 (x 0) (x 1) (x 2), 0x2EC20420)
  , (advFpPair .fminnm .h8 (x 0) (x 1) (x 2), 0x6EC20420)
  , (advFpPair .fmax .s2 (x 0) (x 1) (x 2), 0x2E22F420)
  , (advFpPair .fmax .s4 (x 0) (x 1) (x 2), 0x6E22F420)
  , (advFpPair .fmin .s2 (x 0) (x 1) (x 2), 0x2EA2F420)
  , (advFpPair .fmin .s4 (x 0) (x 1) (x 2), 0x6EA2F420)
  , (advFpPair .fmaxnm .s2 (x 0) (x 1) (x 2), 0x2E22C420)
  , (advFpPair .fmaxnm .s4 (x 0) (x 1) (x 2), 0x6E22C420)
  , (advFpPair .fminnm .s2 (x 0) (x 1) (x 2), 0x2EA2C420)
  , (advFpPair .fminnm .s4 (x 0) (x 1) (x 2), 0x6EA2C420)
  , (advFpPair .fmax .d2 (x 0) (x 1) (x 2), 0x6E62F420)
  , (advFpPair .fmin .d2 (x 0) (x 1) (x 2), 0x6EE2F420)
  , (advFpPair .fmaxnm .d2 (x 0) (x 1) (x 2), 0x6E62C420)
  , (advFpPair .fminnm .d2 (x 0) (x 1) (x 2), 0x6EE2C420)
  , (advFpReduce .fmaxv .h4 (x 0) (x 1), 0x0E30F820)
  , (advFpReduce .fmaxv .h8 (x 0) (x 1), 0x4E30F820)
  , (advFpReduce .fminv .h4 (x 0) (x 1), 0x0EB0F820)
  , (advFpReduce .fminv .h8 (x 0) (x 1), 0x4EB0F820)
  , (advFpReduce .fmaxnmv .h4 (x 0) (x 1), 0x0E30C820)
  , (advFpReduce .fmaxnmv .h8 (x 0) (x 1), 0x4E30C820)
  , (advFpReduce .fminnmv .h4 (x 0) (x 1), 0x0EB0C820)
  , (advFpReduce .fminnmv .h8 (x 0) (x 1), 0x4EB0C820)
  , (advFpReduce .fmaxv .s4 (x 0) (x 1), 0x6E30F820)
  , (advFpReduce .fminv .s4 (x 0) (x 1), 0x6EB0F820)
  , (advFpReduce .fmaxnmv .s4 (x 0) (x 1), 0x6E30C820)
  , (advFpReduce .fminnmv .s4 (x 0) (x 1), 0x6EB0C820)
  ]

theorem adv_fp_pair_reduce_encodings :
    fpPairEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_fp_pair_invalid_decoding :
    decode? 0x0EE2F420 = none ∧ decode? 0x0E62F420 = none := by
  native_decide

def pairEstFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def pairRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fpPairState : FpState :=
  pairEstFp [
    (1, { lo := 0x3800BC0040003C00, hi := 0x42003400C0004400 }),
    (2, { lo := 0xFC007C0080000000, hi := 0x40000000BC003C00 }),
    (3, { lo := 0x420040003C007E00, hi := 0x4600450044007C01 }),
    (4, { lo := 0x4400420040003C00, hi := 0x4800470046004500 }),
    (5, { lo := 0xC00000003F800000, hi := 0x408000003F000000 }),
    (6, { lo := 0x8000000000000000, hi := 0xFF8000007F800000 }),
    (7, { lo := 0x3F8000007FC00000, hi := 0x7F80000140000000 }),
    (8, { lo := 0x40A0000040400000, hi := 0x41300000C0E00000 }),
    (9, { lo := 0x3FF0000000000000, hi := 0xC000000000000000 }),
    (10, { lo := 0x0000000000000000, hi := 0x8000000000000000 }),
    (11, { lo := 0x7FF8000000000000, hi := 0x3FF0000000000000 }),
    (12, { lo := 0x7FF0000000000000, hi := 0xFFF0000000000000 })
  ]

theorem adv_fp_pair_execution :
    let p1 := pairRun fpPairState (advFpPair .fmax .h4 (x 20) (x 1) (x 2))
    let p2 := pairRun fpPairState (advFpPair .fmax .h8 (x 21) (x 1) (x 2))
    let p3 := pairRun fpPairState (advFpPair .fmin .h4 (x 22) (x 1) (x 2))
    let p4 := pairRun fpPairState (advFpPair .fmaxnm .h4 (x 23) (x 3) (x 4))
    let p5 := pairRun fpPairState (advFpPair .fminnm .h4 (x 24) (x 1) (x 2))
    let p6 := pairRun fpPairState (advFpAddp .h4 (x 25) (x 1) (x 2))
    let p7 := pairRun fpPairState (advFpPair .fmax .s2 (x 26) (x 5) (x 6))
    let p8 := pairRun fpPairState (advFpPair .fmax .s4 (x 27) (x 5) (x 6))
    let p9 := pairRun fpPairState (advFpPair .fmax .s4 (x 28) (x 7) (x 8))
    let p10 := pairRun fpPairState (advFpPair .fmaxnm .s4 (x 29) (x 7) (x 8))
    let p11 := pairRun fpPairState (advFpPair .fmax .d2 (x 30) (x 10) (x 11))
    let p12 := pairRun fpPairState (advFpPair .fmax .d2 (x 31) (x 11) (x 12))
    let p13 := pairRun fpPairState (advFpPair .fmaxnm .d2 (x 0) (x 11) (x 12))
    p1.getV (x 20) = { lo := 0x7C00000038004000, hi := 0 } ∧
    p2.getV (x 21) = { lo := 0x4200440038004000, hi := 0x40003C007C000000 } ∧
    p3.getV (x 22) = { lo := 0xFC008000BC003C00, hi := 0 } ∧
    p4.getV (x 23) = { lo := 0x4400400042003C00, hi := 0 } ∧
    p5.getV (x 24) = { lo := 0xFC008000BC003C00, hi := 0 } ∧
    p6.getV (x 25) = { lo := 0x7E000000B8004200, hi := 0 } ∧
    p7.getV (x 26) = { lo := 0x000000003F800000, hi := 0 } ∧
    p8.getV (x 27) = { lo := 0x408000003F800000, hi := 0x7F80000000000000 } ∧
    p9.getV (x 28) = { lo := 0x7FC000017FC00000, hi := 0x4130000040A00000 } ∧
    p10.getV (x 29) = { lo := 0x7FC000013F800000, hi := 0x4130000040A00000 } ∧
    p11.getV (x 30) = { lo := 0, hi := 0x7FF8000000000000 } ∧
    p12.getV (x 31) = { lo := 0x7FF8000000000000, hi := 0x7FF0000000000000 } ∧
    p13.getV (x 0) = { lo := 0x3FF0000000000000, hi := 0x7FF0000000000000 } := by
  native_decide

theorem adv_fp_reduce_execution :
    let r1 := pairRun fpPairState (advFpReduce .fmaxv .h4 (x 20) (x 3))
    let r2 := pairRun fpPairState (advFpReduce .fmaxnmv .h4 (x 21) (x 3))
    let r3 := pairRun fpPairState (advFpReduce .fmaxnmv .h8 (x 22) (x 3))
    let r4 := pairRun fpPairState (advFpReduce .fmaxv .h8 (x 23) (x 3))
    let r5 := pairRun fpPairState (advFpReduce .fminv .h8 (x 24) (x 3))
    let r6 := pairRun fpPairState (advFpReduce .fminnmv .h8 (x 25) (x 3))
    let r7 := pairRun fpPairState (advFpReduce .fmaxv .s4 (x 26) (x 7))
    let r8 := pairRun fpPairState (advFpReduce .fmaxnmv .s4 (x 27) (x 7))
    let r9 := pairRun fpPairState (advFpReduce .fminv .s4 (x 28) (x 7))
    let r10 := pairRun fpPairState (advFpReduce .fminnmv .s4 (x 29) (x 7))
    r1.getV (x 20) = { lo := 0x7E00, hi := 0 } ∧
    r2.getV (x 21) = { lo := 0x4200, hi := 0 } ∧
    r3.getV (x 22) = { lo := 0x4600, hi := 0 } ∧
    r4.getV (x 23) = { lo := 0x7E00, hi := 0 } ∧
    r5.getV (x 24) = { lo := 0x7E00, hi := 0 } ∧
    r6.getV (x 25) = { lo := 0x3C00, hi := 0 } ∧
    r7.getV (x 26) = { lo := 0x7FC00000, hi := 0 } ∧
    r8.getV (x 27) = { lo := 0x3F800000, hi := 0 } ∧
    r9.getV (x 28) = { lo := 0x7FC00000, hi := 0 } ∧
    r10.getV (x 29) = { lo := 0x3F800000, hi := 0 } := by
  native_decide

theorem adv_fp_pair_fa64_access :
    miscNeedsFa64 (.smeZtOp (.vFpPair .fmax .h8 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFpPair .fminnm .d2 (x 0) (x 1) (x 2)) = true := by
  native_decide
