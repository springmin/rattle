-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD BF16 instructions: BFDOT (vector and indexed element),
    BFMMLA 2x2 matrix multiply-accumulate, scalar BFCVT and vector
    BFCVTN/BFCVTN2 narrowing conversions. -/

def advBfDot (indexed q : Bool) (index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vBfDot indexed q index vd vn vm)))

def advBfMmla (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vBfMmla vd vn vm)))

def advBfCvtScalar (hd sn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vBfCvtScalar hd sn)))

def advBfCvtN (isN2 : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vBfCvtN isN2 vd vn)))

def bfEncodingSamples : List (Instr × UInt32) :=
  [ (advBfDot false false 0 (x 0) (x 1) (x 2), 0x2E42FC20)
  , (advBfDot false true 0 (x 0) (x 1) (x 2), 0x6E42FC20)
  , (advBfDot true false 0 (x 0) (x 1) (x 2), 0x0F42F020)
  , (advBfDot true false 3 (x 0) (x 1) (x 2), 0x0F62F820)
  , (advBfDot true true 0 (x 0) (x 1) (x 2), 0x4F42F020)
  , (advBfDot true true 3 (x 0) (x 1) (x 2), 0x4F62F820)
  , (advBfMmla (x 0) (x 1) (x 2), 0x6E42EC20)
  , (advBfCvtScalar (x 0) (x 1), 0x1E634020)
  , (advBfCvtN false (x 0) (x 1), 0x0EA16820)
  , (advBfCvtN true (x 0) (x 1), 0x4EA16820)
  ]

theorem adv_bf16_encodings :
    bfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advBfDot true true 4 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def bfFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def bfRun (xs : List (Nat × VReg)) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0xA000, fp := bfFp xs }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def bfWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def bfDotVn : VReg := { lo := 0x4080404040003F80, hi := 0x410040E040C040A0 }
def bfDotVm : VReg := { lo := 0x40A040C040E04100, hi := 0x3F80400040404080 }
def bfDotVd : VReg := { lo := 0x400000003F800000, hi := 0x4080000040400000 }

def bfExecCheck : Bool :=
  -- BFDOT vector 2S and 4S, indexed 2S/4S at indices 0 and 3.
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot false false 0 (x 0) (x 1) (x 2))) ==
      [0x41B80000, 0x42200000, 0, 0] &&
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot false true 0 (x 0) (x 1) (x 2))) ==
      [0x41B80000, 0x42200000, 0x42240000, 0x41D00000] &&
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot true false 0 (x 0) (x 1) (x 2))) ==
      [0x41B80000, 0x42580000, 0, 0] &&
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot true false 3 (x 0) (x 1) (x 2))) ==
      [0x40A00000, 0x41400000, 0, 0] &&
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot true true 0 (x 0) (x 1) (x 2))) ==
      [0x41B80000, 0x42580000, 0x42AA0000, 0x42E80000] &&
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfDot true true 3 (x 0) (x 1) (x 2))) ==
      [0x40A00000, 0x41400000, 0x41980000, 0x41D00000] &&
  -- BFMMLA 2x2 matrix multiply-accumulate.
  bfWords (bfRun [(0, bfDotVd), (1, bfDotVn), (2, bfDotVm)]
    (advBfMmla (x 0) (x 1) (x 2))) ==
      [0x42740000, 0x41B00000, 0x43270000, 0x42800000] &&
  -- BFCVT scalar clears upper bits and applies BF16 rounding.
  (bfRun [(0, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 }), (1, { lo := 0x3F808000, hi := 0 })]
    (advBfCvtScalar (x 0) (x 1))).lo == 0x3F80 &&
  (bfRun [(0, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 }), (1, { lo := 0x3F818000, hi := 0 })]
    (advBfCvtScalar (x 0) (x 1))).lo == 0x3F82 &&
  (bfRun [(0, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 }), (1, { lo := 0x7FC00001, hi := 0 })]
    (advBfCvtScalar (x 0) (x 1))).lo == 0x7FC0 &&
  (bfRun [(0, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 }), (1, { lo := 1, hi := 0 })]
    (advBfCvtScalar (x 0) (x 1))).lo == 0x0000 &&
  -- BFCVTN zeroes the upper half, BFCVTN2 preserves the lower half.
  bfWords (bfRun [(0, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 }),
      (1, { lo := 0x3F8180003F808000, hi := 0x000000017FC00001 })]
    (advBfCvtN false (x 0) (x 1))) ==
      [0x3F823F80, 0x00007FC0, 0, 0] &&
  (bfRun [(0, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
      (1, { lo := 0x3F8180003F808000, hi := 0x000000017FC00001 })]
    (advBfCvtN true (x 0) (x 1))).lo == 0xAAAAAAAAAAAAAAAA &&
  (bfRun [(0, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
      (1, { lo := 0x3F8180003F808000, hi := 0x000000017FC00001 })]
    (advBfCvtN true (x 0) (x 1))).hi == 0x00007FC03F823F80

theorem adv_bf16_execution : bfExecCheck = true := by
  native_decide

theorem adv_bf16_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vBfDot true true 1 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advBfMmla (x 0) (x 1) (x 2)) = true ∧
    instrNeedsFa64 (advBfCvtScalar (x 0) (x 1)) = true := by
  native_decide
