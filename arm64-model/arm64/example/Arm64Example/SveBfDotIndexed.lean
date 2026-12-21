-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 indexed BFDOT BFloat16 dot product. -/

theorem sve_bfdot_indexed_encodes :
    encode (.vFp (.misc (.sveBfDot (.indexed 0) (x 0) (x 1) (x 2)))) = 0x64624020 ∧
    encode (.vFp (.misc (.sveBfDot (.indexed 1) (x 0) (x 1) (x 2)))) = 0x646A4020 ∧
    encode (.vFp (.misc (.sveBfDot (.indexed 2) (x 0) (x 1) (x 2)))) = 0x64724020 ∧
    encode (.vFp (.misc (.sveBfDot (.indexed 3) (x 0) (x 1) (x 2)))) = 0x647A4020 ∧
    encode (.vFp (.misc (.sveBfDot (.indexed 2) (x 5) (x 7) (x 3)))) = 0x647340E5 ∧
    encode (.vFp (.misc (.sveBfDot .vectors (x 0) (x 1) (x 2)))) = 0x64628020 := by
  decide +kernel

theorem sve_bfdot_indexed_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfDot (.indexed 0) (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveBfDot (.indexed 0) (x 0) (x 1) (x 2)))) ∧
    decode? (encode (.vFp (.misc (.sveBfDot (.indexed 1) (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveBfDot (.indexed 1) (x 0) (x 1) (x 2)))) ∧
    decode? (encode (.vFp (.misc (.sveBfDot (.indexed 2) (x 5) (x 7) (x 3))))) =
      some (.vFp (.misc (.sveBfDot (.indexed 2) (x 5) (x 7) (x 3)))) ∧
    decode? (encode (.vFp (.misc (.sveBfDot (.indexed 3) (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveBfDot (.indexed 3) (x 0) (x 1) (x 2)))) ∧
    decode? (encode (.vFp (.misc (.sveBfDot .vectors (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveBfDot .vectors (x 0) (x 1) (x 2)))) := by
  decide +kernel

def bfIdxZl (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => bfIdxZl bits (i + 1) vs (acc.setLane bits i v)

def bfIdxZ (bits : Nat) (vs : List UInt64) : ZReg := bfIdxZl bits 0 vs ZReg.zero

theorem sve_bfdot_indexed_semantics :
    let z1 := bfIdxZ 16 [0x3F80,0x4000, 0x4040,0xBF80, 0x3F00,0x3FC0, 0x4000,0xBF00]
    let z2 := bfIdxZ 16 [0x4000,0x4040, 0x4080,0xBF80, 0x3F00,0x3FC0, 0x4020,0xBF00]
    let acc := bfIdxZ 32 [0x3F800000,0x40000000,0x40400000,0x40800000]
    let r0 := sveBfDotIndexedZ 0 128 acc z1 z2
    let r1 := sveBfDotIndexedZ 1 128 acc z1 z2
    let r2 := sveBfDotIndexedZ 2 128 acc z1 z2
    let r3 := sveBfDotIndexedZ 3 128 acc z1 z2
    r0.getLane 32 0 = 0x41100000 ∧
    r0.getLane 32 1 = 0x40A00000 ∧
    r0.getLane 32 2 = 0x41080000 ∧
    r0.getLane 32 3 = 0x40D00000 ∧
    r1.getLane 32 0 = 0x40400000 ∧
    r1.getLane 32 1 = 0x41700000 ∧
    r1.getLane 32 2 = 0x40600000 ∧
    r1.getLane 32 3 = 0x41480000 ∧
    r2.getLane 32 0 = 0x40900000 ∧
    r2.getLane 32 1 = 0x40000000 ∧
    r2.getLane 32 2 = 0x40B00000 ∧
    r2.getLane 32 3 = 0x40880000 ∧
    r3.getLane 32 0 = 0x40200000 ∧
    r3.getLane 32 1 = 0x41200000 ∧
    r3.getLane 32 2 = 0x40600000 ∧
    r3.getLane 32 3 = 0x41140000 := by
  native_decide

theorem sve_bfdot_indexed_vl256_segments :
    let z1 := bfIdxZ 16 [0x3F80,0x4000, 0x4040,0xBF80, 0x3F00,0x3FC0, 0x4000,0xBF00,
                         0xBF80,0x3F00, 0x3FC0,0x4000, 0xC000,0x3F80, 0x3E80,0x4080]
    let z2 := bfIdxZ 16 [0x4000,0x4040, 0x4080,0xBF80, 0x3F00,0x3FC0, 0x4020,0xBF00,
                         0x3F80,0xBF80, 0x4040,0x4000, 0xBF00,0x4080, 0x3F80,0xC000]
    let acc := bfIdxZ 32 [0,0,0,0, 0,0,0,0]
    let r := sveBfDotIndexedZ 1 256 acc z1 z2
    r.getLane 32 0 = 0x40000000 ∧
    r.getLane 32 4 = 0xC0000000 ∧
    r.getLane 32 7 = 0x410C0000 := by
  native_decide

def bfIdxExecState : State :=
  { pc := 0x2000
    sve := { vl := 128, p := fun _ => PReg.zero,
             z := fun j =>
               if j = (x 0) then bfIdxZ 32 [0x3F800000,0x40000000,0x40400000,0x40800000]
               else if j = (x 1) then
                 bfIdxZ 16 [0x3F80,0x4000, 0x4040,0xBF80, 0x3F00,0x3FC0, 0x4000,0xBF00]
               else if j = (x 2) then
                 bfIdxZ 16 [0x4000,0x4040, 0x4080,0xBF80, 0x3F00,0x3FC0, 0x4020,0xBF00]
               else ZReg.zero } }

theorem sve_bfdot_indexed_exec :
    let s := match exec bfIdxExecState (.vFp (.misc (.sveBfDot (.indexed 1) (x 0) (x 1) (x 2)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x41700000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x40600000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0x41480000 := by
  native_decide
