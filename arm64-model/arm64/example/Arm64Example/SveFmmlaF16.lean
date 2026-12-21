-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FMMLA widening FP16 to FP32. -/

theorem sve_fmmla_f16_encodes :
    encode (.vFp (.misc (.sveFmmla .f16f32 (x 0) (x 1) (x 2)))) = 0x6422E420 ∧
    encode (.vFp (.misc (.sveFmmla .f16f32 (x 3) (x 5) (x 7)))) = 0x6427E4A3 ∧
    encode (.vFp (.misc (.sveFmmla .f32 (x 0) (x 1) (x 2)))) = 0x64A2E420 ∧
    encode (.vFp (.misc (.sveFmmla .f64 (x 0) (x 1) (x 2)))) = 0x64E2E420 := by
  decide +kernel

theorem sve_fmmla_f16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmmla .f16f32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveFmmla .f16f32 (x 0) (x 1) (x 2)))) ∧
    decode? (encode (.vFp (.misc (.sveFmmla .f16f32 (x 3) (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFmmla .f16f32 (x 3) (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFmmla .f32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveFmmla .f32 (x 0) (x 1) (x 2)))) ∧
    decode? (encode (.vFp (.misc (.sveFmmla .f64 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveFmmla .f64 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem fpdot_f16_semantics :
    fpDotF16Lane 0x3C00 0x4000 0x3C00 0xC000 = 0xC0400000 ∧
    fpDotF16Lane 0x3C00 0x3C00 0x3C00 0x3C00 = 0x40000000 ∧
    fpDotF16Lane 0x3C00 0xBC00 0x3C00 0x3C00 = 0x00000000 ∧
    fpDotF16Lane 0x7C00 0x3C00 0x3C00 0x3C00 = 0x7F800000 ∧
    fpDotF16Lane 0x7C00 0x3C00 0x0000 0x3C00 = 0x7FC00000 := by
  native_decide

def fmZl (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => fmZl bits (i + 1) vs (acc.setLane bits i v)

def fmVec (bits : Nat) (vs : List UInt64) : ZReg := fmZl bits 0 vs ZReg.zero

theorem sve_fmmla_f16_semantics :
    let z1 := fmVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                        0x4500, 0x4600, 0x4700, 0x4800]
    let z2 := fmVec 16 [0x3C00, 0xC000, 0x3800, 0x3E00,
                        0xBC00, 0x3400, 0x4000, 0xB800]
    let acc := fmVec 32 [0x3F800000, 0xC0200000, 0x40500000, 0x3F000000]
    let r := sveFmmlaF16Z 128 acc z1 z2
    r.getLane 32 0 = 0x40B00000 ∧
    r.getLane 32 1 = 0x3F800000 ∧
    r.getLane 32 2 = 0x413C0000 ∧
    r.getLane 32 3 = 0x40E00000 := by
  native_decide

def fmExecState : State :=
  { pc := 0x2000
    sve := { vl := 128, p := fun _ => PReg.zero,
             z := fun j =>
               if j = (x 0) then fmVec 32 [0x3F800000, 0xC0200000, 0x40500000, 0x3F000000]
               else if j = (x 1) then
                 fmVec 16 [0x3C00, 0x4000, 0x4200, 0x4400, 0x4500, 0x4600, 0x4700, 0x4800]
               else if j = (x 2) then
                 fmVec 16 [0x3C00, 0xC000, 0x3800, 0x3E00, 0xBC00, 0x3400, 0x4000, 0xB800]
               else ZReg.zero } }

theorem sve_fmmla_f16_exec :
    let s := match exec fmExecState (.vFp (.misc (.sveFmmla .f16f32 (x 0) (x 1) (x 2)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x40B00000 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x3F800000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x413C0000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0x40E00000 := by
  native_decide
