-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Exact non-IEEE BFloat16 behavior for SVE2 BFDOT and BFMMLA. -/

theorem bf16_round_odd_and_flush :
    bfMulH 0x3F80 0x3F80 = 0x3F800000 ∧
    bfMulH 0x3980 0x3980 = 0x33800000 ∧
    bfAdd32 0x3F800000 0x33800000 = 0x3F800001 ∧
    bfAdd32 0x3F800000 0x3F800000 = 0x40000000 ∧
    bfMulH 0x0001 0x7F7F = 0x00000000 ∧
    bfMulH 0x1F80 0x1F80 = 0x00000000 ∧
    bfAdd32 0x00000001 0x00000000 = 0x00000000 ∧
    bfMulH 0x7F80 0x3F80 = 0x7F800000 ∧
    bfMulH 0x7F80 0x0000 = 0x7FC00000 ∧
    bfAdd32 0x7F800000 0xFF800000 = 0x7FC00000 := by
  native_decide

theorem bfdot_round_odd_and_flush :
    bfDotAdd 0x00000000 0x3F80 0x3980 0x3F80 0x3980 = 0x3F800001 ∧
    bfDotAdd 0x00000000 0x0001 0x7F7F 0x7F7F 0x0001 = 0x00000000 ∧
    bfDotAdd 0x00000000 0x1F80 0x0000 0x1F80 0x0000 = 0x00000000 ∧
    bfDotAdd 0x00000001 0x0000 0x0000 0x0000 0x0000 = 0x00000000 ∧
    bfDotAdd 0x3F800000 0x3F80 0x3F80 0x3F80 0x3F80 = 0x40400000 := by
  native_decide

def bfExZl (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => bfExZl bits (i + 1) vs (acc.setLane bits i v)

def bfExZ (bits : Nat) (vs : List UInt64) : ZReg := bfExZl bits 0 vs ZReg.zero

theorem sve_bfdot_exact_vector :
    let z1 := bfExZ 16 [0x3F80,0x3980, 0x0001,0x7F7F, 0x1F80,0x0000, 0x3F80,0x3F80]
    let z2 := bfExZ 16 [0x3F80,0x3980, 0x7F7F,0x0001, 0x1F80,0x0000, 0x3F80,0x3F80]
    let acc := bfExZ 32 [0x00000000,0x00000000,0x00000000,0x3F800000]
    let r := sveBfDotZ 128 acc z1 z2
    r.getLane 32 0 = 0x3F800001 ∧
    r.getLane 32 1 = 0x00000000 ∧
    r.getLane 32 2 = 0x00000000 ∧
    r.getLane 32 3 = 0x40400000 := by
  native_decide

theorem sve_bfmmla_exact_vectors :
    let roundN := bfExZ 16 [0x3F80,0x3980,0,0, 0x3F80,0x3980,0,0]
    let zeroAcc := bfExZ 32 [0,0,0,0]
    let r := sveBfMmlaZ 128 zeroAcc roundN roundN
    let flushN := bfExZ 16 [0x1F80,0,0,0, 0x1F80,0,0,0]
    let f := sveBfMmlaZ 128 zeroAcc flushN flushN
    r.getLane 32 0 = 0x3F800001 ∧
    r.getLane 32 1 = 0x3F800001 ∧
    r.getLane 32 2 = 0x3F800001 ∧
    r.getLane 32 3 = 0x3F800001 ∧
    f.getLane 32 0 = 0 ∧ f.getLane 32 1 = 0 ∧
    f.getLane 32 2 = 0 ∧ f.getLane 32 3 = 0 := by
  native_decide

def bfExExecState : State :=
  { pc := 0x2000
    sve := { vl := 128, p := fun _ => PReg.zero,
             z := fun j =>
               if j = (x 0) then bfExZ 32 [0,0,0,0x3F800000]
               else if j = (x 2) then
                 bfExZ 16 [0x3F80,0x3980, 0x0001,0x7F7F, 0x1F80,0x0000, 0x3F80,0x3F80]
               else if j = (x 3) then
                 bfExZ 16 [0x3F80,0x3980, 0x7F7F,0x0001, 0x1F80,0x0000, 0x3F80,0x3F80]
               else ZReg.zero } }

theorem sve_bfdot_exec :
    let s := match exec bfExExecState (.vFp (.misc (.sveBfDot .vectors (x 0) (x 2) (x 3)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x3F800001 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x00000000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x00000000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0x40400000 := by
  native_decide
