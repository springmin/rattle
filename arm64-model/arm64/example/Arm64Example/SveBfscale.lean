-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 BFSCALE BFloat16 exponent adjustment. -/

def bfZFrom (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => bfZFrom bits (i + 1) vs (acc.setLane bits i v)

def bfZLanes (bits : Nat) (vals : List UInt64) : ZReg :=
  bfZFrom bits 0 vals ZReg.zero

theorem sve_bfscale_encodes :
    encode (.vFp (.misc (.sveBfscale 0 (x 0) (x 1)))) = 0x65098020 ∧
    encode (.vFp (.misc (.sveBfscale 3 (x 5) (x 7)))) = 0x65098CE5 ∧
    encode (.vFp (.misc (.sveBfscale 7 (x 31) (x 30)))) = 0x65099FDF ∧
    encode (.vFp (.misc (.sveFscale .h8 0 (x 0) (x 1)))) = 0x65498020 := by
  decide +kernel

theorem sve_bfscale_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfscale 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveBfscale 0 (x 0) (x 1)))) ∧
    decode? (encode (.vFp (.misc (.sveBfscale 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveBfscale 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveBfscale 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveBfscale 7 (x 31) (x 30)))) ∧
    decode? (encode (.vFp (.misc (.sveFscale .h8 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveFscale .h8 0 (x 0) (x 1)))) ∧
    decode? (encode (.vFp (.misc (.sveFscale .s4 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFscale .s4 3 (x 5) (x 7)))) := by
  decide +kernel

theorem bfscale_normal_and_overflow :
    bfscaleLane 0x3F80 1 = 0x4000 ∧
    bfscaleLane 0x4040 0xFFFF = 0x3FC0 ∧
    bfscaleLane 0xC040 0xFFFE = 0xBF40 ∧
    bfscaleLane 0x0080 127 = 0x4000 ∧
    bfscaleLane 0x7F7F 1 = 0x7F80 ∧
    bfscaleLane 0xFF7F 1 = 0xFF80 ∧
    bfscaleLane 0xBF80 0x8000 = 0x8000 := by
  decide +kernel

theorem bfscale_special_values :
    bfscaleLane 0x0000 5 = 0x0000 ∧
    bfscaleLane 0x8000 5 = 0x8000 ∧
    bfscaleLane 0x7F80 0xFFFB = 0x7F80 ∧
    bfscaleLane 0xFF80 5 = 0xFF80 ∧
    bfscaleLane 0x7FC0 1 = 0x7FC0 ∧
    bfscaleLane 0x7F81 1 = 0x7FC1 ∧
    bfscaleLane 0xFF81 1 = 0xFFC1 ∧
    bfscaleLane 0x8000 0x7FFF = 0x8000 := by
  decide +kernel

theorem bfscale_subnormal_ties :
    bfscaleLane 0x007F 0xFFFF = 0x0040 ∧
    bfscaleLane 0x007E 0xFFFF = 0x003F ∧
    bfscaleLane 0x0001 0xFFFF = 0x0000 ∧
    bfscaleLane 0x3F80 0xFF7A = 0x0000 ∧
    bfscaleLane 0x4020 0xFF7B = 0x0002 ∧
    bfscaleLane 0x4060 0xFF7B = 0x0004 ∧
    bfscaleLane 0xBF80 0xFF6A = 0x8000 := by
  decide +kernel

theorem bfscale_subnormal_normalize :
    bfscaleLane 0x007F 1 = 0x00FE ∧
    bfscaleLane 0x0064 0xFFFF = 0x0032 ∧
    bfscaleLane 0x0001 133 = 0x3F80 ∧
    bfscaleLane 0x0002 132 = 0x3F80 ∧
    bfscaleLane 0x0040 1 = 0x0080 ∧
    bfscaleLane 0x0010 0xFFFF = 0x0008 := by
  decide +kernel

def bfScaleZdn : ZReg := bfZLanes 16 [0x3F80, 0xC040, 0x007F, 0x7F81]
def bfScaleZm : ZReg := bfZLanes 16 [0x0001, 0xFFFE, 0x0001, 0x0001]

theorem sve_bfscale_vector_merge :
    let full := svePtrueMask 31 16 128
    let part := svePtrueMask 3 16 128
    let r := sveBfscaleZ 128 full bfScaleZdn bfScaleZm
    let rp := sveBfscaleZ 128 part bfScaleZdn bfScaleZm
    r.getLane 16 0 = 0x4000 ∧ r.getLane 16 1 = 0xBF40 ∧
    r.getLane 16 2 = 0x00FE ∧ r.getLane 16 3 = 0x7FC1 ∧
    rp.getLane 16 0 = 0x4000 ∧ rp.getLane 16 1 = 0xBF40 ∧
    rp.getLane 16 2 = 0x00FE ∧ rp.getLane 16 3 = 0x7F81 := by
  native_decide

def bfScaleExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 3 16 128 else PReg.zero,
             z := fun j =>
               if j = (x 0) then bfScaleZdn
               else if j = (x 1) then bfScaleZm
               else ZReg.zero } }

theorem sve_bfscale_exec_step :
    let s := match exec bfScaleExecState (.vFp (.misc (.sveBfscale 0 (x 0) (x 1)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 16 0 = 0x4000 ∧
    (s.sve.getZ (x 0)).getLane 16 1 = 0xBF40 ∧
    (s.sve.getZ (x 0)).getLane 16 2 = 0x00FE ∧
    (s.sve.getZ (x 0)).getLane 16 3 = 0x7F81 := by
  native_decide
