-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FLOGB floating-point base-2 logarithm exponent instruction. -/

theorem sve_flogb_encodes :
    encode (.vFp (.misc (.sveFlogb .h8 0 (x 0) (x 1)))) = 0x651AA020 ∧
    encode (.vFp (.misc (.sveFlogb .s4 0 (x 0) (x 1)))) = 0x651CA020 ∧
    encode (.vFp (.misc (.sveFlogb .d2 0 (x 0) (x 1)))) = 0x651EA020 ∧
    encode (.vFp (.misc (.sveFlogb .h8 3 (x 5) (x 7)))) = 0x651AACE5 ∧
    encode (.vFp (.misc (.sveFlogb .s4 3 (x 5) (x 7)))) = 0x651CACE5 ∧
    encode (.vFp (.misc (.sveFlogb .d2 3 (x 5) (x 7)))) = 0x651EACE5 ∧
    encode (.vFp (.misc (.sveFlogb .h8 7 (x 31) (x 30)))) = 0x651ABFDF ∧
    encode (.vFp (.misc (.sveFlogb .s4 7 (x 31) (x 30)))) = 0x651CBFDF ∧
    encode (.vFp (.misc (.sveFlogb .d2 7 (x 31) (x 30)))) = 0x651EBFDF := by
  decide +kernel

theorem sve_flogb_roundtrip :
    decode? (encode (.vFp (.misc (.sveFlogb .h8 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFlogb .h8 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFlogb .s4 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFlogb .s4 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFlogb .d2 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveFlogb .d2 7 (x 31) (x 30)))) := by
  decide +kernel

theorem flogb_lane_h_semantics :
    flogbLane 16 0x3C00 = 0x0000 ∧
    flogbLane 16 0x4000 = 0x3C00 ∧
    flogbLane 16 0x3800 = 0xBC00 ∧
    flogbLane 16 0xBC00 = 0x0000 ∧
    flogbLane 16 0x0001 = 0xCE00 ∧
    flogbLane 16 0x03FF = 0xCB80 ∧
    flogbLane 16 0x0400 = 0xCB00 ∧
    flogbLane 16 0x0000 = 0xFC00 ∧
    flogbLane 16 0x8000 = 0xFC00 ∧
    flogbLane 16 0x7C00 = 0x7C00 ∧
    flogbLane 16 0xFC00 = 0x7C00 ∧
    flogbLane 16 0x7E00 = 0x7E00 := by
  native_decide

theorem flogb_lane_s_semantics :
    flogbLane 32 0x3F800000 = 0x00000000 ∧
    flogbLane 32 0x40000000 = 0x3F800000 ∧
    flogbLane 32 0x3F000000 = 0xBF800000 ∧
    flogbLane 32 0x40400000 = 0x3F800000 ∧
    flogbLane 32 0xBF800000 = 0x00000000 ∧
    flogbLane 32 0x00000001 = 0xC3150000 ∧
    flogbLane 32 0x007FFFFF = 0xC2FE0000 ∧
    flogbLane 32 0x00800000 = 0xC2FC0000 ∧
    flogbLane 32 0x00000000 = 0xFF800000 ∧
    flogbLane 32 0x80000000 = 0xFF800000 ∧
    flogbLane 32 0x7F800000 = 0x7F800000 ∧
    flogbLane 32 0xFF800000 = 0x7F800000 ∧
    flogbLane 32 0x7FC00000 = 0x7FC00000 := by
  native_decide

theorem flogb_lane_d_semantics :
    flogbLane 64 0x3FF0000000000000 = 0x0000000000000000 ∧
    flogbLane 64 0x4000000000000000 = 0x3FF0000000000000 ∧
    flogbLane 64 0x3FE0000000000000 = 0xBFF0000000000000 ∧
    flogbLane 64 0x0010000000000000 = 0xC08FF00000000000 ∧
    flogbLane 64 0x000FFFFFFFFFFFFF = 0xC08FF80000000000 ∧
    flogbLane 64 0x0000000000000001 = 0xC090C80000000000 ∧
    flogbLane 64 0x0000000000000000 = 0xFFF0000000000000 ∧
    flogbLane 64 0x8000000000000000 = 0xFFF0000000000000 ∧
    flogbLane 64 0x7FF0000000000000 = 0x7FF0000000000000 ∧
    flogbLane 64 0xFFF0000000000000 = 0x7FF0000000000000 ∧
    flogbLane 64 0x7FF8000000000000 = 0x7FF8000000000000 := by
  native_decide

def flogbSrcS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40000000)
    |>.setLane 32 2 0x00800000).setLane 32 3 0x00000001

def flogbDstS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x11111111).setLane 32 1 0x22222222)
    |>.setLane 32 2 0x33333333).setLane 32 3 0x44444444

theorem sve_flogb_vector_semantics :
    let r := sveFlogbZ 32 128 (svePtrueMask 31 8 128) flogbDstS flogbSrcS
    let rp := sveFlogbZ 32 128 (svePtrueMask 2 32 128) flogbDstS flogbSrcS
    r.getLane 32 0 = 0x00000000 ∧
    r.getLane 32 1 = 0x3F800000 ∧
    r.getLane 32 2 = 0xC2FC0000 ∧
    r.getLane 32 3 = 0xC3150000 ∧
    rp.getLane 32 0 = 0x00000000 ∧
    rp.getLane 32 1 = 0x3F800000 ∧
    rp.getLane 32 2 = 0x33333333 ∧
    rp.getLane 32 3 = 0x44444444 := by
  native_decide

def flogbExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 31 8 128 else PReg.zero,
             z := fun j =>
               if j = (x 1) then flogbSrcS
               else if j = (x 0) then flogbDstS
               else ZReg.zero } }

theorem sve_flogb_exec_step :
    let s := match exec flogbExecState (.vFp (.misc (.sveFlogb .s4 0 (x 0) (x 1)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x00000000 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x3F800000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0xC2FC0000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xC3150000 := by
  native_decide
