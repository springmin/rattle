-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE FSCALE floating-point adjust exponent (predicated). -/

theorem sve_fscale_encodes :
    encode (.vFp (.misc (.sveFscale .h8 0 (x 0) (x 1)))) = 0x65498020 ∧
    encode (.vFp (.misc (.sveFscale .s4 0 (x 0) (x 1)))) = 0x65898020 ∧
    encode (.vFp (.misc (.sveFscale .d2 0 (x 0) (x 1)))) = 0x65C98020 ∧
    encode (.vFp (.misc (.sveFscale .h8 3 (x 5) (x 7)))) = 0x65498CE5 ∧
    encode (.vFp (.misc (.sveFscale .s4 3 (x 5) (x 7)))) = 0x65898CE5 ∧
    encode (.vFp (.misc (.sveFscale .d2 3 (x 5) (x 7)))) = 0x65C98CE5 ∧
    encode (.vFp (.misc (.sveFscale .d2 7 (x 31) (x 30)))) = 0x65C99FDF := by
  decide +kernel

theorem sve_fscale_roundtrip :
    decode? (encode (.vFp (.misc (.sveFscale .h8 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFscale .h8 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFscale .s4 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveFscale .s4 0 (x 0) (x 1)))) ∧
    decode? (encode (.vFp (.misc (.sveFscale .d2 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveFscale .d2 7 (x 31) (x 30)))) := by
  decide +kernel

theorem fscale_normal_exact :
    fscaleLane 16 0x3C00 1 = 0x4000 ∧
    fscaleLane 16 0x4200 0xFFFF = 0x3E00 ∧
    fscaleLane 32 0x3F800000 1 = 0x40000000 ∧
    fscaleLane 32 0x40400000 0xFFFFFFFF = 0x3FC00000 ∧
    fscaleLane 32 0x00800000 127 = 0x40000000 ∧
    fscaleLane 32 0x007FFFFF 1 = 0x00FFFFFE ∧
    fscaleLane 64 0x3FF0000000000000 1 = 0x4000000000000000 ∧
    fscaleLane 64 0x4008000000000000 0xFFFFFFFFFFFFFFFF = 0x3FF8000000000000 ∧
    fscaleLane 64 0x3FF8000000000000 0xFFFFFFFFFFFFFBCF = 0x0000000000000003 := by
  decide +kernel

theorem fscale_round_to_nearest_even_ties :
    fscaleLane 16 0x3C00 0xFFE7 = 0x0000 ∧
    fscaleLane 16 0x4100 0xFFE8 = 0x0002 ∧
    fscaleLane 16 0x4300 0xFFE8 = 0x0004 ∧
    fscaleLane 32 0x3F800000 0xFFFFFF6A = 0x00000000 ∧
    fscaleLane 32 0x40200000 0xFFFFFF6B = 0x00000002 ∧
    fscaleLane 32 0x40600000 0xFFFFFF6B = 0x00000004 ∧
    fscaleLane 64 0x3FF0000000000000 0xFFFFFFFFFFFFFBCD = 0x0000000000000000 ∧
    fscaleLane 64 0x4004000000000000 0xFFFFFFFFFFFFFBCE = 0x0000000000000002 ∧
    fscaleLane 64 0x400C000000000000 0xFFFFFFFFFFFFFBCE = 0x0000000000000004 := by
  decide +kernel

theorem fscale_special_and_overflow :
    fscaleLane 16 0x0000 5 = 0x0000 ∧
    fscaleLane 16 0x8000 5 = 0x8000 ∧
    fscaleLane 16 0x7C00 0xFFFF = 0x7C00 ∧
    fscaleLane 16 0xFC00 1 = 0xFC00 ∧
    fscaleLane 16 0x7C01 1 = 0x7E01 ∧
    fscaleLane 16 0xC100 0x7FFF = 0xFC00 ∧
    fscaleLane 16 0xC100 0x8000 = 0x8000 ∧
    fscaleLane 32 0x7FC00000 1 = 0x7FC00000 ∧
    fscaleLane 32 0x7F800001 1 = 0x7FC00001 ∧
    fscaleLane 32 0xC0200000 127 = 0xFF800000 ∧
    fscaleLane 32 0xC0200000 0x80000000 = 0x80000000 ∧
    fscaleLane 64 0x7FF8000000000000 1 = 0x7FF8000000000000 ∧
    fscaleLane 64 0x7FF0000000000001 1 = 0x7FF8000000000001 ∧
    fscaleLane 64 0xC004000000000000 1023 = 0xFFF0000000000000 ∧
    fscaleLane 64 0xC004000000000000 0x8000000000000000 = 0x8000000000000000 := by
  decide +kernel

def fscaleZd : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x3FC00000)
    |>.setLane 32 2 0x40400000).setLane 32 3 0xC0200000

def fscaleZm : ZReg :=
  (((ZReg.zero.setLane 32 0 1).setLane 32 1 2)
    |>.setLane 32 2 0xFFFFFFFF).setLane 32 3 0xFFFFFFFE

theorem sve_fscale_vector_merge :
    let full := svePtrueMask 31 8 128
    let part := svePtrueMask 2 32 128
    let r := sveFscaleZ 32 128 full fscaleZd fscaleZm
    let rp := sveFscaleZ 32 128 part fscaleZd fscaleZm
    r.getLane 32 0 = 0x40000000 ∧ r.getLane 32 1 = 0x40C00000 ∧
    r.getLane 32 2 = 0x3FC00000 ∧ r.getLane 32 3 = 0xBF200000 ∧
    rp.getLane 32 0 = 0x40000000 ∧ rp.getLane 32 1 = 0x40C00000 ∧
    rp.getLane 32 2 = 0x40400000 ∧ rp.getLane 32 3 = 0xC0200000 := by
  native_decide

def fscaleExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 31 8 128 else PReg.zero,
             z := fun j =>
               if j = (x 0) then fscaleZd
               else if j = (x 1) then fscaleZm
               else ZReg.zero } }

theorem sve_fscale_exec_step :
    let s := match exec fscaleExecState (.vFp (.misc (.sveFscale .s4 0 (x 0) (x 1)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x40000000 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x40C00000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x3FC00000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xBF200000 := by
  native_decide
