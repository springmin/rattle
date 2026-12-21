-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FCMLA floating-point complex multiply-add (vectors, immediate). -/

theorem sve_fcmla_encodes :
    encode (.vFp (.misc (.sveFcmla 16 0 0 (x 0) (x 1) (x 2)))) = 0x64420020 ∧
    encode (.vFp (.misc (.sveFcmla 32 0 0 (x 0) (x 1) (x 2)))) = 0x64820020 ∧
    encode (.vFp (.misc (.sveFcmla 64 0 0 (x 0) (x 1) (x 2)))) = 0x64C20020 ∧
    encode (.vFp (.misc (.sveFcmla 16 1 0 (x 0) (x 1) (x 2)))) = 0x64422020 ∧
    encode (.vFp (.misc (.sveFcmla 16 2 0 (x 0) (x 1) (x 2)))) = 0x64424020 ∧
    encode (.vFp (.misc (.sveFcmla 16 3 0 (x 0) (x 1) (x 2)))) = 0x64426020 ∧
    encode (.vFp (.misc (.sveFcmla 32 2 3 (x 5) (x 7) (x 11)))) = 0x648B4CE5 ∧
    encode (.vFp (.misc (.sveFcmla 16 3 7 (x 31) (x 30) (x 29)))) = 0x645D7FDF ∧
    encode (.vFp (.misc (.sveFcmla 64 0 7 (x 31) (x 30) (x 29)))) = 0x64DD1FDF := by
  decide +kernel

theorem sve_fcmla_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcmla 16 3 7 (x 31) (x 30) (x 29))))) =
      some (.vFp (.misc (.sveFcmla 16 3 7 (x 31) (x 30) (x 29)))) ∧
    decode? (encode (.vFp (.misc (.sveFcmla 32 2 3 (x 5) (x 7) (x 11))))) =
      some (.vFp (.misc (.sveFcmla 32 2 3 (x 5) (x 7) (x 11)))) ∧
    decode? (encode (.vFp (.misc (.sveFcmla 64 1 5 (x 2) (x 3) (x 4))))) =
      some (.vFp (.misc (.sveFcmla 64 1 5 (x 2) (x 3) (x 4)))) := by
  decide +kernel

def fcmlaZd : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x00000000)
    |>.setLane 32 2 0x40000000).setLane 32 3 0x3F800000

def fcmlaZn : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40000000)
    |>.setLane 32 2 0x3F800000).setLane 32 3 0xBF800000

def fcmlaZm : ZReg :=
  (((ZReg.zero.setLane 32 0 0x40000000).setLane 32 1 0x40400000)
    |>.setLane 32 2 0x3F000000).setLane 32 3 0xC0000000

theorem sve_fcmla_rotations :
    let full := svePtrueMask 31 8 128
    let r0 := sveFcmlaZ 32 128 0 full fcmlaZd fcmlaZn fcmlaZm
    let r1 := sveFcmlaZ 32 128 1 full fcmlaZd fcmlaZn fcmlaZm
    let r2 := sveFcmlaZ 32 128 2 full fcmlaZd fcmlaZn fcmlaZm
    let r3 := sveFcmlaZ 32 128 3 full fcmlaZd fcmlaZn fcmlaZm
    r0.getLane 32 0 = 0x40400000 ∧ r0.getLane 32 1 = 0x40400000 ∧
    r0.getLane 32 2 = 0x40200000 ∧ r0.getLane 32 3 = 0xBF800000 ∧
    r1.getLane 32 0 = 0xC0A00000 ∧ r1.getLane 32 1 = 0x40800000 ∧
    r1.getLane 32 2 = 0x00000000 ∧ r1.getLane 32 3 = 0x3F000000 ∧
    r2.getLane 32 0 = 0xBF800000 ∧ r2.getLane 32 1 = 0xC0400000 ∧
    r2.getLane 32 2 = 0x3FC00000 ∧ r2.getLane 32 3 = 0x40400000 ∧
    r3.getLane 32 0 = 0x40E00000 ∧ r3.getLane 32 1 = 0xC0800000 ∧
    r3.getLane 32 2 = 0x40800000 ∧ r3.getLane 32 3 = 0x3FC00000 := by
  native_decide

theorem sve_fcmla_predicate_merge :
    let p2 := svePtrueMask 2 32 128
    let p3 := svePtrueMask 3 32 128
    let p1 := svePtrueMask 1 32 128
    let rp2 := sveFcmlaZ 32 128 1 p2 fcmlaZd fcmlaZn fcmlaZm
    let rp3 := sveFcmlaZ 32 128 2 p3 fcmlaZd fcmlaZn fcmlaZm
    let rp1 := sveFcmlaZ 32 128 3 p1 fcmlaZd fcmlaZn fcmlaZm
    rp2.getLane 32 0 = 0xC0A00000 ∧ rp2.getLane 32 1 = 0x40800000 ∧
    rp2.getLane 32 2 = 0x40000000 ∧ rp2.getLane 32 3 = 0x3F800000 ∧
    rp3.getLane 32 0 = 0xBF800000 ∧ rp3.getLane 32 1 = 0xC0400000 ∧
    rp3.getLane 32 2 = 0x3FC00000 ∧ rp3.getLane 32 3 = 0x3F800000 ∧
    rp1.getLane 32 0 = 0x40E00000 ∧ rp1.getLane 32 1 = 0x00000000 ∧
    rp1.getLane 32 2 = 0x40000000 ∧ rp1.getLane 32 3 = 0x3F800000 := by
  native_decide

def fcmlaExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 31 8 128 else PReg.zero,
             z := fun j =>
               if j = (x 0) then fcmlaZd
               else if j = (x 1) then fcmlaZn
               else if j = (x 2) then fcmlaZm
               else ZReg.zero } }

theorem sve_fcmla_exec_step :
    let s := match exec fcmlaExecState (.vFp (.misc (.sveFcmla 32 0 0 (x 0) (x 1) (x 2)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x40400000 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x40200000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xBF800000 := by
  native_decide
