-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE first-fault LDFF1 and non-fault LDNF1 contiguous loads. -/

theorem sve_ldff1_encodes :
    encode (.vFp (.misc (.sveFaultLoad false false 8 8 0 (x 0) (x 0) false (x 0) 0))) = 0xA41F6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false false 8 8 3 (x 5) (x 9) false (x 0) 0))) = 0xA41F6D25 ∧
    encode (.vFp (.misc (.sveFaultLoad false false 8 8 7 (x 31) (x 30) false (x 0) 0))) = 0xA41F7FDF ∧
    encode (.vFp (.misc (.sveFaultLoad false false 32 32 0 (x 0) (x 0) false (x 0) 0))) = 0xA55F6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false false 8 32 0 (x 0) (x 0) false (x 0) 0))) = 0xA45F6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false true 8 32 0 (x 0) (x 0) false (x 0) 0))) = 0xA5BF6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false true 16 64 0 (x 0) (x 0) false (x 0) 0))) = 0xA51F6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false true 32 64 0 (x 0) (x 0) false (x 0) 0))) = 0xA49F6000 ∧
    encode (.vFp (.misc (.sveFaultLoad false false 32 32 3 (x 5) (x 9) true (x 7) 0))) = 0xA5476D25 ∧
    encode (.vFp (.misc (.sveFaultLoad false false 64 64 3 (x 5) (x 9) true (x 7) 0))) = 0xA5E76D25 := by
  decide +kernel

theorem sve_ldnf1_encodes :
    encode (.vFp (.misc (.sveFaultLoad true false 8 8 0 (x 0) (x 0) false (x 0) 0))) = 0xA410A000 ∧
    encode (.vFp (.misc (.sveFaultLoad true false 8 8 3 (x 5) (x 9) false (x 0) 8))) = 0xA418AD25 ∧
    encode (.vFp (.misc (.sveFaultLoad true false 8 8 3 (x 5) (x 9) false (x 0) 7))) = 0xA417AD25 ∧
    encode (.vFp (.misc (.sveFaultLoad true false 32 32 0 (x 0) (x 0) false (x 0) 0))) = 0xA550A000 ∧
    encode (.vFp (.misc (.sveFaultLoad true false 32 64 0 (x 0) (x 0) false (x 0) 0))) = 0xA570A000 ∧
    encode (.vFp (.misc (.sveFaultLoad true true 8 32 0 (x 0) (x 0) false (x 0) 0))) = 0xA5B0A000 ∧
    encode (.vFp (.misc (.sveFaultLoad true true 32 64 0 (x 0) (x 0) false (x 0) 0))) = 0xA490A000 := by
  decide +kernel

theorem sve_fault_load_roundtrip :
    decode? (encode (.vFp (.misc (.sveFaultLoad false false 8 32 0 (x 0) (x 0) false (x 0) 0)))) =
      some (.vFp (.misc (.sveFaultLoad false false 8 32 0 (x 0) (x 0) false (x 0) 0))) ∧
    decode? (encode (.vFp (.misc (.sveFaultLoad false false 32 32 3 (x 5) (x 9) true (x 7) 0)))) =
      some (.vFp (.misc (.sveFaultLoad false false 32 32 3 (x 5) (x 9) true (x 7) 0))) ∧
    decode? (encode (.vFp (.misc (.sveFaultLoad true false 8 8 3 (x 5) (x 9) false (x 0) 8)))) =
      some (.vFp (.misc (.sveFaultLoad true false 8 8 3 (x 5) (x 9) false (x 0) 8))) ∧
    decode? (encode (.vFp (.misc (.sveFaultLoad true true 32 64 0 (x 0) (x 0) false (x 0) 0)))) =
      some (.vFp (.misc (.sveFaultLoad true true 32 64 0 (x 0) (x 0) false (x 0) 0))) := by
  decide +kernel

def faultLoadDataMem (base : UInt64) : Memory :=
  fun a =>
    if a >= base && a < base + 256 then
      UInt8.ofNat ((0x80 + (a - base).toNat * 37) % 256)
    else 0

def faultLoadState (base : UInt64) (pred : PReg) : State :=
  { pc := 0x2000
    regs := ((RegFile.zero.set (x 8) base).set (x 9) 1)
    mem := faultLoadDataMem base
    sve := { vl := 128,
             p := fun j => if j.val = 0 then pred else PReg.zero,
             z := fun _ => ZReg.zero.setLane 32 0 0xDEADBEEF } }

def faultLoadStep (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_ldff1sb_base_partial_semantics :
    let p := svePtrueMask 2 32 128
    let s := faultLoadStep (faultLoadState 0x1000 p)
      (.vFp (.misc (.sveFaultLoad false true 8 32 0 (x 0) (x 8) false (x 0) 0)))
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0xFFFFFF80 ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0xFFFFFFA5 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0 := by
  native_decide

theorem sve_ldff1sh_reg_offset_semantics :
    let p := svePtrueMask 31 8 128
    let s := faultLoadStep (faultLoadState 0x1000 p)
      (.vFp (.misc (.sveFaultLoad false true 16 32 0 (x 0) (x 8) true (x 9) 0)))
    (s.sve.getZ (x 0)).getLane 32 0 = 0xFFFFEFCA ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x00003914 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0xFFFF835E ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xFFFFCDA8 := by
  native_decide

theorem sve_ldnf1w_d_imm_mul_vl_semantics :
    let p := svePtrueMask 31 8 128
    let s := faultLoadStep (faultLoadState 0x1000 p)
      (.vFp (.misc (.sveFaultLoad true false 32 64 0 (x 0) (x 8) false (x 0) 1)))
    (s.sve.getZ (x 0)).getLane 64 0 = 0x0000000017F2CDA8 ∧
    (s.sve.getZ (x 0)).getLane 64 1 = 0x00000000AB86613C := by
  native_decide

theorem sve_ldff1b_base_partial_lanes :
    let p := svePtrueMask 2 8 128
    let s := faultLoadStep (faultLoadState 0x1000 p)
      (.vFp (.misc (.sveFaultLoad false false 8 8 0 (x 0) (x 8) false (x 0) 0)))
    (s.sve.getZ (x 0)).getLane 8 0 = 0x80 ∧
    (s.sve.getZ (x 0)).getLane 8 1 = 0xA5 ∧
    (s.sve.getZ (x 0)).getLane 8 2 = 0 ∧
    (s.sve.getZ (x 0)).getLane 8 15 = 0 := by
  native_decide
