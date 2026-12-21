-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Strict single-rounding fused FP FMA for SVE FMA variants and FTMAD. -/

def fusedZFrom (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => fusedZFrom bits (i + 1) vs (acc.setLane bits i v)

def fusedZLanes (bits : Nat) (vals : List UInt64) : ZReg :=
  fusedZFrom bits 0 vals ZReg.zero

def fusedOne (bits : Nat) (v : UInt64) : ZReg :=
  fusedZLanes bits [v]

theorem fused_fma_edge_cases :
    fmaBits 16 0xBC00 0x3C01 0x3BFE = 0x8010 ∧
    fmaBits 32 0xBF800000 0x3F800001 0x3F7FFFFE = 0xA8800000 ∧
    fmaBits 64 0xBFF0000000000000 0x3FF0000000000001 0x3FEFFFFFFFFFFFFE =
      0xB970000000000000 ∧
    fmaBits 16 0x3C00 0xBC01 0x3BFE = 0x0010 ∧
    fmaBits 32 0x3F800000 0xBF800001 0x3F7FFFFE = 0x28800000 ∧
    fmaBits 64 0x3FF0000000000000 0xBFF0000000000001 0x3FEFFFFFFFFFFFFE =
      0x3970000000000000 := by
  native_decide

theorem fused_fma_lane_sizes :
    vecFpFmaLane .h8 0xBC00 0x3C01 0x3BFE = 0x8010 ∧
    vecFpFmaLane .s4 0xBF800000 0x3F800001 0x3F7FFFFE = 0xA8800000 ∧
    vecFpFmaLane .d2 0xBFF0000000000000 0x3FF0000000000001 0x3FEFFFFFFFFFFFFE =
      0xB970000000000000 := by
  native_decide

theorem fused_ftmad_edge_cases :
    ftmadLane 16 0 0xBC01 0x3BFE = 0x0010 ∧
    ftmadLane 32 0 0xBF800001 0x3F7FFFFE = 0x28800000 ∧
    ftmadLane 64 0 0xBFF0000000000001 0x3FEFFFFFFFFFFFFE = 0x3970000000000000 := by
  native_decide

theorem sve_fma_kinds_fused :
    let full := svePtrueMask 31 32 128
    let m1 := fusedOne 32 0xBF800000
    let p1 := fusedOne 32 0x3F800000
    let plus := fusedOne 32 0x3F800001
    let minus := fusedOne 32 0x3F7FFFFE
    let r1 := sveFpFmaZ .fmla 32 128 full m1 plus minus
    let r2 := sveFpFmaZ .fmls 32 128 full p1 plus minus
    let r3 := sveFpFmaZ .fnmla 32 128 full m1 plus minus
    let r4 := sveFpFmaZ .fnmls 32 128 full p1 plus minus
    let r5 := sveFpFmaZ .fmad 32 128 full plus minus m1
    let r6 := sveFpFmaZ .fmsb 32 128 full plus minus p1
    let r7 := sveFpFmaZ .fnmad 32 128 full plus minus m1
    let r8 := sveFpFmaZ .fnmsb 32 128 full plus minus p1
    r1.getLane 32 0 = 0xA8800000 ∧
    r2.getLane 32 0 = 0x28800000 ∧
    r3.getLane 32 0 = 0x28800000 ∧
    r4.getLane 32 0 = 0xA8800000 ∧
    r5.getLane 32 0 = 0xA8800000 ∧
    r6.getLane 32 0 = 0x28800000 ∧
    r7.getLane 32 0 = 0x28800000 ∧
    r8.getLane 32 0 = 0xA8800000 := by
  native_decide

theorem sve_ftmad_fused_vector :
    let full := svePtrueMask 31 16 128
    let x := fusedOne 16 0xBC01
    let y := fusedOne 16 0x3BFE
    let r := sveFtmadZ 16 0 128 x y
    r.getLane 16 0 = 0x0010 := by
  native_decide

def fusedExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 31 32 128 else PReg.zero,
             z := fun j =>
               if j = (x 0) then fusedOne 32 0xBF800000
               else if j = (x 1) then fusedOne 32 0x3F800001
               else if j = (x 2) then fusedOne 32 0x3F7FFFFE
               else ZReg.zero } }

theorem sve_fmla_fused_exec :
    let s := match exec fusedExecState (.vFp (.misc (.sveFpFma .fmla 32 0 (x 0) (x 1) (x 2)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0xA8800000 := by
  native_decide
