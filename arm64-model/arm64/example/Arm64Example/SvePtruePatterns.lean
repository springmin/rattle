-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Full architectural SVE PTRUE pattern semantics. -/

theorem largest_pow2_le_values :
    largestPow2Le 0 = 0 ∧
    largestPow2Le 1 = 1 ∧
    largestPow2Le 2 = 2 ∧
    largestPow2Le 3 = 2 ∧
    largestPow2Le 15 = 8 ∧
    largestPow2Le 16 = 16 ∧
    largestPow2Le 48 = 32 ∧
    largestPow2Le 64 = 64 := by
  decide +kernel

theorem sve_ptrue_active_b_lanes16 :
    svePtrueActive 31 16 = 16 ∧
    svePtrueActive 0 16 = 16 ∧
    svePtrueActive 1 16 = 1 ∧
    svePtrueActive 8 16 = 8 ∧
    svePtrueActive 13 16 = 0 ∧
    svePtrueActive 9 16 = 16 ∧
    svePtrueActive 10 16 = 0 ∧
    svePtrueActive 29 16 = 16 ∧
    svePtrueActive 30 16 = 15 ∧
    svePtrueActive 14 16 = 0 := by
  decide +kernel

theorem sve_ptrue_active_lane_size_matrix :
    svePtrueActive 2 2 = 2 ∧
    svePtrueActive 3 2 = 0 ∧
    svePtrueActive 29 2 = 0 ∧
    svePtrueActive 30 2 = 0 ∧
    svePtrueActive 0 2 = 2 ∧
    svePtrueActive 8 4 = 0 ∧
    svePtrueActive 3 4 = 3 ∧
    svePtrueActive 30 4 = 3 ∧
    svePtrueActive 29 4 = 4 ∧
    svePtrueActive 9 8 = 0 ∧
    svePtrueActive 8 8 = 8 := by
  decide +kernel

theorem sve_ptrue_active_non_power_of_two_vl384 :
    svePtrueActive 0 48 = 32 ∧
    svePtrueActive 0 12 = 8 ∧
    svePtrueActive 0 6 = 4 ∧
    svePtrueActive 30 48 = 48 ∧
    svePtrueActive 30 12 = 12 ∧
    svePtrueActive 30 6 = 6 ∧
    svePtrueActive 29 6 = 4 := by
  decide +kernel

theorem sve_ptrue_mask_bit_positions :
    let pS3 := svePtrueMask 3 32 128
    let pS8 := svePtrueMask 8 32 128
    let pMul3 := svePtrueMask 30 32 128
    let pPow2 := svePtrueMask 0 32 384
    pS3.getBit 0 = true ∧ pS3.getBit 4 = true ∧ pS3.getBit 8 = true ∧
    pS3.getBit 12 = false ∧
    pS8.getBit 0 = false ∧ pS8.getBit 4 = false ∧
    pMul3.getBit 0 = true ∧ pMul3.getBit 4 = true ∧
    pMul3.getBit 8 = true ∧ pMul3.getBit 12 = false ∧
    pPow2.getBit 28 = true ∧ pPow2.getBit 32 = false ∧
    pPow2.getBit 0 = true := by
  native_decide

def svePtrueExecState (vl : Nat) (_pattern : UInt32) (_pd : UInt32) : State :=
  { pc := 0x2000, sve := { vl := vl } }

theorem sve_ptrue_exec_mul3_and_pow2 :
    let s := match exec (svePtrueExecState 128 30 1) (.vFp (.misc (.svePtrue false 8 30 1))) with
      | .running s => s
      | _ => {}
    let t := match exec (svePtrueExecState 384 0 2) (.vFp (.misc (.svePtrue false 8 0 2))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 1).getBit 0 = true ∧
    (s.sve.getP 1).getBit 12 = true ∧
    (s.sve.getP 1).getBit 13 = true ∧
    (s.sve.getP 1).getBit 14 = true ∧
    (s.sve.getP 1).getBit 15 = false ∧
    t.pc = 0x2004 ∧
    (t.sve.getP 2).getBit 31 = true ∧
    (t.sve.getP 2).getBit 32 = false := by
  native_decide
