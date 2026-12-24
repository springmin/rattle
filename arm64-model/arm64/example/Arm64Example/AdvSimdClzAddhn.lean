-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD count-leading-sign/zeros CLS/CLZ and halving narrow add/sub
    ADDHN/ADDHN2, SUBHN/SUBHN2, RADDHN/RADDHN2, RSUBHN/RSUBHN2. -/

def advClzCls (kind : VSatUnaryKind) (size : VecSize)
    (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSatUnary kind size vd vn)))

def advAddhn (subtract round high : Bool) (destBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAddhn subtract round high destBits vd vn vm)))

def clzAddhnEncodingSamples : List (Instr × UInt32) :=
  [ (advClzCls .cls .b8 (x 0) (x 1), 0x0E204820)
  , (advClzCls .cls .b16 (x 0) (x 1), 0x4E204820)
  , (advClzCls .cls .h4 (x 0) (x 1), 0x0E604820)
  , (advClzCls .cls .h8 (x 0) (x 1), 0x4E604820)
  , (advClzCls .cls .s2 (x 0) (x 1), 0x0EA04820)
  , (advClzCls .clz .b8 (x 0) (x 1), 0x2E204820)
  , (advClzCls .clz .b16 (x 0) (x 1), 0x6E204820)
  , (advClzCls .clz .h4 (x 0) (x 1), 0x2E604820)
  , (advClzCls .clz .h8 (x 0) (x 1), 0x6E604820)
  , (advClzCls .clz .s2 (x 0) (x 1), 0x2EA04820)
  , (advAddhn false false false 8 (x 0) (x 1) (x 2), 0x0E224020)
  , (advAddhn false false true 8 (x 0) (x 1) (x 2), 0x4E224020)
  , (advAddhn true false false 8 (x 0) (x 1) (x 2), 0x0E226020)
  , (advAddhn true false true 8 (x 0) (x 1) (x 2), 0x4E226020)
  , (advAddhn false true false 8 (x 0) (x 1) (x 2), 0x2E224020)
  , (advAddhn false true true 8 (x 0) (x 1) (x 2), 0x6E224020)
  , (advAddhn true true false 8 (x 0) (x 1) (x 2), 0x2E226020)
  , (advAddhn true true true 8 (x 0) (x 1) (x 2), 0x6E226020)
  , (advAddhn false false false 16 (x 0) (x 1) (x 2), 0x0E624020)
  , (advAddhn true true true 16 (x 0) (x 1) (x 2), 0x6E626020)
  , (advAddhn false false false 32 (x 0) (x 1) (x 2), 0x0EA24020)
  , (advAddhn true true true 32 (x 0) (x 1) (x 2), 0x6EA26020)
  ]

theorem adv_clz_addhn_encodings :
    clzAddhnEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_clz_addhn_invalid_decoding :
    decode? 0x6EE04820 = none := by
  native_decide

def clzAddhnFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def clzAddhnRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def clzAddhnState : FpState :=
  clzAddhnFp [
    (1, { lo := 0x8000010000FF0001, hi := 0xABCD12347FFFFFFF }),
    (2, { lo := 0x8000008000010001, hi := 0x11110F0F00010001 }),
    (3, { lo := 0x800000000001, hi := 0x800000007FFFFFFF }),
    (4, { lo := 0x800000000001, hi := 0x8000000000000001 }),
    (5, { lo := 1, hi := 0x7FFFFFFFFFFFFFFF }),
    (6, { lo := 1, hi := 1 }),
    (8, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (9, { lo := 0x55C040FF807F0100, hi := 0x08817EF00FFE02AA }),
    (10, { lo := 0x80007FFF00010000, hi := 0x1234C0004000FFFF }),
    (11, { lo := 0x100000000, hi := 0x800000007FFFFFFF })
  ]

theorem adv_clz_cls_execution :
    let b1 := clzAddhnRun clzAddhnState
      (advClzCls .cls .b8 (x 20) (x 9))
    let b2 := clzAddhnRun clzAddhnState
      (advClzCls .clz .b8 (x 21) (x 9))
    let b3 := clzAddhnRun clzAddhnState
      (advClzCls .cls .b16 (x 22) (x 9))
    let h1 := clzAddhnRun clzAddhnState
      (advClzCls .clz .h4 (x 23) (x 10))
    let h2 := clzAddhnRun clzAddhnState
      (advClzCls .cls .h8 (x 24) (x 10))
    let s1 := clzAddhnRun clzAddhnState
      (advClzCls .clz .s4 (x 25) (x 11))
    b1.getV (x 20) = { lo := 0x0001000700000607, hi := 0 } ∧
    b2.getV (x 21) = { lo := 0x0100010000010708, hi := 0 } ∧
    b3.getV (x 22) = { lo := 0x0001000700000607, hi := 0x0300000303060500 } ∧
    h1.getV (x 23) = { lo := 0x00000001000F0010, hi := 0 } ∧
    h2.getV (x 24) = { lo := 0x00000000000E000F, hi := 0x000200010000000F } ∧
    s1.getV (x 25) = { lo := 0x0000001F00000020, hi := 0x0000000000000001 } := by
  native_decide

theorem adv_addhn_execution :
    let h1 := clzAddhnRun clzAddhnState
      (advAddhn false false false 8 (x 20) (x 1) (x 2))
    let h2 := clzAddhnRun clzAddhnState
      (advAddhn false false true 8 (x 8) (x 1) (x 2))
    let h3 := clzAddhnRun clzAddhnState
      (advAddhn true false false 8 (x 21) (x 1) (x 2))
    let h4 := clzAddhnRun clzAddhnState
      (advAddhn false true false 8 (x 22) (x 1) (x 2))
    let h5 := clzAddhnRun clzAddhnState
      (advAddhn true true false 8 (x 23) (x 1) (x 2))
    let s1 := clzAddhnRun clzAddhnState
      (advAddhn false false false 16 (x 24) (x 3) (x 4))
    let s2 := clzAddhnRun clzAddhnState
      (advAddhn true false false 16 (x 25) (x 3) (x 4))
    let d1 := clzAddhnRun clzAddhnState
      (advAddhn false false false 32 (x 26) (x 5) (x 6))
    let d2 := clzAddhnRun clzAddhnState
      (advAddhn true false false 32 (x 27) (x 5) (x 6))
    let d3 := clzAddhnRun clzAddhnState
      (advAddhn true true false 32 (x 28) (x 5) (x 6))
    h1.getV (x 20) = { lo := 0xBC21800000010100, hi := 0 } ∧
    h2.getV (x 8) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0xBC21800000010100 } ∧
    h3.getV (x 21) = { lo := 0x9A037FFF00000000, hi := 0 } ∧
    h4.getV (x 22) = { lo := 0xBD21800000020100, hi := 0 } ∧
    h5.getV (x 23) = { lo := 0x9B03800000010100, hi := 0 } ∧
    s1.getV (x 24) = { lo := 0x0000800000010000, hi := 0 } ∧
    s2.getV (x 25) = { lo := 0x00007FFF00000000, hi := 0 } ∧
    d1.getV (x 26) = { lo := 0x8000000000000000, hi := 0 } ∧
    d2.getV (x 27) = { lo := 0x7FFFFFFF00000000, hi := 0 } ∧
    d3.getV (x 28) = { lo := 0x8000000000000000, hi := 0 } := by
  native_decide
