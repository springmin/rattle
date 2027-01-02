-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD integer compare-to-zero CMEQ/CMGE/CMGT/CMLE/CMLT (zero):
    encodings, decode/encode round trips across B/H/S/D and 64/128-bit
    vector sizes, signed comparisons and all-ones/false lane results. -/

def advCmpZero (kind : VCmpZeroKind) (size : VecSize) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vCmpZero kind size rd rn))))

def cmpZeroEncodingSamples : List (Instr × UInt32) :=
  [ (advCmpZero .cmeq .b8 (x 0) (x 1), 0x0E209820)
  , (advCmpZero .cmeq .b16 (x 0) (x 1), 0x4E209820)
  , (advCmpZero .cmeq .h4 (x 0) (x 1), 0x0E609820)
  , (advCmpZero .cmeq .h8 (x 0) (x 1), 0x4E609820)
  , (advCmpZero .cmeq .s2 (x 0) (x 1), 0x0EA09820)
  , (advCmpZero .cmeq .s4 (x 0) (x 1), 0x4EA09820)
  , (advCmpZero .cmeq .d2 (x 0) (x 1), 0x4EE09820)
  , (advCmpZero .cmge .b8 (x 0) (x 1), 0x2E208820)
  , (advCmpZero .cmge .b16 (x 0) (x 1), 0x6E208820)
  , (advCmpZero .cmge .h4 (x 0) (x 1), 0x2E608820)
  , (advCmpZero .cmge .h8 (x 0) (x 1), 0x6E608820)
  , (advCmpZero .cmge .s2 (x 0) (x 1), 0x2EA08820)
  , (advCmpZero .cmge .s4 (x 0) (x 1), 0x6EA08820)
  , (advCmpZero .cmge .d2 (x 0) (x 1), 0x6EE08820)
  , (advCmpZero .cmgt .b8 (x 0) (x 1), 0x0E208820)
  , (advCmpZero .cmgt .b16 (x 0) (x 1), 0x4E208820)
  , (advCmpZero .cmgt .h4 (x 0) (x 1), 0x0E608820)
  , (advCmpZero .cmgt .h8 (x 0) (x 1), 0x4E608820)
  , (advCmpZero .cmgt .s2 (x 0) (x 1), 0x0EA08820)
  , (advCmpZero .cmgt .s4 (x 0) (x 1), 0x4EA08820)
  , (advCmpZero .cmgt .d2 (x 0) (x 1), 0x4EE08820)
  , (advCmpZero .cmle .b8 (x 0) (x 1), 0x2E209820)
  , (advCmpZero .cmle .b16 (x 0) (x 1), 0x6E209820)
  , (advCmpZero .cmle .h4 (x 0) (x 1), 0x2E609820)
  , (advCmpZero .cmle .h8 (x 0) (x 1), 0x6E609820)
  , (advCmpZero .cmle .s2 (x 0) (x 1), 0x2EA09820)
  , (advCmpZero .cmle .s4 (x 0) (x 1), 0x6EA09820)
  , (advCmpZero .cmle .d2 (x 0) (x 1), 0x6EE09820)
  , (advCmpZero .cmlt .b8 (x 0) (x 1), 0x0E20A820)
  , (advCmpZero .cmlt .b16 (x 0) (x 1), 0x4E20A820)
  , (advCmpZero .cmlt .h4 (x 0) (x 1), 0x0E60A820)
  , (advCmpZero .cmlt .h8 (x 0) (x 1), 0x4E60A820)
  , (advCmpZero .cmlt .s2 (x 0) (x 1), 0x0EA0A820)
  , (advCmpZero .cmlt .s4 (x 0) (x 1), 0x4EA0A820)
  , (advCmpZero .cmlt .d2 (x 0) (x 1), 0x4EE0A820)
  ]

theorem adv_cmp_zero_encodings :
    cmpZeroEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_cmp_zero_invalid :
    decode? 0x2EE09820 = none ∧ decode? 0x2EE08820 = none := by
  native_decide

def cmpZeroFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def cmpZeroRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def v32 (a b c d : UInt64) : VReg :=
  { lo := a ||| (b <<< 32), hi := c ||| (d <<< 32) }

def cmpZeroState : FpState :=
  cmpZeroFp [(1, v32 0xFFFFFFFE 0xFFFFFFFF 0 5)]

theorem adv_cmp_zero_semantics :
    let base := cmpZeroState
    let eq := cmpZeroRun base (advCmpZero .cmeq .s4 (x 0) (x 1))
    let ge := cmpZeroRun base (advCmpZero .cmge .s4 (x 0) (x 1))
    let gt := cmpZeroRun base (advCmpZero .cmgt .s4 (x 0) (x 1))
    let le := cmpZeroRun base (advCmpZero .cmle .s4 (x 0) (x 1))
    let lt := cmpZeroRun base (advCmpZero .cmlt .s4 (x 0) (x 1))
    (eq.getV (x 0)).lo = 0x0000000000000000 ∧
    (eq.getV (x 0)).hi = 0x00000000FFFFFFFF ∧
    (ge.getV (x 0)).lo = 0x0000000000000000 ∧
    (ge.getV (x 0)).hi = 0xFFFFFFFFFFFFFFFF ∧
    (gt.getV (x 0)).lo = 0x0000000000000000 ∧
    (gt.getV (x 0)).hi = 0xFFFFFFFF00000000 ∧
    (le.getV (x 0)).lo = 0xFFFFFFFFFFFFFFFF ∧
    (le.getV (x 0)).hi = 0x00000000FFFFFFFF ∧
    (lt.getV (x 0)).lo = 0xFFFFFFFFFFFFFFFF ∧
    (lt.getV (x 0)).hi = 0x0000000000000000 := by
  native_decide
