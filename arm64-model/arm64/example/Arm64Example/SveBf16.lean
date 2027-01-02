-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE non-widening BFloat16 arithmetic (FEAT_B16B16): unpredicated
    BFADD/BFSUB/BFMUL, predicated BFADD/BFSUB/BFMUL/BFMAX/BFMIN/
    BFMAXNM/BFMINNM, predicated and indexed BFMLA/BFMLS, and BFCLAMP.
    Covers encodings, decode/encode round trips, BF16 arithmetic, merging
    predicates, indexed segment extraction and clamp operand order. -/

def bfInstr (kind : SveBfArithKind) (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveBfUnpred kind zd zn zm))))

def bfPredInstr (kind : SveBfArithKind) (pg : UInt32) (zdn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveBfPred kind pg zdn zm))))

def bfFmaInstr (isSub : Bool) (pg : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveBfFma isSub pg zda zn zm))))

def bfFmaIdxInstr (isSub : Bool) (index : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveBfFmaIdx isSub index zda zn zm))))

def bfClampInstr (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveClamp3 .bfclamp 16 zd zn zm)))

/-! Encodings cross-checked with llvm-mc -mattr=+sve2p1,+b16b16. -/
theorem sve_bf16_encodings :
    encode (bfInstr .add (x 0) (x 1) (x 2)) = 0x65020020 ∧
    decode? 0x65020020 = some (bfInstr .add (x 0) (x 1) (x 2)) ∧
    encode (bfInstr .sub (x 3) (x 4) (x 5)) = 0x65050483 ∧
    decode? 0x65050483 = some (bfInstr .sub (x 3) (x 4) (x 5)) ∧
    encode (bfInstr .mul (x 6) (x 7) (x 8)) = 0x650808E6 ∧
    decode? 0x650808E6 = some (bfInstr .mul (x 6) (x 7) (x 8)) ∧
    encode (bfPredInstr .add 1 (x 0) (x 2)) = 0x65008440 ∧
    decode? 0x65008440 = some (bfPredInstr .add 1 (x 0) (x 2)) ∧
    encode (bfPredInstr .sub 2 (x 3) (x 5)) = 0x650188A3 ∧
    decode? 0x650188A3 = some (bfPredInstr .sub 2 (x 3) (x 5)) ∧
    encode (bfPredInstr .mul 3 (x 6) (x 8)) = 0x65028D06 ∧
    decode? 0x65028D06 = some (bfPredInstr .mul 3 (x 6) (x 8)) ∧
    encode (bfPredInstr .max 4 (x 9) (x 10)) = 0x65069149 ∧
    decode? 0x65069149 = some (bfPredInstr .max 4 (x 9) (x 10)) ∧
    encode (bfPredInstr .min 5 (x 11) (x 12)) = 0x6507958B ∧
    decode? 0x6507958B = some (bfPredInstr .min 5 (x 11) (x 12)) ∧
    encode (bfPredInstr .maxnm 6 (x 13) (x 14)) = 0x650499CD ∧
    decode? 0x650499CD = some (bfPredInstr .maxnm 6 (x 13) (x 14)) ∧
    encode (bfPredInstr .minnm 7 (x 15) (x 16)) = 0x65059E0F ∧
    decode? 0x65059E0F = some (bfPredInstr .minnm 7 (x 15) (x 16)) ∧
    encode (bfFmaInstr false 1 (x 17) (x 18) (x 19)) = 0x65330651 ∧
    decode? 0x65330651 = some (bfFmaInstr false 1 (x 17) (x 18) (x 19)) ∧
    encode (bfFmaInstr true 2 (x 20) (x 21) (x 22)) = 0x65362AB4 ∧
    decode? 0x65362AB4 = some (bfFmaInstr true 2 (x 20) (x 21) (x 22)) ∧
    encode (bfFmaIdxInstr false 3 (x 23) (x 24) (x 7)) = 0x643F0B17 ∧
    decode? 0x643F0B17 = some (bfFmaIdxInstr false 3 (x 23) (x 24) (x 7)) ∧
    encode (bfFmaIdxInstr true 5 (x 25) (x 26) (x 7)) = 0x646F0F59 ∧
    decode? 0x646F0F59 = some (bfFmaIdxInstr true 5 (x 25) (x 26) (x 7)) ∧
    encode (bfClampInstr (x 0) (x 1) (x 2)) = 0x64222420 ∧
    decode? 0x64222420 = some (bfClampInstr (x 0) (x 1) (x 2)) ∧
    encode (bfFmaIdxInstr false 0 (x 0) (x 0) (x 8)) = 0 ∧
    encode (.vFp (.misc (.smeZtOp (.sveClamp3 .bfclamp 32 (x 0) (x 1) (x 2))))) = 0 ∧
    decode? 0x65000C20 = none := by
  decide +kernel

def bfZVec (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 16 i v)
  go 0 vals ZReg.zero

def bfLanes (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 16 i.val &&& 0xFFFF)

def bfP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def bfRun (vl : Nat) (pred : PReg) (regs : List (Reg × ZReg))
    (i : Instr) : State :=
  let sve0 : SveState := ({ vl := vl } : SveState)
  let sve := sve0.setP 1 pred
  let sve := regs.foldl (fun s (r, z) => s.setZ r z) sve
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_bf16_unpred_and_pred_semantics :
    let z1 := bfZVec [0x3F80, 0x4000, 0x4040, 0xC000, 0x3F80, 0x4000, 0x4040, 0xC000]
    let z2 := bfZVec [0x4000, 0x4040, 0x3F80, 0xC000, 0x4000, 0x4040, 0x3F80, 0xC000]
    let add := bfRun 128 PReg.zero [(x 1, z1), (x 2, z2)]
      (bfInstr .add (x 0) (x 1) (x 2))
    let sub := bfRun 128 PReg.zero [(x 1, z1), (x 2, z2)]
      (bfInstr .sub (x 0) (x 1) (x 2))
    let mul := bfRun 128 PReg.zero [(x 1, z1), (x 2, z2)]
      (bfInstr .mul (x 0) (x 1) (x 2))
    let z0 := bfZVec [0x3F80, 0x3F80, 0x3F80, 0x3F80, 0x3F80, 0x3F80, 0x3F80, 0x3F80]
    let pr := bfRun 128 (bfP [0, 4, 12]) [(x 0, z0), (x 2, z2)]
      (bfPredInstr .add 1 (x 0) (x 2))
    add.pc = 0x2004 ∧
    bfLanes (add.sve.getZ (x 0)) 8 =
      [0x4040, 0x40A0, 0x4080, 0xC080, 0x4040, 0x40A0, 0x4080, 0xC080] ∧
    bfLanes (sub.sve.getZ (x 0)) 8 =
      [0xBF80, 0xBF80, 0x4000, 0, 0xBF80, 0xBF80, 0x4000, 0] ∧
    bfLanes (mul.sve.getZ (x 0)) 8 =
      [0x4000, 0x40C0, 0x4040, 0x4080, 0x4000, 0x40C0, 0x4040, 0x4080] ∧
    bfLanes (pr.sve.getZ (x 0)) 8 =
      [0x4040, 0x3F80, 0x4000, 0x3F80, 0x3F80, 0x3F80, 0x4000, 0x3F80] := by
  native_decide

theorem sve_bf16_fma_clamp_semantics :
    let acc := bfZVec [0x3F80, 0x4000, 0x4040, 0x3F80, 0x4000, 0x4040, 0x3F80, 0x4000]
    let zn := bfZVec [0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000]
    let zm := bfZVec [0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040]
    let p := bfP [0, 4, 6, 10, 12, 14]
    let mla := bfRun 128 p [(x 0, acc), (x 1, zn), (x 2, zm)]
      (bfFmaInstr false 1 (x 0) (x 1) (x 2))
    let mls := bfRun 128 p [(x 0, acc), (x 1, zn), (x 2, zm)]
      (bfFmaInstr true 1 (x 0) (x 1) (x 2))
    let zidx := bfZVec [0, 0, 0, 0, 0, 0x4000, 0, 0]
    let idx := bfRun 128 PReg.zero [(x 0, acc), (x 1, zn), (x 2, zidx)]
      (bfFmaIdxInstr false 5 (x 0) (x 1) (x 2))
    let lo := bfZVec [0x3F80, 0x4040, 0xC000, 0x3F80, 0x3F80, 0x3F80, 0x3F80, 0x3F80]
    let mid := bfZVec [0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000]
    let hi := bfZVec [0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040, 0x4040]
    let cl := bfRun 128 PReg.zero [(x 0, lo), (x 1, mid), (x 2, hi)]
      (bfClampInstr (x 0) (x 1) (x 2))
    mla.pc = 0x2004 ∧
    bfLanes (mla.sve.getZ (x 0)) 8 =
      [0x40E0, 0x4000, 0x4110, 0x40E0, 0x4000, 0x4110, 0x40E0, 0x4100] ∧
    bfLanes (mls.sve.getZ (x 0)) 8 =
      [0xC0A0, 0x4000, 0xC040, 0xC0A0, 0x4000, 0xC040, 0xC0A0, 0xC080] ∧
    bfLanes (idx.sve.getZ (x 0)) 8 =
      [0x40A0, 0x40C0, 0x40E0, 0x40A0, 0x40C0, 0x40E0, 0x40A0, 0x40C0] ∧
    bfLanes (cl.sve.getZ (x 0)) 8 =
      [0x4000, 0x4040, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000] := by
  native_decide

theorem sve_bf16_pred_arith_kinds_semantics :
    let a := bfZVec [0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000]
    let b := bfZVec [0x3F80, 0x4040, 0xC000, 0x4000, 0x3F80, 0x4040, 0xC000, 0x4000]
    let p := bfP [0, 2, 4, 6, 8, 10, 12, 14]
    let run (kind : SveBfArithKind) :=
      bfRun 128 p [(x 0, a), (x 2, b)] (bfPredInstr kind 1 (x 0) (x 2))
    let sub := run .sub
    let mul := run .mul
    let mx := run .max
    let mn := run .min
    let mxnm := run .maxnm
    let mnnm := run .minnm
    bfLanes (sub.sve.getZ (x 0)) 8 =
      [0x3F80, 0xBF80, 0x4080, 0, 0x3F80, 0xBF80, 0x4080, 0] ∧
    bfLanes (mul.sve.getZ (x 0)) 8 =
      [0x4000, 0x40C0, 0xC080, 0x4080, 0x4000, 0x40C0, 0xC080, 0x4080] ∧
    bfLanes (mx.sve.getZ (x 0)) 8 =
      [0x4000, 0x4040, 0x4000, 0x4000, 0x4000, 0x4040, 0x4000, 0x4000] ∧
    bfLanes (mn.sve.getZ (x 0)) 8 =
      [0x3F80, 0x4000, 0xC000, 0x4000, 0x3F80, 0x4000, 0xC000, 0x4000] ∧
    bfLanes (mxnm.sve.getZ (x 0)) 8 =
      [0x4000, 0x4040, 0x4000, 0x4000, 0x4000, 0x4040, 0x4000, 0x4000] ∧
    bfLanes (mnnm.sve.getZ (x 0)) 8 =
      [0x3F80, 0x4000, 0xC000, 0x4000, 0x3F80, 0x4000, 0xC000, 0x4000] := by
  native_decide
