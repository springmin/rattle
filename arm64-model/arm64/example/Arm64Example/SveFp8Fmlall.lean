-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FEAT_FP8FMA FMLALLBB/BT/TB/TT vector and indexed forms:
    encodings, decode/encode round trips, per-32-bit-container byte
    selection, indexed 128-bit segment byte selection, VL=256 segment
    addressing, FPMR format/scaling propagation and invalid field rejection. -/

def sffInstr (sel : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveFp8Fmlall sel zda zn zm))))

def sffIdxInstr (sel : UInt32) (zda zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveFp8FmlallIdx sel zda zn zm index))))

def sffEncodingSamples : List (Instr × UInt32) :=
  [ (sffInstr 0 (x 0) (x 1) (x 2), 0x64228820)
  , (sffInstr 1 (x 3) (x 4) (x 5), 0x64259883)
  , (sffInstr 2 (x 6) (x 7) (x 8), 0x6428A8E6)
  , (sffInstr 3 (x 9) (x 10) (x 11), 0x642BB949)
  , (sffIdxInstr 0 (x 0) (x 1) (x 2) 0, 0x6422C020)
  , (sffIdxInstr 1 (x 3) (x 4) (x 5) 5, 0x646DC483)
  , (sffIdxInstr 2 (x 6) (x 7) (x 5) 10, 0x64B5C8E6)
  , (sffIdxInstr 3 (x 9) (x 10) (x 7) 15, 0x64FFCD49)
  ]

theorem sve_fp8_fmlall_encodings :
    sffEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sffInstr 1 (x 31) (x 30) (x 29))) =
      some (sffInstr 1 (x 31) (x 30) (x 29)) ∧
    decode? (encode (sffIdxInstr 2 (x 31) (x 30) (x 7) 15)) =
      some (sffIdxInstr 2 (x 31) (x 30) (x 7) 15) ∧
    encode (sffInstr 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sffIdxInstr 0 (x 0) (x 1) (x 8) 0) = 0 ∧
    encode (sffIdxInstr 0 (x 0) (x 1) (x 2) 16) = 0 := by
  decide +kernel

def sffZ8 (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 8 i v)
  go 0 vals ZReg.zero

def sffZ32 (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 32 i v)
  go 0 vals ZReg.zero

def sffLanes32 (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 32 i.val)

def sffRun (vl : Nat) (fpmr : UInt64) (zda zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s := ({ vl := vl } : SveState)
    let s := s.setZ (x 0) zda
    let s := s.setZ (x 1) zn
    let s := s.setZ (x 2) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, fpmr := fpmr, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sffBytes : List UInt64 :=
  [0x3C, 0x40, 0x42, 0x44, 0x3C, 0x40, 0x42, 0x44,
   0x3C, 0x40, 0x42, 0x44, 0x3C, 0x40, 0x42, 0x44]

def sffZn : ZReg := sffZ8 sffBytes

def sffZmVec : ZReg := sffZ8 (List.replicate 16 0x3C)

def sffZda : ZReg :=
  sffZ32 [0x00000000, 0x3F800000, 0x40000000, 0x40400000]

theorem sve_fp8_fmlall_vector_semantics :
    let bb := sffRun 128 0 sffZda sffZn sffZmVec (sffInstr 0 (x 0) (x 1) (x 2))
    let bt := sffRun 128 0 sffZda sffZn sffZmVec (sffInstr 1 (x 0) (x 1) (x 2))
    let tb := sffRun 128 0 sffZda sffZn sffZmVec (sffInstr 2 (x 0) (x 1) (x 2))
    let tt := sffRun 128 0 sffZda sffZn sffZmVec (sffInstr 3 (x 0) (x 1) (x 2))
    let scaled := sffRun 128 ((1 : UInt64) <<< 16) sffZda sffZn sffZmVec
      (sffInstr 0 (x 0) (x 1) (x 2))
    bb.pc = 0x2004 ∧
    sffLanes32 (bb.sve.getZ (x 0)) 4 =
      [0x3F800000, 0x40000000, 0x40400000, 0x40800000] ∧
    sffLanes32 (bt.sve.getZ (x 0)) 4 =
      [0x40000000, 0x40400000, 0x40800000, 0x40A00000] ∧
    sffLanes32 (tb.sve.getZ (x 0)) 4 =
      [0x40400000, 0x40800000, 0x40A00000, 0x40C00000] ∧
    sffLanes32 (tt.sve.getZ (x 0)) 4 =
      [0x40800000, 0x40A00000, 0x40C00000, 0x40E00000] ∧
    sffLanes32 (scaled.sve.getZ (x 0)) 4 =
      [0x3F000000, 0x3FC00000, 0x40200000, 0x40600000] := by
  native_decide

def sffZmIdx : ZReg :=
  sffZ8 [0x3C, 0x3C, 0x3C, 0x3C, 0x3C, 0x40, 0x3C, 0x3C,
         0x3C, 0x3C, 0x3C, 0x3C, 0x3C, 0x3C, 0x3C, 0x3C]

theorem sve_fp8_fmlall_idx_semantics :
    let bb := sffRun 128 0 sffZda sffZn sffZmIdx
      (sffIdxInstr 0 (x 0) (x 1) (x 2) 5)
    let tt := sffRun 128 0 sffZda sffZn sffZmIdx
      (sffIdxInstr 3 (x 0) (x 1) (x 2) 5)
    sffLanes32 (bb.sve.getZ (x 0)) 4 =
      [0x40000000, 0x40400000, 0x40800000, 0x40A00000] ∧
    sffLanes32 (tt.sve.getZ (x 0)) 4 =
      [0x41000000, 0x41100000, 0x41200000, 0x41300000] := by
  native_decide

def sffZmSeg : ZReg :=
  sffZ8 [0x3C, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0x40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sve_fp8_fmlall_vl256_segment_semantics :
    let zn := sffZ8 (List.replicate 32 0x3C)
    let r := sffRun 256 0 (sffZ32 (List.replicate 8 0)) zn sffZmSeg
      (sffIdxInstr 0 (x 0) (x 1) (x 2) 0)
    sffLanes32 (r.sve.getZ (x 0)) 8 =
      [0x3F800000, 0x3F800000, 0x3F800000, 0x3F800000,
       0x40000000, 0x40000000, 0x40000000, 0x40000000] := by
  native_decide
