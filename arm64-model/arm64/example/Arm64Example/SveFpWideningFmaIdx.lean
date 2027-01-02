-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FP16/BF16 widening indexed FMLALB/FMLALT/FMLSLB/FMLSLT:
    encodings, decode/encode round trips, bottom/top first-source selection,
    per-128-bit-segment halfword selection from Zm, add/subtract accumulation,
    and invalid index/register rejection. -/

def sfwiInstr (bf16 sub top : Bool) (index : UInt32)
    (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt
    (.sveFpWideningFmaIdx bf16 sub top index zda zn zm))))

def sfwiEncodingSamples : List (Instr × UInt32) :=
  [ (sfwiInstr false false false 3 (x 0) (x 1) (x 2), 0x64AA4820)
  , (sfwiInstr false false true 6 (x 3) (x 4) (x 5), 0x64BD4483)
  , (sfwiInstr false true false 7 (x 6) (x 7) (x 1), 0x64B968E6)
  , (sfwiInstr false true true 4 (x 8) (x 9) (x 2), 0x64B26528)
  , (sfwiInstr true false false 5 (x 10) (x 11) (x 3), 0x64F3496A)
  , (sfwiInstr true false true 1 (x 12) (x 13) (x 4), 0x64E44DAC)
  , (sfwiInstr true true false 0 (x 14) (x 15) (x 5), 0x64E561EE)
  , (sfwiInstr true true true 2 (x 16) (x 17) (x 6), 0x64EE6630)
  ]

theorem sve_fp_widening_fma_idx_encodings :
    sfwiEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sfwiInstr true true true 7 (x 31) (x 30) (x 7))) =
      some (sfwiInstr true true true 7 (x 31) (x 30) (x 7)) ∧
    encode (sfwiInstr false false false 8 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sfwiInstr true false false 0 (x 0) (x 1) (x 8)) = 0 := by
  decide +kernel

def sfwiZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sfwiLanes32 (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 32 i.val)

def sfwiRun (zda zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s := ({ vl := 128 } : SveState)
    let s := s.setZ (x 0) zda
    let s := s.setZ (x 1) zn
    let s := s.setZ (x 2) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sfwiSveUp (vals : List UInt64) : SveState :=
  let s := ({ vl := 128 } : SveState)
  let s := s.setZ (x 0) (sfwiZVec 32 [0, 0x3F800000, 0x40000000, 0x40400000])
  let s := s.setZ (x 1) (sfwiZVec 16 vals)
  s.setZ (x 2) (sfwiZVec 16 [0x3800, 0x3C00, 0x3E00, 0x4000,
                             0x4100, 0x4200, 0x4300, 0x4400])

def sfwiFp16Zn : ZReg :=
  sfwiZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
               0x4500, 0x4600, 0x4700, 0x4800]

def sfwiZda : ZReg :=
  sfwiZVec 32 [0, 0x3F800000, 0x40000000, 0x40400000]

def sfwiFp16Zm : ZReg :=
  sfwiZVec 16 [0x3800, 0x3C00, 0x3E00, 0x4000,
               0x4100, 0x4200, 0x4300, 0x4400]

def sfwiBf16Zn : ZReg :=
  sfwiZVec 16 [0x3F80, 0x4000, 0x4040, 0x4080,
               0x40A0, 0x40C0, 0x40E0, 0x4100]

def sfwiBf16Zm : ZReg :=
  sfwiZVec 16 [0x3F00, 0x3F80, 0x3FC0, 0x4000,
               0x4020, 0x4040, 0x4060, 0x4080]

theorem sve_fp_widening_fma_idx_semantics :
    let bAdd := sfwiRun sfwiZda sfwiFp16Zn sfwiFp16Zm
      (sfwiInstr false false false 3 (x 0) (x 1) (x 2))
    let tAdd := sfwiRun sfwiZda sfwiFp16Zn sfwiFp16Zm
      (sfwiInstr false false true 3 (x 0) (x 1) (x 2))
    let bSub := sfwiRun sfwiZda sfwiFp16Zn sfwiFp16Zm
      (sfwiInstr false true false 3 (x 0) (x 1) (x 2))
    let tSub := sfwiRun sfwiZda sfwiFp16Zn sfwiFp16Zm
      (sfwiInstr false true true 3 (x 0) (x 1) (x 2))
    let bfAdd := sfwiRun sfwiZda sfwiBf16Zn sfwiBf16Zm
      (sfwiInstr true false false 3 (x 0) (x 1) (x 2))
    let bfTSub := sfwiRun sfwiZda sfwiBf16Zn sfwiBf16Zm
      (sfwiInstr true true true 3 (x 0) (x 1) (x 2))
    bAdd.pc = 0x2004 ∧
    sfwiLanes32 (bAdd.sve.getZ (x 0)) 4 =
      [0x40000000, 0x40E00000, 0x41400000, 0x41880000] ∧
    sfwiLanes32 (tAdd.sve.getZ (x 0)) 4 =
      [0x40800000, 0x41100000, 0x41600000, 0x41980000] ∧
    sfwiLanes32 (bSub.sve.getZ (x 0)) 4 =
      [0xC0000000, 0xC0A00000, 0xC1000000, 0xC1300000] ∧
    sfwiLanes32 (tSub.sve.getZ (x 0)) 4 =
      [0xC0800000, 0xC0E00000, 0xC1200000, 0xC1500000] ∧
    sfwiLanes32 (bfAdd.sve.getZ (x 0)) 4 =
      [0x40000000, 0x40E00000, 0x41400000, 0x41880000] ∧
    sfwiLanes32 (bfTSub.sve.getZ (x 0)) 4 =
      [0xC0800000, 0xC0E00000, 0xC1200000, 0xC1500000] := by
  native_decide
