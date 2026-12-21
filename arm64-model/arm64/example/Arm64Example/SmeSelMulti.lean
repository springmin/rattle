-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector SEL and predicate-as-counter conversion. -/

theorem sme_ptrue_counter_encodes :
    encode (.vFp (.misc (.svePtrue true 8 0 8))) = 0x25207810 ∧
    encode (.vFp (.misc (.svePtrue true 16 0 15))) = 0x25607817 ∧
    encode (.vFp (.misc (.svePtrue true 32 0 10))) = 0x25A07812 ∧
    encode (.vFp (.misc (.svePtrue true 64 0 12))) = 0x25E07814 ∧
    encode (.vFp (.misc (.svePtrue false 32 31 0))) = 0x2598E3E0 := by
  decide +kernel

theorem sme_ptrue_counter_roundtrip :
    decode? (encode (.vFp (.misc (.svePtrue true 8 0 8)))) =
      some (.vFp (.misc (.svePtrue true 8 0 8))) ∧
    decode? (encode (.vFp (.misc (.svePtrue true 16 0 15)))) =
      some (.vFp (.misc (.svePtrue true 16 0 15))) ∧
    decode? (encode (.vFp (.misc (.svePtrue true 64 0 12)))) =
      some (.vFp (.misc (.svePtrue true 64 0 12))) ∧
    decode? (encode (.vFp (.misc (.svePtrue false 8 31 3)))) =
      some (.vFp (.misc (.svePtrue false 8 31 3))) := by
  decide +kernel

theorem sme_sel_multi_encodes :
    encode (.vFp (.misc (.sveSel (.multi 8 2 8 (x 0) (x 2) (x 4))))) =
      0xC1248040 ∧
    encode (.vFp (.misc (.sveSel (.multi 32 2 12 (x 6) (x 10) (x 14))))) =
      0xC1AE9146 ∧
    encode (.vFp (.misc (.sveSel (.multi 16 4 11 (x 0) (x 4) (x 8))))) =
      0xC1698C80 ∧
    encode (.vFp (.misc (.sveSel (.multi 64 4 15 (x 4) (x 8) (x 12))))) =
      0xC1ED9D04 ∧
    encode (.vFp (.misc (.sveSel (.single 32 3 (x 5) (x 10) (x 20))))) =
      0x05B4CD45 := by
  decide +kernel

theorem sme_sel_multi_roundtrip :
    decode? (encode (.vFp (.misc (.sveSel (.multi 8 2 8 (x 0) (x 2) (x 4)))))) =
      some (.vFp (.misc (.sveSel (.multi 8 2 8 (x 0) (x 2) (x 4))))) ∧
    decode? (encode (.vFp (.misc (.sveSel (.multi 32 2 12 (x 6) (x 10) (x 14)))))) =
      some (.vFp (.misc (.sveSel (.multi 32 2 12 (x 6) (x 10) (x 14))))) ∧
    decode? (encode (.vFp (.misc (.sveSel (.multi 16 4 11 (x 0) (x 4) (x 8)))))) =
      some (.vFp (.misc (.sveSel (.multi 16 4 11 (x 0) (x 4) (x 8))))) ∧
    decode? (encode (.vFp (.misc (.sveSel (.multi 64 4 15 (x 4) (x 8) (x 12)))))) =
      some (.vFp (.misc (.sveSel (.multi 64 4 15 (x 4) (x 8) (x 12))))) ∧
    decode? (encode (.vFp (.misc (.sveSel (.single 8 5 (x 1) (x 2) (x 3)))))) =
      some (.vFp (.misc (.sveSel (.single 8 5 (x 1) (x 2) (x 3))))) := by
  decide +kernel

theorem sme_encode_pred_count_values :
    encodePredCount 8 16 16 false = 0x8001 ∧
    encodePredCount 16 8 8 false = 0x8002 ∧
    encodePredCount 32 4 4 false = 0x8004 ∧
    encodePredCount 64 2 2 false = 0x8008 ∧
    encodePredCount 8 16 5 false = 0x000B ∧
    encodePredCount 16 8 3 false = 0x000E ∧
    encodePredCount 32 4 2 false = 0x0014 ∧
    encodePredCount 64 2 1 false = 0x0018 ∧
    encodePredCount 8 16 1 true = 0x801F ∧
    encodePredCount 8 16 15 true = 0x8003 ∧
    encodePredCount 8 16 0 false = 0 ∧
    encodePredCount 8 16 16 true = 0x8001 := by
  decide +kernel

theorem sme_counter_partial_and_invert :
    let raw5 := encodePredCount 8 16 5 false
    let inv := encodePredCount 8 16 1 true
    counterToPredicateActive raw5 128 8 0 = true ∧
    counterToPredicateActive raw5 128 8 4 = true ∧
    counterToPredicateActive raw5 128 8 5 = false ∧
    counterToPredicateActive raw5 128 8 31 = false ∧
    counterToPredicateActive inv 128 8 0 = false ∧
    counterToPredicateActive inv 128 8 14 = false ∧
    counterToPredicateActive inv 128 8 15 = true ∧
    counterToPredicateActive inv 128 8 16 = true ∧
    counterToPredicateActive 0 128 8 0 = false ∧
    counterToPredicateActive 0x8001 128 16 7 = true ∧
    counterToPredicateActive 0x8001 128 64 1 = true := by
  decide +kernel

theorem sme_counter_cross_element_sizes :
    let raw64 := encodePredCount 64 2 1 false
    let raw8 := encodePredCount 8 64 14 false
    counterToPredicateActive raw64 128 8 0 = true ∧
    counterToPredicateActive raw64 128 8 7 = true ∧
    counterToPredicateActive raw64 128 8 8 = false ∧
    counterToPredicateActive raw64 128 32 0 = true ∧
    counterToPredicateActive raw64 128 32 1 = true ∧
    counterToPredicateActive raw64 128 32 2 = false ∧
    counterToPredicateActive raw8 128 64 0 = true ∧
    counterToPredicateActive raw8 128 64 1 = true ∧
    counterToPredicateActive raw8 128 64 2 = false := by
  decide +kernel

def selZl : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => selZl (i + 1) vs (acc.setLane 8 i v)

def selV (vs : List UInt64) : ZReg := selZl 0 vs ZReg.zero

def selZ16 (base : UInt64) : ZReg :=
  selV [base, base+1, base+2, base+3, base+4, base+5, base+6, base+7,
        base+8, base+9, base+10, base+11, base+12, base+13, base+14, base+15]

def selZ8U16 (base : UInt64) : ZReg :=
  selZl 6 [base, base+1, base+2, base+3, base+4, base+5, base+6, base+7]
    (ZReg.zero.setLane 16 5 (base + 8))

def selBaseSve : SveState :=
  { vl := 128, p := fun _ => PReg.zero,
    z := fun j =>
      if j = (x 2) then selZ16 0x10
      else if j = (x 3) then selZ16 0x40
      else if j = (x 4) then selZ16 0x80
      else if j = (x 5) then selZ16 0xC0
      else if j = (x 12) then selZ16 0x30
      else if j = (x 13) then selZ16 0x50
      else if j = (x 14) then selZ16 0x70
      else if j = (x 15) then selZ16 0x90
      else ZReg.zero }

theorem sme_sel_multi_2reg_semantics :
    let raw := encodePredCount 8 16 5 false
    let s := sveSelMultiState 8 2 128 raw (x 8) (x 2) (x 4) selBaseSve
    (s.getZ (x 8)).getLane 8 0 = 0x10 ∧
    (s.getZ (x 8)).getLane 8 4 = 0x14 ∧
    (s.getZ (x 8)).getLane 8 5 = 0x85 ∧
    (s.getZ (x 8)).getLane 8 15 = 0x8F ∧
    (s.getZ (x 9)).getLane 8 0 = 0xC0 ∧
    (s.getZ (x 9)).getLane 8 15 = 0xCF := by
  native_decide

theorem sme_sel_multi_2reg_invert_semantics :
    let raw := encodePredCount 8 16 1 true
    let s := sveSelMultiState 8 2 128 raw (x 10) (x 2) (x 4) selBaseSve
    (s.getZ (x 10)).getLane 8 0 = 0x80 ∧
    (s.getZ (x 10)).getLane 8 14 = 0x8E ∧
    (s.getZ (x 10)).getLane 8 15 = 0x1F ∧
    (s.getZ (x 11)).getLane 8 0 = 0x40 ∧
    (s.getZ (x 11)).getLane 8 15 = 0x4F := by
  native_decide

theorem sme_sel_multi_4reg_semantics :
    let raw := encodePredCount 16 32 17 false
    let s := sveSelMultiState 16 4 128 raw (x 4) (x 2) (x 12) selBaseSve
    (s.getZ (x 4)).getLane 16 0 = 0x1110 ∧
    (s.getZ (x 4)).getLane 16 7 = 0x1F1E ∧
    (s.getZ (x 5)).getLane 16 0 = 0x4140 ∧
    (s.getZ (x 5)).getLane 16 7 = 0x4F4E ∧
    (s.getZ (x 6)).getLane 16 0 = 0x8180 ∧
    (s.getZ (x 6)).getLane 16 1 = 0x7372 ∧
    (s.getZ (x 6)).getLane 16 7 = 0x7F7E ∧
    (s.getZ (x 7)).getLane 16 0 = 0x9190 ∧
    (s.getZ (x 7)).getLane 16 7 = 0x9F9E := by
  native_decide

def smeSelExecState : State :=
  { pc := 0x2000
    sve := (selBaseSve.setP 8 (PReg.zero.setWord 0 0x000B)) }

theorem sme_sel_multi_exec :
    let s := match exec smeSelExecState
        (.vFp (.misc (.sveSel (.multi 8 2 8 (x 8) (x 2) (x 4))))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 8)).getLane 8 0 = 0x10 ∧
    (s.sve.getZ (x 8)).getLane 8 5 = 0x85 ∧
    (s.sve.getZ (x 9)).getLane 8 0 = 0xC0 ∧
    (s.sve.getZ (x 9)).getLane 8 15 = 0xCF ∧
    (s.sve.getZ (x 2)).getLane 8 0 = 0x10 := by
  native_decide

def smePtrueCounterExecState : State :=
  { pc := 0x4000, sve := { vl := 128 } }

theorem sme_ptrue_counter_exec :
    let s1 := match exec smePtrueCounterExecState
        (.vFp (.misc (.svePtrue true 8 0 8))) with
      | .running s => s
      | _ => {}
    let s2 := match exec smePtrueCounterExecState
        (.vFp (.misc (.svePtrue true 64 0 12))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x4004 ∧
    (s1.sve.getP 8).getWord 0 = 0x8001 ∧
    (s2.sve.getP 12).getWord 0 = 0x8008 := by
  native_decide
