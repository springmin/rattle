-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1/SME2 predicate-as-counter CNTP/PEXT/WHILE instructions. -/

theorem sme_pred_count_encodes :
    encode (.vFp (.misc (.svePredCount (.cntpCounter 8 (x 0) 8 2)))) =
      0x25208300 ∧
    encode (.vFp (.misc (.svePredCount (.cntpCounter 32 (x 5) 12 4)))) =
      0x25A08785 ∧
    encode (.vFp (.misc (.svePredCount (.pext 8 3 8 0 false)))) =
      0x25207013 ∧
    encode (.vFp (.misc (.svePredCount (.pext 32 5 12 2 false)))) =
      0x25A07295 ∧
    encode (.vFp (.misc (.svePredCount (.pext 8 4 10 1 true)))) =
      0x25207554 ∧
    encode (.vFp (.misc (.svePredCount
      (.whileCounter true true true 8 2 8 (x 1) (x 2))))) = 0x25224438 ∧
    encode (.vFp (.misc (.svePredCount
      (.whileCounter false false false 64 4 15 (x 7) (x 9))))) = 0x25E968F7 ∧
    encode (.vFp (.misc (.svePredCount
      (.whileCounter true false false 32 2 10 (x 3) (x 4))))) = 0x25A44072 ∧
    encode (.vFp (.misc (.svePredCount
      (.whileCounter false true true 16 4 12 (x 5) (x 6))))) = 0x25666CBC ∧
    encode (.vFp (.misc (.svePredCount (.cntp 8 (x 5) 3 10)))) =
      0x25208D45 := by
  decide +kernel

theorem sme_pred_count_roundtrip :
    decode? (encode (.vFp (.misc (.svePredCount (.cntpCounter 8 (x 0) 8 2))))) =
      some (.vFp (.misc (.svePredCount (.cntpCounter 8 (x 0) 8 2)))) ∧
    decode? (encode (.vFp (.misc (.svePredCount (.cntpCounter 32 (x 5) 12 4))))) =
      some (.vFp (.misc (.svePredCount (.cntpCounter 32 (x 5) 12 4)))) ∧
    decode? (encode (.vFp (.misc (.svePredCount (.pext 8 3 8 0 false))))) =
      some (.vFp (.misc (.svePredCount (.pext 8 3 8 0 false)))) ∧
    decode? (encode (.vFp (.misc (.svePredCount (.pext 32 5 12 2 false))))) =
      some (.vFp (.misc (.svePredCount (.pext 32 5 12 2 false)))) ∧
    decode? (encode (.vFp (.misc (.svePredCount (.pext 8 4 10 1 true))))) =
      some (.vFp (.misc (.svePredCount (.pext 8 4 10 1 true)))) ∧
    decode? (encode (.vFp (.misc (.svePredCount
      (.whileCounter true true true 8 2 8 (x 1) (x 2)))))) =
      some (.vFp (.misc (.svePredCount
        (.whileCounter true true true 8 2 8 (x 1) (x 2))))) ∧
    decode? (encode (.vFp (.misc (.svePredCount
      (.whileCounter false false false 64 4 15 (x 7) (x 9)))))) =
      some (.vFp (.misc (.svePredCount
        (.whileCounter false false false 64 4 15 (x 7) (x 9))))) ∧
    decode? (encode (.vFp (.misc (.svePredCount
      (.whileCounter false true true 16 4 12 (x 5) (x 6)))))) =
      some (.vFp (.misc (.svePredCount
        (.whileCounter false true true 16 4 12 (x 5) (x 6))))) := by
  decide +kernel

theorem sme_cntp_counter_semantics :
    let partialRaw := encodePredCount 8 64 5 false
    let inv := 0x801F
    let raw64 := encodePredCount 64 2 1 false
    sveCntpCounterVal 8 128 2 partialRaw = 5 ∧
    sveCntpCounterVal 8 128 4 partialRaw = 5 ∧
    sveCntpCounterVal 8 128 2 inv = 17 ∧
    sveCntpCounterVal 8 128 4 inv = 49 ∧
    sveCntpCounterVal 32 128 2 raw64 = 2 ∧
    sveCntpCounterVal 32 128 4 raw64 = 2 ∧
    sveCntpCounterVal 8 128 4 0 = 0 := by
  decide +kernel

theorem sme_pext_single_semantics :
    let raw := encodePredCount 8 64 20 false
    let inv := 0x801F
    let raw64 := encodePredCount 64 2 1 false
    (svePextMask 8 128 0 raw).getWord 0 = 0xFFFF ∧
    (svePextMask 8 128 1 raw).getWord 0 = 0x000F ∧
    (svePextMask 8 128 2 raw).getWord 0 = 0 ∧
    (svePextMask 8 128 3 raw).getWord 0 = 0 ∧
    (svePextMask 8 128 0 inv).getWord 0 = 0x8000 ∧
    (svePextMask 8 128 1 inv).getWord 0 = 0xFFFF ∧
    (svePextMask 8 128 2 inv).getWord 0 = 0xFFFF ∧
    (svePextMask 32 128 0 raw64).getBit 0 = true ∧
    (svePextMask 32 128 0 raw64).getBit 4 = true ∧
    (svePextMask 32 128 0 raw64).getBit 8 = false ∧
    (svePextMask 32 128 0 raw64).getBit 12 = false := by
  decide +kernel

theorem sme_while_counter_counts :
    sveWhileCounterCount true false true 5 9 32 = 4 ∧
    sveWhileCounterCount true true true 5 5 32 = 1 ∧
    sveWhileCounterCount true false false 10 6 8 = 4 ∧
    sveWhileCounterCount true true false 10 6 8 = 5 ∧
    sveWhileCounterCount false false true 0xFFFFFFFFFFFFFFFF 1 4 = 0 ∧
    sveWhileCounterCount false true true 0 0 4 = 1 ∧
    sveWhileCounterCount false false false 0 5 4 = 0 ∧
    sveWhileCounterCount false true false 0xFFFFFFFFFFFFFFFF 0x8000000000000000 3 = 3 ∧
    sveWhileCounterCount true false false 0xFFFFFFFFFFFFFFFF 0 3 = 0 := by
  decide +kernel

theorem sme_pred_count_flags :
    svePredCountFlags 8 0 false = ({ n := false, z := true, c := true, v := false } : Flags) ∧
    svePredCountFlags 8 3 false = ({ n := true, z := false, c := true, v := false } : Flags) ∧
    svePredCountFlags 8 8 false = ({ n := true, z := false, c := false, v := false } : Flags) ∧
    svePredCountFlags 8 0 true = ({ n := false, z := true, c := false, v := false } : Flags) ∧
    svePredCountFlags 8 3 true = ({ n := false, z := false, c := true, v := false } : Flags) ∧
    svePredCountFlags 8 8 true = ({ n := true, z := false, c := true, v := false } : Flags) := by
  decide +kernel

def smeCntpExecState (pn : Nat) (raw : UInt64) : State :=
  { pc := 0x2000
    sve := ({ vl := 128 } : SveState).setP pn (PReg.zero.setWord 0 raw) }

theorem sme_cntp_counter_exec :
    let s1 := match exec (smeCntpExecState 8 0x801F)
        (.vFp (.misc (.svePredCount (.cntpCounter 8 (x 0) 8 2)))) with
      | .running s => s
      | _ => {}
    let s2 := match exec (smeCntpExecState 8 0x801F)
        (.vFp (.misc (.svePredCount (.cntpCounter 8 (x 3) 8 4)))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x2004 ∧ s1.getReg (x 0) = 17 ∧
    s2.pc = 0x2004 ∧ s2.getReg (x 3) = 49 := by
  native_decide

theorem sme_pext_exec :
    let raw := encodePredCount 8 64 20 false
    let s := match exec (smeCntpExecState 8 raw)
        (.vFp (.misc (.svePredCount (.pext 8 9 8 1 false)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧ (s.sve.getP 9).getWord 0 = 0x000F ∧
    (s.sve.getP 8).getWord 0 = raw := by
  native_decide

theorem sme_pext_pair_exec :
    let raw := encodePredCount 8 64 20 false
    let s := match exec (smeCntpExecState 8 raw)
        (.vFp (.misc (.svePredCount (.pext 8 15 8 0 true)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 15).getWord 0 = 0xFFFF ∧
    (s.sve.getP 0).getWord 0 = 0x000F := by
  native_decide

theorem sme_pext_pair_vl256_exec :
    let raw := encodePredCount 8 128 70 false
    let st : State :=
      { pc := 0x2000
        sve := ({ vl := 256 } : SveState).setP 8 (PReg.zero.setWord 0 raw) }
    let s := match exec st
        (.vFp (.misc (.svePredCount (.pext 8 15 8 1 true)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 15).getWord 0 = 0x003F ∧
    (s.sve.getP 0).getWord 0 = 0 := by
  native_decide

def smeWhileExecState (vl : Nat) (rnVal rmVal : UInt64) : State :=
  { pc := 0x2000
    sve := ({ vl := vl } : SveState)
    regs := (RegFile.zero.set (x 1) rnVal).set (x 2) rmVal }

theorem sme_while_counter_exec_le :
    let s := match exec (smeWhileExecState 128 5 9)
        (.vFp (.misc (.svePredCount
          (.whileCounter true true true 8 2 8 (x 1) (x 2))))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 8).getWord 0 = encodePredCount 8 32 5 false ∧
    s.flags = ({ n := true, z := false, c := true, v := false } : Flags) := by
  native_decide

theorem sme_while_counter_exec_gt :
    let s := match exec (smeWhileExecState 128 10 6)
        (.vFp (.misc (.svePredCount
          (.whileCounter true false false 32 2 10 (x 1) (x 2))))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 10).getWord 0 = encodePredCount 32 8 4 true ∧
    s.flags = ({ n := false, z := false, c := true, v := false } : Flags) := by
  native_decide

theorem sme_while_counter_exec_unsigned_zero :
    let s := match exec (smeWhileExecState 128 0xFFFFFFFFFFFFFFFF 1)
        (.vFp (.misc (.svePredCount
          (.whileCounter false false true 8 2 8 (x 1) (x 2))))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 8).getWord 0 = 0 ∧
    s.flags = ({ n := false, z := true, c := true, v := false } : Flags) := by
  native_decide

theorem sme_while_counter_exec_all_true :
    let s := match exec (smeWhileExecState 128 0 63)
        (.vFp (.misc (.svePredCount
          (.whileCounter false true true 8 4 8 (x 1) (x 2))))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getP 8).getWord 0 = 0x8001 ∧
    s.flags = ({ n := true, z := false, c := false, v := false } : Flags) := by
  native_decide
