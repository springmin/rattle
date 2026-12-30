-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_HBC hinted conditional branch BC.<cond> encoding/decoding and
    branch semantics; bit 4 distinguishes BC.<cond> from B.<cond> while the
    condition evaluation and target calculation are unchanged. -/

theorem hbc_encodings :
    encode (.bCond .eq 1 true) = 0x54000030 ∧
    encode (.bCond .ne 1 true) = 0x54000031 ∧
    encode (.bCond .eq 2 true) = 0x54000050 ∧
    encode (.bCond .ne 2 true) = 0x54000051 ∧
    encode (.bCond .hi 2 true) = 0x54000058 ∧
    encode (.bCond .eq 2 false) = 0x54000040 ∧
    encode (.bCond .ne 1 false) = 0x54000021 ∧
    decode? 0x54000030 = some (.bCond .eq 1 true) ∧
    decode? 0x54000050 = some (.bCond .eq 2 true) ∧
    decode? 0x54000051 = some (.bCond .ne 2 true) ∧
    decode? 0x54000058 = some (.bCond .hi 2 true) ∧
    decode? 0x54000040 = some (.bCond .eq 2 false) ∧
    decode? 0x54000021 = some (.bCond .ne 1 false) := by
  decide +kernel

def hbcState (cond : Cond) (imm19 : UInt32) (consistent : Bool)
    (flags : Flags) : State :=
  { pc := 0x2000
    flags := flags
    mem := Memory.zero.write32 0x2000 (encode (.bCond cond imm19 consistent)) }

def hbcRun (cond : Cond) (imm19 : UInt32) (consistent : Bool)
    (flags : Flags) : State :=
  match step (hbcState cond imm19 consistent flags) with
  | .running s' => s'
  | _ => {}

theorem hbc_branch_semantics :
    let takenEq := hbcRun .eq 2 true { z := true }
    let notTakenEq := hbcRun .eq 2 true { z := false }
    let notTakenNe := hbcRun .ne 2 true { z := true }
    let takenNe := hbcRun .ne 2 true { z := false }
    let takenHi := hbcRun .hi 2 true { c := true, z := false }
    let plainEq := hbcRun .eq 2 false { z := true }
    takenEq.pc = 0x2008 ∧
    notTakenEq.pc = 0x2004 ∧
    notTakenNe.pc = 0x2004 ∧
    takenNe.pc = 0x2008 ∧
    takenHi.pc = 0x2008 ∧
    plainEq.pc = 0x2008 ∧
    takenEq.pc != notTakenEq.pc ∧
    plainEq.pc = takenEq.pc := by
  native_decide
