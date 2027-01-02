-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2p2 FIRSTP scalar index of first active and true predicate element:
    encodings, decode/encode round trips, governing-predicate masking,
    element-size lane indexing, first-match selection and -1 when none. -/

def sveFirstpInstr (bits : UInt32) (xd : Reg) (pg pn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFirstp bits xd pg pn)))

theorem sve_firstp_encodings :
    encode (sveFirstpInstr 8 (x 0) 1 2) = 0x25218440 ∧
    decode? 0x25218440 = some (sveFirstpInstr 8 (x 0) 1 2) ∧
    encode (sveFirstpInstr 16 (x 5) 10 11) = 0x2561A965 ∧
    decode? 0x2561A965 = some (sveFirstpInstr 16 (x 5) 10 11) ∧
    encode (sveFirstpInstr 64 (x 30) 15 14) = 0x25E1BDDE ∧
    decode? 0x25E1BDDE = some (sveFirstpInstr 64 (x 30) 15 14) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def sveFirstpRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sveFirstpState : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 4])   -- 32-bit active lanes 0,1
    let s := s.setP 2 (mkP [4, 8])   -- 32-bit true lanes 1,2 => first 1
    let s := s.setP 3 (mkP [0])      -- active lane 0 only
    let s := s.setP 4 (mkP [4])      -- true lane 1 only => none
    let s := s.setP 5 (mkP [2, 5, 15])
    let s := s.setP 6 (mkP [5, 15])  -- 8-bit intersection 5,15 => first 5
    s
  { pc := 0x2000, sve := sve }

theorem sve_firstp_semantics :
    let r1 := sveFirstpRun sveFirstpState (sveFirstpInstr 32 (x 0) 1 2)
    let r2 := sveFirstpRun sveFirstpState (sveFirstpInstr 32 (x 1) 3 4)
    let r3 := sveFirstpRun sveFirstpState (sveFirstpInstr 8 (x 2) 5 6)
    r1.getReg (x 0) = 1 ∧
    r2.getReg (x 1) = 0xFFFFFFFFFFFFFFFF ∧
    r3.getReg (x 2) = 5 ∧
    r1.pc = 0x2004 := by
  native_decide
