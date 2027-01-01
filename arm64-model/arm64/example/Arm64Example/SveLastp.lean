-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2p2 LASTP scalar index of last active true predicate element:
    encodings for B/H/S/D, decode/encode round trips, governing-predicate
    masking, element-size lane indexing and -1 result when none match. -/

def sveLastpInstr (bits : UInt32) (xd : Reg) (pg pn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveLastp bits xd pg pn)))

theorem sve_lastp_encodings :
    encode (sveLastpInstr 8 (x 0) 1 2) = 0x25228440 ∧
    decode? 0x25228440 = some (sveLastpInstr 8 (x 0) 1 2) ∧
    encode (sveLastpInstr 16 (x 5) 10 11) = 0x2562A965 ∧
    decode? 0x2562A965 = some (sveLastpInstr 16 (x 5) 10 11) ∧
    encode (sveLastpInstr 64 (x 30) 15 14) = 0x25E2BDDE ∧
    decode? 0x25E2BDDE = some (sveLastpInstr 64 (x 30) 15 14) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def sveLastpRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sveLastpState : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 8, 12])   -- 32-bit active lanes 0,2,3
    let s := s.setP 2 (mkP [0, 4, 12])   -- true lanes 0,1,3 => last 3
    let s := s.setP 3 (mkP [4])          -- true only inactive lane 1 => none
    let s := s.setP 4 (mkP [2, 15])      -- 8-bit lanes true 2 and 15
    let s := s.setP 5 (mkP [0, 2, 5, 15])
    s
  { pc := 0x2000, sve := sve }

theorem sve_lastp_semantics :
    let r1 := sveLastpRun sveLastpState (sveLastpInstr 32 (x 0) 1 2)
    let r2 := sveLastpRun sveLastpState (sveLastpInstr 32 (x 1) 1 3)
    let r3 := sveLastpRun sveLastpState (sveLastpInstr 8 (x 2) 5 4)
    r1.getReg (x 0) = 3 ∧
    r2.getReg (x 1) = 0xFFFFFFFFFFFFFFFF ∧
    r3.getReg (x 2) = 15 ∧
    r1.pc = 0x2004 := by
  native_decide
