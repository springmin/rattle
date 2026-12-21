-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector vertical dot products SVDOT/UVDOT/SUVDOT/USVDOT
    (4-way 8/16-bit and 2-way 16-bit) and BFVDOT over ZA vector rows. -/

def vdInstr (kind : SmeVdotKind) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.vdot kind wv offset zn zm index)))

def vdEncodingSamples : List (Instr × UInt32) :=
  [ (vdInstr .svdot32 (x 9) 5 (x 12) (x 7) 2, 0xC157A9A5)
  , (vdInstr .uvdot32 (x 8) 0 (x 0) (x 15) 3, 0xC15F8C30)
  , (vdInstr .usvdot32 (x 11) 7 (x 28) (x 1) 1, 0xC151E7AF)
  , (vdInstr .suvdot32 (x 10) 1 (x 8) (x 14) 0, 0xC15EC139)
  , (vdInstr .svdot64 (x 8) 2 (x 4) (x 3) 1, 0xC1D38C8A)
  , (vdInstr .uvdot64 (x 11) 6 (x 20) (x 10) 0, 0xC1DAEA9E)
  , (vdInstr .svdot2 (x 9) 4 (x 14) (x 5) 3, 0xC1552DE4)
  , (vdInstr .uvdot2 (x 10) 0 (x 30) (x 0) 2, 0xC1504BF0)
  , (vdInstr .bfvdot (x 8) 3 (x 2) (x 4) 1, 0xC154045B)
  ]

theorem sme_vdot_encodings :
    vdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (vdInstr .suvdot32 (x 11) 7 (x 28) (x 15) 3)) =
      some (vdInstr .suvdot32 (x 11) 7 (x 28) (x 15) 3) ∧
    decode? (encode (vdInstr .uvdot64 (x 8) 0 (x 0) (x 0) 1)) =
      some (vdInstr .uvdot64 (x 8) 0 (x 0) (x 0) 1) ∧
    -- Wv register must be W8-W11
    encode (vdInstr .svdot32 (x 7) 0 (x 0) (x 0) 0) = 0 ∧
    encode (vdInstr .svdot32 (x 12) 0 (x 0) (x 0) 0) = 0 ∧
    -- offsets, Zm and Zg alignment/bounds
    encode (vdInstr .svdot32 (x 8) 8 (x 0) (x 0) 0) = 0 ∧
    encode (vdInstr .svdot32 (x 8) 0 (x 0) (x 16) 0) = 0 ∧
    encode (vdInstr .svdot32 (x 8) 0 (x 2) (x 0) 0) = 0 ∧
    encode (vdInstr .svdot32 (x 8) 0 (x 0) (x 0) 4) = 0 ∧
    encode (vdInstr .svdot64 (x 8) 0 (x 0) (x 0) 2) = 0 ∧
    encode (vdInstr .svdot2 (x 8) 0 (x 1) (x 0) 0) = 0 ∧
    encode (vdInstr .bfvdot (x 8) 0 (x 0) (x 0) 4) = 0 := by
  decide +kernel

def vdZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def vdSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def vdSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => vdSetRows (smeSetRow sme r v) rest

theorem sme_vdot_4way_8bit_semantics :
    let sve := vdSveFrom 128 (fun r =>
      match r with
      | 8 => vdZVec 8 (List.replicate 16 (0x01 : UInt64))
      | 9 => vdZVec 8 (List.replicate 16 (0x02 : UInt64))
      | 10 => vdZVec 8 (List.replicate 16 (0x80 : UInt64))
      | 11 => vdZVec 8 (List.replicate 16 (0xFF : UInt64))
      | 4 => vdZVec 8 [0, 0, 0, 0, 0, 0, 0, 0,
                       0x01, 0x02, 0xFF, 0xFE, 0, 0, 0, 0]
      | _ => ZReg.zero)
    let old := vdSetRows { sm := true, zaActive := true }
      [(1, vdZVec 32 [0x0000000A, 0, 0, 0]),
       (13, vdZVec 32 [0, 0, 0, 0x00000014])]
    let zero : SmeState := { sm := true, zaActive := true }
    let sv := smeVdotState .svdot32 128 3 2 8 4 2 sve old
    let uv := smeVdotState .uvdot32 128 3 2 8 4 2 sve zero
    let usv := smeVdotState .usvdot32 128 3 2 8 4 2 sve zero
    let suv := smeVdotState .suvdot32 128 3 2 8 4 2 sve zero
    (smeGetRow sv 1).getLane 32 0 = 0x00000091 ∧
    (smeGetRow sv 1).getLane 32 1 = 0x00000087 ∧
    (smeGetRow sv 5).getLane 32 0 = 0x00000087 ∧
    (smeGetRow sv 9).getLane 32 3 = 0x00000087 ∧
    (smeGetRow sv 13).getLane 32 0 = 0x00000087 ∧
    (smeGetRow sv 13).getLane 32 3 = 0x0000009B ∧
    (smeGetRow sv 0).getLane 32 0 = 0x00000000 ∧
    (smeGetRow uv 1).getLane 32 0 = 0x00017C87 ∧
    (smeGetRow uv 5).getLane 32 0 = 0x00017C87 ∧
    (smeGetRow uv 13).getLane 32 1 = 0x00017C87 ∧
    (smeGetRow uv 0).getLane 32 0 = 0x00000000 ∧
    (smeGetRow usv 1).getLane 32 0 = 0xFFFFFD87 ∧
    (smeGetRow usv 9).getLane 32 3 = 0xFFFFFD87 ∧
    (smeGetRow suv 1).getLane 32 0 = 0xFFFF7F87 ∧
    (smeGetRow suv 13).getLane 32 3 = 0xFFFF7F87 := by
  native_decide

theorem sme_vdot_2way_16bit_semantics :
    let sve := vdSveFrom 128 (fun r =>
      match r with
      | 4 => vdZVec 16 (List.replicate 8 (0x7FFF : UInt64))
      | 5 => vdZVec 16 (List.replicate 8 (0x8000 : UInt64))
      | 6 => vdZVec 16 [0, 0, 1, 2, 0, 0, 0, 0]
      | _ => ZReg.zero)
    let old := vdSetRows { sm := true, zaActive := true }
      [(3, vdZVec 32 [0x00000005, 0, 0, 0])]
    let sv := smeVdotState .svdot2 128 1 2 4 6 1 sve old
    let uv := smeVdotState .uvdot2 128 1 2 4 6 1 sve old
    (smeGetRow sv 3).getLane 32 0 = 0xFFFF8004 ∧
    (smeGetRow sv 3).getLane 32 1 = 0xFFFF7FFF ∧
    (smeGetRow sv 11).getLane 32 0 = 0xFFFF7FFF ∧
    (smeGetRow sv 0).getLane 32 0 = 0x00000000 ∧
    (smeGetRow uv 3).getLane 32 0 = 0x00018004 ∧
    (smeGetRow uv 3).getLane 32 1 = 0x00017FFF ∧
    (smeGetRow uv 11).getLane 32 0 = 0x00017FFF := by
  native_decide

theorem sme_vdot_4way_16bit_64_semantics :
    let sve := vdSveFrom 128 (fun r =>
      match r with
      | 12 => vdZVec 16 (List.replicate 8 (0x0001 : UInt64))
      | 13 => vdZVec 16 (List.replicate 8 (0x0002 : UInt64))
      | 14 => vdZVec 16 (List.replicate 8 (0xFFFF : UInt64))
      | 15 => vdZVec 16 (List.replicate 8 (0x8000 : UInt64))
      | 5 => vdZVec 16 [0, 0, 0, 0, 1, 2, 3, 4]
      | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let sv := smeVdotState .svdot64 128 2 1 12 5 1 sve zero
    let uv := smeVdotState .uvdot64 128 2 1 12 5 1 sve zero
    (smeGetRow sv 3).getLane 64 0 = 0xFFFFFFFFFFFE0002 ∧
    (smeGetRow sv 3).getLane 64 1 = 0xFFFFFFFFFFFE0002 ∧
    (smeGetRow sv 7).getLane 64 0 = 0xFFFFFFFFFFFE0002 ∧
    (smeGetRow sv 15).getLane 64 1 = 0xFFFFFFFFFFFE0002 ∧
    (smeGetRow sv 0).getLane 64 0 = 0x0000000000000000 ∧
    (smeGetRow uv 3).getLane 64 0 = 0x0000000000050002 ∧
    (smeGetRow uv 15).getLane 64 1 = 0x0000000000050002 := by
  native_decide

theorem sme_vdot_bfvdot_semantics :
    let sve := vdSveFrom 128 (fun r =>
      match r with
      | 4 => vdZVec 16 (List.replicate 8 (0x3F80 : UInt64))
      | 5 => vdZVec 16 (List.replicate 8 (0x4000 : UInt64))
      | 6 => vdZVec 16 [0x4000, 0x4000, 0x3F80, 0x3F80,
                          0x4000, 0x4000, 0x4000, 0x4000]
      | _ => ZReg.zero)
    let old := vdSetRows { sm := true, zaActive := true }
      [(0, vdZVec 32 [0x3F800000, 0, 0, 0]),
       (8, vdZVec 32 [0x40000000, 0, 0, 0])]
    let bf := smeVdotState .bfvdot 128 0 0 4 6 1 sve old
    (smeGetRow bf 0).getLane 32 0 = 0x40800000 ∧
    (smeGetRow bf 0).getLane 32 1 = 0x40400000 ∧
    (smeGetRow bf 0).getLane 32 2 = 0x40400000 ∧
    (smeGetRow bf 0).getLane 32 3 = 0x40400000 ∧
    (smeGetRow bf 8).getLane 32 0 = 0x40A00000 ∧
    (smeGetRow bf 8).getLane 32 1 = 0x40400000 ∧
    (smeGetRow bf 8).getLane 32 3 = 0x40400000 ∧
    (smeGetRow bf 4).getLane 32 0 = 0x00000000 := by
  native_decide

def vdRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_vdot_exec_semantics :
    let sve := vdSveFrom 128 (fun r =>
      match r with
      | 8 => vdZVec 8 (List.replicate 16 (0x01 : UInt64))
      | 9 => vdZVec 8 (List.replicate 16 (0x02 : UInt64))
      | 10 => vdZVec 8 (List.replicate 16 (0x80 : UInt64))
      | 11 => vdZVec 8 (List.replicate 16 (0xFF : UInt64))
      | 4 => vdZVec 8 [0, 0, 0, 0, 0, 0, 0, 0,
                       0x01, 0x02, 0xFF, 0xFE, 0, 0, 0, 0]
      | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let s0 : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := vdRun s0 (vdInstr .svdot32 (x 8) 2 (x 8) (x 4) 2)
    r.pc = 0x2004 ∧
    (smeGetRow r.sme 2).getLane 32 0 = 0x00000087 ∧
    (smeGetRow r.sme 14).getLane 32 3 = 0x00000087 ∧
    (smeGetRow r.sme 0).getLane 32 0 = 0x00000000 := by
  native_decide

def vdSystemState (sm za : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_vdot_system_access :
    let opInt := .smeZtOp (.vdot .svdot32 (x 8) 0 (x 8) (x 4) 0)
    let opBf := .smeZtOp (.vdot .bfvdot (x 8) 0 (x 4) (x 6) 0)
    accessTrapOfMisc? (vdSystemState false true 0x03330000) opInt =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (vdSystemState true false 0x03330000) opInt =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (vdSystemState true true 0) opInt =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (vdSystemState true true 0x03330000) opInt = none ∧
    accessTrapOfMisc? (vdSystemState false true 0x03330000) opBf =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (vdSystemState true false 0x03330000) opBf =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (vdSystemState true true 0x03330000) opBf = none := by
  native_decide
