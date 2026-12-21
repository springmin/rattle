-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FVDOT (FP16 to FP32): multi-vector half-precision vertical dot
    product by indexed element to single-precision. -/

def fvhInstr (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.fvdot .f16f32 wv offset zn zm index)))

def fvhEncodingSamples : List (Instr × UInt32) :=
  [ (fvhInstr (x 8) 0 (x 0) (x 4) 0, 0xC1540008)
  , (fvhInstr (x 11) 7 (x 30) (x 15) 3, 0xC15F6FCF)
  , (fvhInstr (x 10) 5 (x 12) (x 7) 2, 0xC157498D)
  ]

theorem sme_fvdot_f16_encodings :
    fvhEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fvhInstr (x 9) 3 (x 16) (x 11) 1)) =
      some (fvhInstr (x 9) 3 (x 16) (x 11) 1) := by
  decide +kernel

def fvhZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fvhSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fvhSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => fvhSetRows (smeSetRow sme r v) rest

theorem sme_fvdot_f16_semantics :
    let sve : SveState :=
      fvhSveFrom 128 (fun r =>
        match r with
        | 0 => fvhZVec 16 [0x3C00, 0x4200, 0, 0, 0, 0, 0, 0]
        | 1 => fvhZVec 16 [0x4000, 0x4400, 0, 0, 0, 0, 0, 0]
        | 4 => fvhZVec 16 [0x4000, 0x3C00, 0x3C00, 0x4000, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old : SmeState :=
      fvhSetRows { sm := true, zaActive := true }
        [(0, fvhZVec 32 [0x40400000, 0, 0, 0]),
         (4, fvhZVec 32 [0x40A00000, 0, 0, 0])]
    let i0 := smeFvdotState .f16f32 128 0 0 0 4 0 0 sve old
    let i1 := smeFvdotState .f16f32 128 0 0 0 4 1 0 sve old
    let win := smeFvdotState .f16f32 128 1 3 0 4 1 0 sve old
    (smeGetRow i0 0).getLane 32 0 = 0x40E00000 ∧
    (smeGetRow i0 8).getLane 32 0 = 0x41200000 ∧
    (smeGetRow i1 0).getLane 32 0 = 0x41000000 ∧
    (smeGetRow i1 8).getLane 32 0 = 0x41300000 ∧
    (smeGetRow i1 4).getLane 32 0 = 0x40A00000 ∧
    (smeGetRow win 4).getLane 32 0 = 0x41200000 ∧
    (smeGetRow win 12).getLane 32 0 = 0x41300000 := by
  native_decide

def fvhRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fvdot_f16_exec_semantics :
    let sve : SveState :=
      fvhSveFrom 128 (fun r =>
        match r with
        | 0 => fvhZVec 16 [0x3C00, 0x4200, 0, 0, 0, 0, 0, 0]
        | 1 => fvhZVec 16 [0x4000, 0x4400, 0, 0, 0, 0, 0, 0]
        | 4 => fvhZVec 16 [0x4000, 0x3C00, 0x3C00, 0x4000, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let sme : SmeState :=
      fvhSetRows { sm := true, zaActive := true }
        [(0, fvhZVec 32 [0x40400000, 0, 0, 0])]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := fvhRun s (fvhInstr (x 8) 0 (x 0) (x 4) 1)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (smeGetRow r.sme 0).getLane 32 0 = 0x41000000 ∧
    (smeGetRow r.sme 8).getLane 32 0 = 0x41300000 := by
  native_decide
