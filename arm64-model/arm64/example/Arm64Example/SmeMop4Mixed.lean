-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 MOP4 mixed-sign integer outer products SUMOP4A/S (signed x unsigned)
    and USMOP4A/S (unsigned x signed) for 32-bit and 64-bit tiles. -/

def m4xInstr (kind : SmeMop4Kind) (bits srcBits nreg mreg : UInt32)
    (zn zm : Reg) (da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.mop4 kind bits srcBits nreg mreg zn zm da)))

def m4xEncodingSamples : List (Instr × UInt32) :=
  [ (m4xInstr .sumop4a 32 8 1 1 (x 0) (x 16) 0, 0x80208000)
  , (m4xInstr .sumop4s 32 8 2 2 (x 6) (x 22) 3, 0x803682D3)
  , (m4xInstr .usmop4a 32 8 1 2 (x 2) (x 18) 1, 0x81128041)
  , (m4xInstr .usmop4s 32 8 2 1 (x 10) (x 26) 2, 0x810A8352)
  , (m4xInstr .sumop4a 64 16 2 2 (x 14) (x 30) 7, 0xA0FE03CF)
  , (m4xInstr .sumop4s 64 16 1 2 (x 4) (x 18) 5, 0xA0F2009D)
  , (m4xInstr .usmop4a 64 16 2 1 (x 8) (x 24) 6, 0xA1C8030E)
  , (m4xInstr .usmop4s 64 16 1 1 (x 12) (x 20) 1, 0xA1C40199)
  ]

theorem sme_mop4_mixed_encodings :
    m4xEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (m4xInstr .sumop4a 32 8 2 1 (x 14) (x 18) 1)) =
      some (m4xInstr .sumop4a 32 8 2 1 (x 14) (x 18) 1) ∧
    decode? (encode (m4xInstr .usmop4s 64 16 2 2 (x 6) (x 22) 5)) =
      some (m4xInstr .usmop4s 64 16 2 2 (x 6) (x 22) 5) := by
  decide +kernel

def m4xZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def m4xSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def m4xSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      m4xSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_mop4_mixed_semantics_32 :
    let sve : SveState :=
      m4xSveFrom 128 (fun r =>
        match r with
        | 0 => m4xZVec 8 (List.replicate 16 2)
        | 16 => m4xZVec 8 (List.replicate 16 0xFF)
        | _ => ZReg.zero)
    let old := m4xSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 1000)]
    let smA := smeMop4State .smop4a 32 8 1 1 128 0 16 0 sve old
    let umA := smeMop4State .umop4a 32 8 1 1 128 0 16 0 sve old
    let sumA := smeMop4State .sumop4a 32 8 1 1 128 0 16 0 sve old
    let usmA := smeMop4State .usmop4a 32 8 1 1 128 0 16 0 sve old
    let sumS := smeMop4State .sumop4s 32 8 1 1 128 0 16 0 sve old
    let usmS := smeMop4State .usmop4s 32 8 1 1 128 0 16 0 sve old
    let d1 := smeMop4State .sumop4a 32 8 1 1 128 0 16 1 sve old
    smeGetTileElemE smA 32 0 0 0 = 0x3E0 ∧
    smeGetTileElemE umA 32 0 0 0 = 0xBE0 ∧
    smeGetTileElemE sumA 32 0 0 0 = 0xBE0 ∧
    smeGetTileElemE usmA 32 0 0 0 = 0x3E0 ∧
    smeGetTileElemE sumS 32 0 0 0 = 0xFFFFFBF0 ∧
    smeGetTileElemE usmS 32 0 0 0 = 0x3F0 ∧
    smeGetTileElemE sumA 32 0 2 3 = 0x7F8 ∧
    smeGetTileElemE d1 32 1 0 0 = 0x7F8 ∧
    smeGetTileElemE d1 32 0 0 0 = 0x3E8 := by
  native_decide

theorem sme_mop4_mixed_quadrants :
    let sve : SveState :=
      m4xSveFrom 128 (fun r =>
        match r with
        | 1 => m4xZVec 8 ([0,0,0,0,0,0,0,0, 2,2,2,2, 0,0,0,0])
        | 17 => m4xZVec 8 ([0,0,0,0,0,0,0,0, 0xFF,0xFF,0xFF,0xFF,
                             0,0,0,0])
        | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let a := smeMop4State .sumop4a 32 8 2 2 128 0 16 0 sve zero
    smeGetTileElemE a 32 0 2 2 = 0x7F8 ∧
    smeGetTileElemE a 32 0 0 0 = 0 ∧
    smeGetTileElemE a 32 0 2 0 = 0 ∧
    smeGetTileElemE a 32 0 0 2 = 0 := by
  native_decide

theorem sme_mop4_mixed_semantics_64 :
    let sve : SveState :=
      m4xSveFrom 128 (fun r =>
        match r with
        | 0 => m4xZVec 16 (List.replicate 8 0xFFFE)
        | 16 => m4xZVec 16 (List.replicate 8 5)
        | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let old := m4xSetTiles { sm := true, zaActive := true } 64
      [(0, 0, 0, 1000)]
    let sumA := smeMop4State .sumop4a 64 16 1 1 128 0 16 0 sve zero
    let usmA := smeMop4State .usmop4a 64 16 1 1 128 0 16 0 sve zero
    let sumS := smeMop4State .sumop4s 64 16 1 1 128 0 16 0 sve old
    let usmS := smeMop4State .usmop4s 64 16 1 1 128 0 16 0 sve old
    smeGetTileElemE sumA 64 0 0 0 = 0xFFFFFFFFFFFFFFD8 ∧
    smeGetTileElemE sumA 64 0 1 1 = 0xFFFFFFFFFFFFFFD8 ∧
    smeGetTileElemE usmA 64 0 0 0 = 0x13FFD8 ∧
    smeGetTileElemE sumS 64 0 0 0 = 0x410 ∧
    smeGetTileElemE usmS 64 0 0 0 = 0xFFFFFFFFFFEC0410 := by
  native_decide

def m4xRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_mop4_mixed_exec_semantics :
    let sve : SveState :=
      m4xSveFrom 128 (fun r =>
        match r with
        | 0 => m4xZVec 8 (List.replicate 16 2)
        | 16 => m4xZVec 8 (List.replicate 16 0xFF)
        | _ => ZReg.zero)
    let sme := m4xSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 1000)]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := m4xRun s (m4xInstr .sumop4a 32 8 1 1 (x 0) (x 16) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 32 0 0 0 = 0xBE0 ∧
    smeGetTileElemE r.sme 32 0 2 3 = 0x7F8 := by
  native_decide
