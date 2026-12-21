-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector saturating rounding shift-right narrow conversions
    SQRSHR/SQRSHRU/UQRSHR (two/four registers, contiguous) and
    SQRSHRN/SQRSHRUN/UQRSHRN (four registers, four-way interleaved). -/

def ssnInstr (kind : SmeSatShiftNarrowKind) (nreg esize shift : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.satShiftNarrow kind nreg esize shift zd zn)))

def ssnEncodingSamples : List (Instr × UInt32) :=
  [ (ssnInstr .sqrshr 2 16 3 (x 5) (x 6), 0xC1EDD4C5)
  , (ssnInstr .sqrshru 2 16 16 (x 31) (x 0), 0xC1F0D41F)
  , (ssnInstr .uqrshr 2 16 1 (x 0) (x 30), 0xC1EFD7E0)
  , (ssnInstr .sqrshr 4 8 5 (x 4) (x 12), 0xC17BD984)
  , (ssnInstr .sqrshr 4 16 64 (x 7) (x 0), 0xC1A0D807)
  , (ssnInstr .sqrshrn 4 16 1 (x 31) (x 28), 0xC1FFDF9F)
  , (ssnInstr .sqrshru 4 8 32 (x 1) (x 8), 0xC160D941)
  , (ssnInstr .sqrshrun 4 16 33 (x 2) (x 20), 0xC1BFDEC2)
  , (ssnInstr .uqrshr 4 8 16 (x 3) (x 4), 0xC170D8A3)
  , (ssnInstr .uqrshrn 4 16 32 (x 9) (x 24), 0xC1E0DF29)
  ]

theorem sme_sat_shift_narrow_encodings :
    ssnEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (ssnInstr .sqrshrn 4 8 17 (x 13) (x 28))) =
      some (ssnInstr .sqrshrn 4 8 17 (x 13) (x 28)) ∧
    decode? (encode (ssnInstr .uqrshr 2 16 9 (x 31) (x 12))) =
      some (ssnInstr .uqrshr 2 16 9 (x 31) (x 12)) ∧
    -- tsize=00 is reserved
    decode? 0xC120D800 = none ∧
    -- two-register forms require esize 16, shift 1..16, even source group
    encode (ssnInstr .sqrshr 2 8 1 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 2 16 0 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 2 16 17 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 2 16 1 (x 0) (x 1)) = 0 ∧
    encode (ssnInstr .sqrshrn 2 16 1 (x 0) (x 0)) = 0 ∧
    -- four-register shift bounds depend on esize and source group is *4
    encode (ssnInstr .sqrshr 4 8 33 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 4 16 65 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 4 16 0 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 4 32 1 (x 0) (x 0)) = 0 ∧
    encode (ssnInstr .sqrshr 4 8 1 (x 0) (x 2)) = 0 ∧
    encode (ssnInstr .sqrshr 3 16 1 (x 0) (x 0)) = 0 := by
  decide +kernel

def ssnZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def ssnSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

theorem sme_sat_shift_narrow_two_semantics :
    let signedSrc := ssnSveFrom 128 (fun r =>
      match r with
      | 2 => ssnZVec 32 [0x0000000F, 0x00000008, 0x00000007, 0xFFFFFFF0]
      | 3 => ssnZVec 32 [0x00000080, 0xFFF00000, 0x0000FFFF, 0x7FFFFFFF]
      | _ => ZReg.zero)
    let unsignedSrc := ssnSveFrom 128 (fun r =>
      match r with
      | 2 => ssnZVec 32 [0x0000000F, 0x00000008, 0x00000007, 0xFFFFFFFF]
      | 3 => ssnZVec 32 [0x00000080, 0x0000FFFF, 0x00010000, 0x0001FFFF]
      | _ => ZReg.zero)
    let ss := smeSatShiftNarrowState .sqrshr 2 16 4 128 4 2 signedSrc
    let su := smeSatShiftNarrowState .sqrshru 2 16 4 128 5 2 signedSrc
    let uu := smeSatShiftNarrowState .uqrshr 2 16 4 128 6 2 unsignedSrc
    (ss.getZ (x 4)).getLane 16 0 = 0x0001 ∧
    (ss.getZ (x 4)).getLane 16 1 = 0x0001 ∧
    (ss.getZ (x 4)).getLane 16 2 = 0x0000 ∧
    (ss.getZ (x 4)).getLane 16 3 = 0xFFFF ∧
    (ss.getZ (x 4)).getLane 16 4 = 0x0008 ∧
    (ss.getZ (x 4)).getLane 16 5 = 0x8000 ∧
    (ss.getZ (x 4)).getLane 16 6 = 0x1000 ∧
    (ss.getZ (x 4)).getLane 16 7 = 0x7FFF ∧
    (su.getZ (x 5)).getLane 16 0 = 0x0001 ∧
    (su.getZ (x 5)).getLane 16 1 = 0x0001 ∧
    (su.getZ (x 5)).getLane 16 2 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 3 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 4 = 0x0008 ∧
    (su.getZ (x 5)).getLane 16 5 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 6 = 0x1000 ∧
    (su.getZ (x 5)).getLane 16 7 = 0xFFFF ∧
    (uu.getZ (x 6)).getLane 16 0 = 0x0001 ∧
    (uu.getZ (x 6)).getLane 16 1 = 0x0001 ∧
    (uu.getZ (x 6)).getLane 16 2 = 0x0000 ∧
    (uu.getZ (x 6)).getLane 16 3 = 0xFFFF ∧
    (uu.getZ (x 6)).getLane 16 4 = 0x0008 ∧
    (uu.getZ (x 6)).getLane 16 5 = 0x1000 ∧
    (uu.getZ (x 6)).getLane 16 6 = 0x1000 ∧
    (uu.getZ (x 6)).getLane 16 7 = 0x2000 := by
  native_decide

theorem sme_sat_shift_narrow_four_semantics :
    let sve := ssnSveFrom 128 (fun r =>
      match r with
      | 8 => ssnZVec 32 [0x00000008, 0x00000007, 0xFFFFFFF8, 0xFFFFFFF7]
      | 9 => ssnZVec 32 [0x0000007F, 0x00000080, 0xFFFFFF80, 0xFFFFFF7F]
      | 10 => ssnZVec 32 [0x7FFFFFFF, 0x80000000, 0x00000078, 0x00000088]
      | 11 => ssnZVec 32 [0x00000000, 0x00000001, 0xFFFFFFFF, 0x000000F8]
      | 12 => ssnZVec 64 [0x000000000000007F, 0x0000000000000080]
      | 13 => ssnZVec 64 [0xFFFFFFFFFFFFFFFF, 0x0000000000010000]
      | 14 => ssnZVec 64 [0xFFFFFFFFFFFF8000, 0x000000000000FF80]
      | 15 => ssnZVec 64 [0x7FFFFFFFFFFFFFFF, 0x8000000000000000]
      | 4 => ssnZVec 32 [0x0000000F, 0x00000008, 0x00000007, 0xFFFFFFFF]
      | 5 => ssnZVec 32 [0x00000000, 0x00000010, 0x0000001F, 0x00000080]
      | 6 => ssnZVec 32 [0x00000100, 0x00000FFF, 0x00000001, 0x00000018]
      | 7 => ssnZVec 32 [0x000000FF, 0x000000F0, 0x0000000E, 0x00000000]
      | _ => ZReg.zero)
    let sb := smeSatShiftNarrowState .sqrshr 4 8 4 128 16 8 sve
    let sn := smeSatShiftNarrowState .sqrshrn 4 16 8 128 20 12 sve
    let tun := smeSatShiftNarrowState .sqrshrun 4 16 8 128 25 12 sve
    let uqn := smeSatShiftNarrowState .uqrshrn 4 8 4 128 9 4 sve
    (sb.getZ (x 16)).getLane 8 0 = 0x01 ∧
    (sb.getZ (x 16)).getLane 8 1 = 0x00 ∧
    (sb.getZ (x 16)).getLane 8 2 = 0x00 ∧
    (sb.getZ (x 16)).getLane 8 3 = 0xFF ∧
    (sb.getZ (x 16)).getLane 8 4 = 0x08 ∧
    (sb.getZ (x 16)).getLane 8 5 = 0x08 ∧
    (sb.getZ (x 16)).getLane 8 6 = 0xF8 ∧
    (sb.getZ (x 16)).getLane 8 7 = 0xF8 ∧
    (sb.getZ (x 16)).getLane 8 8 = 0x7F ∧
    (sb.getZ (x 16)).getLane 8 9 = 0x80 ∧
    (sb.getZ (x 16)).getLane 8 10 = 0x08 ∧
    (sb.getZ (x 16)).getLane 8 11 = 0x09 ∧
    (sb.getZ (x 16)).getLane 8 12 = 0x00 ∧
    (sb.getZ (x 16)).getLane 8 13 = 0x00 ∧
    (sb.getZ (x 16)).getLane 8 14 = 0x00 ∧
    (sb.getZ (x 16)).getLane 8 15 = 0x10 ∧
    (sn.getZ (x 20)).getLane 16 0 = 0x0000 ∧
    (sn.getZ (x 20)).getLane 16 1 = 0x0000 ∧
    (sn.getZ (x 20)).getLane 16 2 = 0xFF80 ∧
    (sn.getZ (x 20)).getLane 16 3 = 0x7FFF ∧
    (sn.getZ (x 20)).getLane 16 4 = 0x0001 ∧
    (sn.getZ (x 20)).getLane 16 5 = 0x0100 ∧
    (sn.getZ (x 20)).getLane 16 6 = 0x0100 ∧
    (sn.getZ (x 20)).getLane 16 7 = 0x8000 ∧
    (tun.getZ (x 25)).getLane 16 0 = 0x0000 ∧
    (tun.getZ (x 25)).getLane 16 1 = 0x0000 ∧
    (tun.getZ (x 25)).getLane 16 2 = 0x0000 ∧
    (tun.getZ (x 25)).getLane 16 3 = 0xFFFF ∧
    (tun.getZ (x 25)).getLane 16 4 = 0x0001 ∧
    (tun.getZ (x 25)).getLane 16 5 = 0x0100 ∧
    (tun.getZ (x 25)).getLane 16 6 = 0x0100 ∧
    (tun.getZ (x 25)).getLane 16 7 = 0x0000 ∧
    (uqn.getZ (x 9)).getLane 8 0 = 0x01 ∧
    (uqn.getZ (x 9)).getLane 8 1 = 0x00 ∧
    (uqn.getZ (x 9)).getLane 8 2 = 0x10 ∧
    (uqn.getZ (x 9)).getLane 8 3 = 0x10 ∧
    (uqn.getZ (x 9)).getLane 8 4 = 0x01 ∧
    (uqn.getZ (x 9)).getLane 8 5 = 0x01 ∧
    (uqn.getZ (x 9)).getLane 8 6 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 7 = 0x0F ∧
    (uqn.getZ (x 9)).getLane 8 8 = 0x00 ∧
    (uqn.getZ (x 9)).getLane 8 9 = 0x02 ∧
    (uqn.getZ (x 9)).getLane 8 10 = 0x00 ∧
    (uqn.getZ (x 9)).getLane 8 11 = 0x01 ∧
    (uqn.getZ (x 9)).getLane 8 12 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 13 = 0x08 ∧
    (uqn.getZ (x 9)).getLane 8 14 = 0x02 ∧
    (uqn.getZ (x 9)).getLane 8 15 = 0x00 := by
  native_decide

def ssnRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_sat_shift_narrow_exec_semantics :
    let sve := ssnSveFrom 128 (fun r =>
      match r with
      | 2 => ssnZVec 32 [0x0000000F, 0x00000008, 0x00000007, 0xFFFFFFF0]
      | 3 => ssnZVec 32 [0x00000080, 0xFFF00000, 0x0000FFFF, 0x7FFFFFFF]
      | _ => ZReg.zero)
    let s0 : State := { pc := 0x2000, sve := sve }
    let r := ssnRun s0 (ssnInstr .sqrshr 2 16 4 (x 4) (x 2))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (r.sve.getZ (x 4)).getLane 16 0 = 0x0001 ∧
    (r.sve.getZ (x 4)).getLane 16 5 = 0x8000 ∧
    (r.sve.getZ (x 4)).getLane 16 7 = 0x7FFF := by
  native_decide

def ssnSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_sat_shift_narrow_system_access :
    let op2 := .smeZtOp (.satShiftNarrow .sqrshr 2 16 4 (x 0) (x 0))
    let op4 := .smeZtOp (.satShiftNarrow .uqrshrn 4 16 24 (x 0) (x 0))
    accessTrapOfMisc? (ssnSystemState true 0) op2 =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (ssnSystemState false 0x03330000) op2 =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (ssnSystemState true 0x03330000) op2 = none ∧
    accessTrapOfMisc? (ssnSystemState true 0) op4 =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (ssnSystemState false 0x03330000) op4 =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (ssnSystemState true 0x03330000) op4 = none := by
  native_decide
