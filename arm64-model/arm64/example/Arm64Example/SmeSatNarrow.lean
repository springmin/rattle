-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector saturating extract-narrow conversions SQCVT/SQCVTU/
    UQCVT (two/four registers, contiguous) and SQCVTN/SQCVTUN/UQCVTN
    (four registers, four-way interleaved). -/

def snInstr (kind : SmeSatNarrowKind) (nreg esize : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.satNarrow kind nreg esize zd zn)))

def snEncodingSamples : List (Instr × UInt32) :=
  [ (snInstr .sqcvt (2 : UInt32) 16 (x 5) (x 6), 0xC123E0C5)
  , (snInstr .sqcvtu 2 16 (x 0) (x 30), 0xC163E3C0)
  , (snInstr .uqcvt 2 16 (x 31) (x 0), 0xC123E03F)
  , (snInstr .sqcvt 4 8 (x 4) (x 12), 0xC133E184)
  , (snInstr .sqcvt 4 16 (x 7) (x 0), 0xC1B3E007)
  , (snInstr .sqcvtn 4 16 (x 31) (x 28), 0xC1B3E3DF)
  , (snInstr .sqcvtu 4 8 (x 1) (x 8), 0xC173E101)
  , (snInstr .sqcvtun 4 16 (x 2) (x 20), 0xC1F3E2C2)
  , (snInstr .uqcvt 4 8 (x 3) (x 4), 0xC133E0A3)
  , (snInstr .uqcvtn 4 16 (x 9) (x 24), 0xC1B3E369)
  ]

theorem sme_sat_narrow_encodings :
    snEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (snInstr .sqcvtu 4 16 (x 17) (x 28))) =
      some (snInstr .sqcvtu 4 16 (x 17) (x 28)) ∧
    decode? (encode (snInstr .uqcvt 2 16 (x 31) (x 12))) =
      some (snInstr .uqcvt 2 16 (x 31) (x 12)) ∧
    -- two-register forms require esize 16 and an even source group
    encode (snInstr .sqcvt 2 8 (x 0) (x 0)) = 0 ∧
    encode (snInstr .sqcvt 2 16 (x 0) (x 1)) = 0 ∧
    encode (snInstr .sqcvtn 2 16 (x 0) (x 0)) = 0 ∧
    -- four-register forms require esize 8/16 and source group multiple of 4
    encode (snInstr .sqcvt 4 16 (x 0) (x 2)) = 0 ∧
    encode (snInstr .sqcvtn 4 8 (x 0) (x 30)) = 0 ∧
    encode (snInstr .sqcvt 4 32 (x 0) (x 0)) = 0 ∧
    encode (snInstr .sqcvt 3 16 (x 0) (x 0)) = 0 := by
  decide +kernel

def snZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def snSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

theorem sme_sat_narrow_two_semantics :
    let signedSrc := snSveFrom 128 (fun r =>
      match r with
      | 2 => snZVec 32 [0x00007FFF, 0x00008000, 0xFFFF8000, 0xFFFF7FFF]
      | 3 => snZVec 32 [0x0000FFFF, 0xFFFFFFFF, 0x00000000, 0xFFFF0000]
      | _ => ZReg.zero)
    let unsignedSrc := snSveFrom 128 (fun r =>
      match r with
      | 2 => snZVec 32 [0x00000000, 0x0000FFFF, 0x00010000, 0xFFFFFFFF]
      | 3 => snZVec 32 [0x00000001, 0x00007FFF, 0x00008000, 0x12345678]
      | _ => ZReg.zero)
    let ss := smeSatNarrowState .sqcvt 2 16 128 4 2 signedSrc
    let su := smeSatNarrowState .sqcvtu 2 16 128 5 2 signedSrc
    let uu := smeSatNarrowState .uqcvt 2 16 128 6 2 unsignedSrc
    (ss.getZ (x 4)).getLane 16 0 = 0x7FFF ∧
    (ss.getZ (x 4)).getLane 16 1 = 0x7FFF ∧
    (ss.getZ (x 4)).getLane 16 2 = 0x8000 ∧
    (ss.getZ (x 4)).getLane 16 3 = 0x8000 ∧
    (ss.getZ (x 4)).getLane 16 4 = 0x7FFF ∧
    (ss.getZ (x 4)).getLane 16 5 = 0xFFFF ∧
    (ss.getZ (x 4)).getLane 16 6 = 0x0000 ∧
    (ss.getZ (x 4)).getLane 16 7 = 0x8000 ∧
    (su.getZ (x 5)).getLane 16 0 = 0x7FFF ∧
    (su.getZ (x 5)).getLane 16 1 = 0x8000 ∧
    (su.getZ (x 5)).getLane 16 2 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 3 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 4 = 0xFFFF ∧
    (su.getZ (x 5)).getLane 16 5 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 6 = 0x0000 ∧
    (su.getZ (x 5)).getLane 16 7 = 0x0000 ∧
    (uu.getZ (x 6)).getLane 16 0 = 0x0000 ∧
    (uu.getZ (x 6)).getLane 16 1 = 0xFFFF ∧
    (uu.getZ (x 6)).getLane 16 2 = 0xFFFF ∧
    (uu.getZ (x 6)).getLane 16 3 = 0xFFFF ∧
    (uu.getZ (x 6)).getLane 16 4 = 0x0001 ∧
    (uu.getZ (x 6)).getLane 16 5 = 0x7FFF ∧
    (uu.getZ (x 6)).getLane 16 6 = 0x8000 ∧
    (uu.getZ (x 6)).getLane 16 7 = 0xFFFF := by
  native_decide

theorem sme_sat_narrow_four_contiguous_semantics :
    let sve := snSveFrom 128 (fun r =>
      match r with
      | 8 => snZVec 32 [0x0000007F, 0x00000080, 0xFFFFFF80, 0xFFFFFF7F]
      | 9 => snZVec 32 [0x00000000, 0xFFFFFFFF, 0x0000012C, 0xFFFFFED4]
      | 10 => snZVec 32 [0x00000100, 0xFFFFFF00, 0x0000007E, 0xFFFFFF81]
      | 11 => snZVec 32 [0x00012345, 0xFFFEDCBB, 0x00000001, 0xFFFFFFFE]
      | _ => ZReg.zero)
    let sb := smeSatNarrowState .sqcvt 4 8 128 12 8 sve
    let su := smeSatNarrowState .sqcvtu 4 8 128 13 8 sve
    (sb.getZ (x 12)).getLane 8 0 = 0x7F ∧
    (sb.getZ (x 12)).getLane 8 1 = 0x7F ∧
    (sb.getZ (x 12)).getLane 8 2 = 0x80 ∧
    (sb.getZ (x 12)).getLane 8 3 = 0x80 ∧
    (sb.getZ (x 12)).getLane 8 4 = 0x00 ∧
    (sb.getZ (x 12)).getLane 8 5 = 0xFF ∧
    (sb.getZ (x 12)).getLane 8 6 = 0x7F ∧
    (sb.getZ (x 12)).getLane 8 7 = 0x80 ∧
    (sb.getZ (x 12)).getLane 8 8 = 0x7F ∧
    (sb.getZ (x 12)).getLane 8 9 = 0x80 ∧
    (sb.getZ (x 12)).getLane 8 10 = 0x7E ∧
    (sb.getZ (x 12)).getLane 8 11 = 0x81 ∧
    (sb.getZ (x 12)).getLane 8 12 = 0x7F ∧
    (sb.getZ (x 12)).getLane 8 13 = 0x80 ∧
    (sb.getZ (x 12)).getLane 8 14 = 0x01 ∧
    (sb.getZ (x 12)).getLane 8 15 = 0xFE ∧
    (su.getZ (x 13)).getLane 8 0 = 0x7F ∧
    (su.getZ (x 13)).getLane 8 1 = 0x80 ∧
    (su.getZ (x 13)).getLane 8 2 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 3 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 4 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 5 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 6 = 0xFF ∧
    (su.getZ (x 13)).getLane 8 7 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 8 = 0xFF ∧
    (su.getZ (x 13)).getLane 8 9 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 10 = 0x7E ∧
    (su.getZ (x 13)).getLane 8 11 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 12 = 0xFF ∧
    (su.getZ (x 13)).getLane 8 13 = 0x00 ∧
    (su.getZ (x 13)).getLane 8 14 = 0x01 ∧
    (su.getZ (x 13)).getLane 8 15 = 0x00 := by
  native_decide

theorem sme_sat_narrow_four_interleaved_semantics :
    let sve := snSveFrom 128 (fun r =>
      match r with
      | 12 => snZVec 64 [0x0000000000007FFF, 0x0000000000010000]
      | 13 => snZVec 64 [0xFFFFFFFFFFFFFFFF, 0x0000000000000001]
      | 14 => snZVec 64 [0xFFFFFFFFFFFF8000, 0xFFFFFFFFFFFF7FFF]
      | 15 => snZVec 64 [0x0000000000001234, 0x8000000000000000]
      | 16 => snZVec 64 [0x0000000000007FFF, 0x0000000000010000]
      | 17 => snZVec 64 [0xFFFFFFFFFFFFFFFF, 0x000000000000FFFF]
      | 18 => snZVec 64 [0x0000000000008000, 0xFFFFFFFFFFFF0000]
      | 19 => snZVec 64 [0x0000000000000000, 0xFFFFFFFF80000000]
      | 4 => snZVec 32 [0x00000041, 0x000000FF, 0x00000100, 0xFFFFFFFF]
      | 5 => snZVec 32 [0x00000000, 0x0000007F, 0x00000080, 0x00000001]
      | 6 => snZVec 32 [0x00000042, 0x000000FE, 0x00000200, 0x00000080]
      | 7 => snZVec 32 [0x00000043, 0x000000C3, 0x00000123, 0x00000044]
      | _ => ZReg.zero)
    let sn := smeSatNarrowState .sqcvtn 4 16 128 20 12 sve
    let tun := smeSatNarrowState .sqcvtun 4 16 128 24 16 sve
    let uqn := smeSatNarrowState .uqcvtn 4 8 128 9 4 sve
    (sn.getZ (x 20)).getLane 16 0 = 0x7FFF ∧
    (sn.getZ (x 20)).getLane 16 1 = 0xFFFF ∧
    (sn.getZ (x 20)).getLane 16 2 = 0x8000 ∧
    (sn.getZ (x 20)).getLane 16 3 = 0x1234 ∧
    (sn.getZ (x 20)).getLane 16 4 = 0x7FFF ∧
    (sn.getZ (x 20)).getLane 16 5 = 0x0001 ∧
    (sn.getZ (x 20)).getLane 16 6 = 0x8000 ∧
    (sn.getZ (x 20)).getLane 16 7 = 0x8000 ∧
    (tun.getZ (x 24)).getLane 16 0 = 0x7FFF ∧
    (tun.getZ (x 24)).getLane 16 1 = 0x0000 ∧
    (tun.getZ (x 24)).getLane 16 2 = 0x8000 ∧
    (tun.getZ (x 24)).getLane 16 3 = 0x0000 ∧
    (tun.getZ (x 24)).getLane 16 4 = 0xFFFF ∧
    (tun.getZ (x 24)).getLane 16 5 = 0xFFFF ∧
    (tun.getZ (x 24)).getLane 16 6 = 0x0000 ∧
    (tun.getZ (x 24)).getLane 16 7 = 0x0000 ∧
    (uqn.getZ (x 9)).getLane 8 0 = 0x41 ∧
    (uqn.getZ (x 9)).getLane 8 1 = 0x00 ∧
    (uqn.getZ (x 9)).getLane 8 2 = 0x42 ∧
    (uqn.getZ (x 9)).getLane 8 3 = 0x43 ∧
    (uqn.getZ (x 9)).getLane 8 4 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 5 = 0x7F ∧
    (uqn.getZ (x 9)).getLane 8 6 = 0xFE ∧
    (uqn.getZ (x 9)).getLane 8 7 = 0xC3 ∧
    (uqn.getZ (x 9)).getLane 8 8 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 9 = 0x80 ∧
    (uqn.getZ (x 9)).getLane 8 10 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 11 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 12 = 0xFF ∧
    (uqn.getZ (x 9)).getLane 8 13 = 0x01 ∧
    (uqn.getZ (x 9)).getLane 8 14 = 0x80 ∧
    (uqn.getZ (x 9)).getLane 8 15 = 0x44 := by
  native_decide

def snRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_sat_narrow_exec_semantics :
    let sve := snSveFrom 128 (fun r =>
      match r with
      | 2 => snZVec 32 [0x00007FFF, 0x00008000, 0xFFFF8000, 0xFFFF7FFF]
      | 3 => snZVec 32 [0x0000FFFF, 0xFFFFFFFF, 0x00000000, 0xFFFF0000]
      | _ => ZReg.zero)
    let s0 : State := { pc := 0x2000, sve := sve }
    let r := snRun s0 (snInstr .sqcvt 2 16 (x 4) (x 2))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (r.sve.getZ (x 4)).getLane 16 0 = 0x7FFF ∧
    (r.sve.getZ (x 4)).getLane 16 2 = 0x8000 ∧
    (r.sve.getZ (x 4)).getLane 16 5 = 0xFFFF := by
  native_decide

def snSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_sat_narrow_system_access :
    let op2 := .smeZtOp (.satNarrow .sqcvt 2 16 (x 0) (x 0))
    let op4 := .smeZtOp (.satNarrow .uqcvtn 4 16 (x 0) (x 0))
    accessTrapOfMisc? (snSystemState true 0) op2 =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState false 0x03330000) op2 =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0x03330000) op2 = none ∧
    accessTrapOfMisc? (snSystemState true 0) op4 =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState false 0x03330000) op4 =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0x03330000) op4 = none := by
  native_decide
