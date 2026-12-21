-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD PMULL/PMULL2 polynomial multiply long for 8H and 1Q/2D. -/

def pmInstr (q wide : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vPmull q wide vd vn vm)))

def pmEncodingSamples : List (Instr × UInt32) :=
  [ (pmInstr false false (x 4) (x 2) (x 3), 0x0E23E044)
  , (pmInstr true false (x 4) (x 2) (x 3), 0x4E23E044)
  , (pmInstr false true (x 4) (x 2) (x 3), 0x0EE3E044)
  , (pmInstr true true (x 4) (x 2) (x 3), 0x4EE3E044)
  , (pmInstr false false (x 31) (x 31) (x 31), 0x0E3FE3FF)
  , (pmInstr true true (x 31) (x 31) (x 31), 0x4EFFE3FF)
  ]

theorem adv_simd_pmull_encodings :
    pmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x0E60E000 = none ∧
    decode? 0x0EA0E000 = none := by
  decide +kernel

def pmFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def pmRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem adv_simd_pmull_exec :
    let vn8 : VReg := { lo := 0x0000000080030201, hi := 0x0000000007060504 }
    let vm8 : VReg := { lo := 0x0000000002020301, hi := 0x0000000001010101 }
    let s8 : State :=
      { pc := 0x2000, fp := pmFp [(2, vn8), (3, vm8)] }
    let rLo := pmRun s8 (pmInstr false false (x 4) (x 2) (x 3))
    let rHi := pmRun s8 (pmInstr true false (x 4) (x 2) (x 3))
    let vn64 : VReg := { lo := 0x8000000000000000, hi := 0x0000000000000005 }
    let vm64 : VReg := { lo := 0x0000000000000003, hi := 0x0000000000000003 }
    let s64 : State :=
      { pc := 0x2000, fp := pmFp [(2, vn64), (3, vm64)] }
    let rWLo := pmRun s64 (pmInstr false true (x 4) (x 2) (x 3))
    let rWHi := pmRun s64 (pmInstr true true (x 4) (x 2) (x 3))
    rLo.pc = 0x2004 ∧
    rLo.fp.getV (x 4) =
      ({ lo := 0x0100000600060001, hi := 0x0000000000000000 } : VReg) ∧
    rHi.fp.getV (x 4) =
      ({ lo := 0x0007000600050004, hi := 0x0000000000000000 } : VReg) ∧
    rWLo.fp.getV (x 4) =
      ({ lo := 0x8000000000000000, hi := 0x0000000000000001 } : VReg) ∧
    rWHi.fp.getV (x 4) =
      ({ lo := 0x000000000000000F, hi := 0x0000000000000000 } : VReg) := by
  native_decide

def pmSystemState (sm : Bool) (cpacr : UInt64) (fa64 : Bool) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := if fa64 then smcrFa64Bit else 0,
             smcrEl2 := if fa64 then smcrFa64Bit else 0,
             smcrEl3 := if fa64 then smcrFa64Bit else 0 } }

theorem adv_simd_pmull_access_checks :
    let instr := pmInstr false false (x 4) (x 2) (x 3)
    let op := .smeZtOp (.vPmull false false (x 4) (x 2) (x 3))
    miscNeedsFa64 op = true ∧
    instrNeedsFa64 instr = true ∧
    accessTrapOfInstr? (pmSystemState false 0x03330000 false) instr = none ∧
    accessTrapOfInstr? (pmSystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (pmSystemState true 0x03330000 false) instr =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfInstr? (pmSystemState true 0x03330000 true) instr = none := by
  native_decide
