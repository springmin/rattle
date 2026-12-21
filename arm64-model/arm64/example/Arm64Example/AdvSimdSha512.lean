-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD SHA512 crypto instructions: SHA512H/H2 and SHA512SU0/SU1. -/

def ash512H (isH2 : Bool) (qd qn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha512H isH2 qd qn vm)))

def ash512Su0 (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha512Su0 vd vn)))

def ash512Su1 (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha512Su1 vd vn vm)))

def ash512EncodingSamples : List (Instr × UInt32) :=
  [ (ash512H false (x 4) (x 2) (x 3), 0xCE638044)
  , (ash512H true (x 4) (x 2) (x 3), 0xCE638444)
  , (ash512Su0 (x 4) (x 2), 0xCEC08044)
  , (ash512Su1 (x 4) (x 2) (x 3), 0xCE638844)
  , (ash512H false (x 31) (x 31) (x 31), 0xCE7F83FF)
  , (ash512Su0 (x 31) (x 31), 0xCEC083FF)
  ]

theorem adv_simd_sha512_encodings :
    ash512EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  decide +kernel

def ash512Fp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def ash512Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem adv_simd_sha512_exec :
    let xr : VReg := { lo := 0x0123456789ABCDEF, hi := 0x1111222233334444 }
    let yr : VReg := { lo := 0x5555666677778888, hi := 0x9999AAAABBBBCCCC }
    let wr : VReg := { lo := 0xDEADBEEFCAFEBABE, hi := 0x0F1E2D3C4B5A6978 }
    let s0 : State :=
      { pc := 0x2000, fp := ash512Fp [(4, wr), (2, xr), (3, yr)] }
    let rH := ash512Run s0 (ash512H false (x 4) (x 2) (x 3))
    let rH2 := ash512Run s0 (ash512H true (x 4) (x 2) (x 3))
    let s1 : State :=
      { pc := 0x2000, fp := ash512Fp [(4, wr), (2, xr)] }
    let rU0 := ash512Run s1 (ash512Su0 (x 4) (x 2))
    let rU1 := ash512Run s0 (ash512Su1 (x 4) (x 2) (x 3))
    rH.pc = 0x2004 ∧
    rH.fp.getV (x 4) =
      ({ lo := 0xE1F3D4B3E162E690, hi := 0xA57BCB457B52C318 } : VReg) ∧
    rH2.fp.getV (x 4) =
      ({ lo := 0xD0C323895D62297B, hi := 0x467B195957BFCB76 } : VReg) ∧
    rU0.fp.getV (x 4) =
      ({ lo := 0x5E4BF3D92C6F94C5, hi := 0x7EB0F4B8B7A98419 } : VReg) ∧
    rU1.fp.getV (x 4) =
      ({ lo := 0xA4A66B63FE4A74C0, hi := 0x88FDAFA23C28DF9B } : VReg) := by
  native_decide

def ash512SystemState (sm : Bool) (cpacr : UInt64) (fa64 : Bool) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := if fa64 then smcrFa64Bit else 0,
             smcrEl2 := if fa64 then smcrFa64Bit else 0,
             smcrEl3 := if fa64 then smcrFa64Bit else 0 } }

theorem adv_simd_sha512_access_checks :
    let instr := ash512H false (x 4) (x 2) (x 3)
    let instr2 := ash512Su1 (x 4) (x 2) (x 3)
    miscNeedsFa64 (.smeZtOp (.vSha512H false (x 4) (x 2) (x 3))) = true ∧
    instrNeedsFa64 instr = true ∧
    instrNeedsFa64 instr2 = true ∧
    accessTrapOfInstr? (ash512SystemState false 0x03330000 false) instr = none ∧
    accessTrapOfInstr? (ash512SystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (ash512SystemState true 0x03330000 false) instr2 =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfInstr? (ash512SystemState true 0x03330000 true) instr2 = none := by
  native_decide
