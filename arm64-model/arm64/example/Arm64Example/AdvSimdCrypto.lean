-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD crypto instructions: AESE/AESD/AESMC/AESIMC and
    SM4E/SM4EKEY on 128-bit V registers. -/

def acAesRound (decrypt : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAesRound decrypt vd vn)))

def acAesMix (inverse : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAesMix inverse vd vn)))

def acSm4e (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSm4e vd vn)))

def acSm4ekey (zd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSm4ekey zd vn vm)))

def acEncodingSamples : List (Instr × UInt32) :=
  [ (acAesRound false (x 4) (x 2), 0x4E284844)
  , (acAesRound true (x 5) (x 3), 0x4E285865)
  , (acAesMix false (x 6) (x 4), 0x4E286886)
  , (acAesMix true (x 7) (x 5), 0x4E2878A7)
  , (acSm4e (x 4) (x 2), 0xCEC08444)
  , (acSm4ekey (x 4) (x 2) (x 3), 0xCE63C844)
  , (acAesRound false (x 31) (x 31), 0x4E284BFF)
  , (acSm4ekey (x 31) (x 31) (x 31), 0xCE7FCBFF)
  ]

theorem adv_simd_crypto_encodings :
    acEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x4E284844 = some (acAesRound false (x 4) (x 2)) ∧
    decode? 0x4E285865 = some (acAesRound true (x 5) (x 3)) ∧
    decode? 0x4E286886 = some (acAesMix false (x 6) (x 4)) ∧
    decode? 0x4E2878A7 = some (acAesMix true (x 7) (x 5)) ∧
    decode? 0xCEC08444 = some (acSm4e (x 4) (x 2)) ∧
    decode? 0xCE63C844 = some (acSm4ekey (x 4) (x 2) (x 3)) := by
  decide +kernel

def acFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def acRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem adv_simd_aes_exec :
    let st0 : VReg :=
      { lo := 0x0706050403020100, hi := 0x0F0E0D0C0B0A0908 }
    let key0 : VReg := {}
    let s0 : State :=
      { pc := 0x2000, fp := acFp [(4, st0), (2, key0)] }
    let rE := acRun s0 (acAesRound false (x 4) (x 2))
    let rD := acRun s0 (acAesRound true (x 4) (x 2))
    let rMC := acRun s0 (acAesMix false (x 4) (x 4))
    let rIMC := acRun s0 (acAesMix true (x 4) (x 4))
    rE.pc = 0x2004 ∧
    rE.fp.getV (x 4) =
      ({ lo := 0x7BAB01F276676B63, hi := 0x2B6F7CFEC577D730 } : VReg) ∧
    rD.fp.getV (x 4) =
      ({ lo := 0x9ED7093038A3F352, hi := 0xD5A54081FB6A36BF } : VReg) ∧
    rMC.fp.getV (x 4) =
      ({ lo := 0x0104030605000702, hi := 0x090C0B0E0D080F0A } : VReg) ∧
    rIMC.fp.getV (x 4) =
      ({ lo := 0x090C0B0E0D080F0A, hi := 0x0104030605000702 } : VReg) ∧
    rE.fp.getV (x 2) = key0 := by
  native_decide

theorem adv_simd_sm4_exec :
    let state0 : VReg := {}
    let key0 : VReg := {}
    let s0 : State :=
      { pc := 0x2000, fp := acFp [(4, state0), (2, key0)] }
    let rE := acRun s0 (acSm4e (x 4) (x 2))
    let state2 : VReg :=
      { lo := 0x0000000200000001, hi := 0x0000000400000003 }
    let s1 : State :=
      { pc := 0x2000, fp := acFp [(4, state2), (2, key0)] }
    let rE2 := acRun s1 (acSm4e (x 4) (x 2))
    let s2 : State :=
      { pc := 0x2000, fp := acFp [(3, state2), (2, key0)] }
    let rK := acRun s2 (acSm4ekey (x 4) (x 3) (x 2))
    rE.pc = 0x2004 ∧
    rE.fp.getV (x 4) =
      ({ lo := 0x2D2D2D2D5B5B5B5B, hi := 0xC7C7C7C79C9C9C9C } : VReg) ∧
    rE.fp.getV (x 2) = key0 ∧
    rE2.fp.getV (x 4) =
      ({ lo := 0x898CE8D16C8787B1, hi := 0xE78057BAB9CD8D38 } : VReg) ∧
    rK.fp.getV (x 4) =
      ({ lo := 0x7B82D50F7CE18751, hi := 0xF71D02DCE0A4D8A7 } : VReg) ∧
    rK.fp.getV (x 3) = state2 ∧
    rK.fp.getV (x 2) = key0 := by
  native_decide

def acSystemState (sm : Bool) (cpacr : UInt64) (fa64 : Bool) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := if fa64 then smcrFa64Bit else 0,
             smcrEl2 := if fa64 then smcrFa64Bit else 0,
             smcrEl3 := if fa64 then smcrFa64Bit else 0 } }

theorem adv_simd_crypto_access_checks :
    let instr := acAesRound false (x 4) (x 2)
    let op := .smeZtOp (.vAesRound false (x 4) (x 2))
    miscNeedsFa64 op = true ∧
    instrNeedsFa64 instr = true ∧
    accessTrapOfInstr? (acSystemState false 0x03330000 false) instr = none ∧
    accessTrapOfInstr? (acSystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (acSystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (acSystemState true 0x03330000 false) instr =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfInstr? (acSystemState true 0x03330000 true) instr = none := by
  native_decide
