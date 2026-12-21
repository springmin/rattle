-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD SM3 crypto instructions: SM3SS1, SM3TT1A/B, SM3TT2A/B,
    SM3PARTW1 and SM3PARTW2. -/

def asm3Ss1 (vd vn vm va : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSm3Ss1 vd vn vm va)))

def asm3Tt (kind : VSm3TtKind) (imm2 : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSm3Tt kind imm2 vd vn vm)))

def asm3PartW (isPart2 : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSm3PartW isPart2 vd vn vm)))

def asm3EncodingSamples : List (Instr × UInt32) :=
  [ (asm3Ss1 (x 4) (x 2) (x 3) (x 5), 0xCE431444)
  , (asm3Tt .tt1a 2 (x 4) (x 2) (x 3), 0xCE43A044)
  , (asm3Tt .tt1b 2 (x 4) (x 2) (x 3), 0xCE43A444)
  , (asm3Tt .tt2a 2 (x 4) (x 2) (x 3), 0xCE43A844)
  , (asm3Tt .tt2b 2 (x 4) (x 2) (x 3), 0xCE43AC44)
  , (asm3PartW false (x 4) (x 2) (x 3), 0xCE63C044)
  , (asm3PartW true (x 4) (x 2) (x 3), 0xCE63C444)
  , (asm3Ss1 (x 31) (x 31) (x 31) (x 31), 0xCE5F7FFF)
  ]

theorem adv_simd_sm3_encodings :
    asm3EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (asm3Tt .tt1a 4 (x 0) (x 0) (x 0)) = 0 := by
  decide +kernel

def asm3Fp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def asm3Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def asm3Words (w0 w1 w2 w3 : UInt64) : VReg :=
  { lo := w0 ||| (w1 <<< 32), hi := w2 ||| (w3 <<< 32) }

theorem adv_simd_sm3_exec :
    let vn := asm3Words 0x01010101 0x02020202 0x03030303 0x12345678
    let vm := asm3Words 0x11111111 0x22222222 0x33333333 0x9ABCDEF0
    let va := asm3Words 0x44444444 0x55555555 0x66666666 0x0F0F0F0F
    let sS : State :=
      { pc := 0x2000, fp := asm3Fp [(2, vn), (3, vm), (5, va)] }
    let rS := asm3Run sS (asm3Ss1 (x 4) (x 2) (x 3) (x 5))
    let vd := asm3Words 0x11111111 0x22222222 0x33333333 0x44444444
    let vn2 := asm3Words 0x00000000 0x00000000 0x00000000 0x55555555
    let vm2 := asm3Words 0xA0000000 0xB1111111 0xC2222222 0xD3333333
    let sT : State :=
      { pc := 0x2000, fp := asm3Fp [(4, vd), (2, vn2), (3, vm2)] }
    let r1a := asm3Run sT (asm3Tt .tt1a 2 (x 4) (x 2) (x 3))
    let r1b := asm3Run sT (asm3Tt .tt1b 2 (x 4) (x 2) (x 3))
    let r2a := asm3Run sT (asm3Tt .tt2a 2 (x 4) (x 2) (x 3))
    let r2b := asm3Run sT (asm3Tt .tt2b 2 (x 4) (x 2) (x 3))
    let dw := asm3Words 0x01020304 0x11121314 0x21222324 0x31323334
    let nw := asm3Words 0x41424344 0x51525354 0x61626364 0x71727374
    let mw := asm3Words 0x81828384 0x91929394 0xA1A2A3A4 0xB1B2B3B4
    let sP : State :=
      { pc := 0x2000, fp := asm3Fp [(4, dw), (2, nw), (3, mw)] }
    let rP1 := asm3Run sP (asm3PartW false (x 4) (x 2) (x 3))
    let rP2 := asm3Run sP (asm3PartW true (x 4) (x 2) (x 3))
    rS.pc = 0x2004 ∧
    rS.fp.getV (x 4) =
      ({ lo := 0x0000000000000000, hi := 0x99B7917700000000 } : VReg) ∧
    r1a.fp.getV (x 4) =
      ({ lo := 0x6666666622222222, hi := 0x3999999944444444 } : VReg) ∧
    r1b.fp.getV (x 4) =
      ({ lo := 0x6666666622222222, hi := 0x0666666644444444 } : VReg) ∧
    r2a.fp.getV (x 4) =
      ({ lo := 0x9999999922222222, hi := 0x7DDC9C9D44444444 } : VReg) ∧
    r2b.fp.getV (x 4) =
      ({ lo := 0x9999999922222222, hi := 0x4AAB6B6A44444444 } : VReg) ∧
    rP1.fp.getV (x 4) =
      ({ lo := 0x51525150494A4948, hi := 0x2424A4A5595A5958 } : VReg) ∧
    rP2.fp.getV (x 4) =
      ({ lo := 0x89098A0881018200, hi := 0x797B7B7891119210 } : VReg) := by
  native_decide

def asm3SystemState (sm : Bool) (cpacr : UInt64) (fa64 : Bool) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := if fa64 then smcrFa64Bit else 0,
             smcrEl2 := if fa64 then smcrFa64Bit else 0,
             smcrEl3 := if fa64 then smcrFa64Bit else 0 } }

theorem adv_simd_sm3_access_checks :
    let instr := asm3Ss1 (x 4) (x 2) (x 3) (x 5)
    let op := .smeZtOp (.vSm3Ss1 (x 4) (x 2) (x 3) (x 5))
    miscNeedsFa64 op = true ∧
    instrNeedsFa64 instr = true ∧
    accessTrapOfInstr? (asm3SystemState false 0x03330000 false) instr = none ∧
    accessTrapOfInstr? (asm3SystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (asm3SystemState true 0x03330000 false) instr =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfInstr? (asm3SystemState true 0x03330000 true) instr = none := by
  native_decide
