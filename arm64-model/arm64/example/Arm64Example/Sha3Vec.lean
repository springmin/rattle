-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD SHA3/SHA-512 vector instructions: EOR3, BCAX, RAX1 and XAR
    encode/decode round trips and execution semantics (128-bit bitwise
    operations, per-64-bit-lane RAX1 rotate/XOR and XAR rotate-right). -/

def sha3Eor3 (vd vn vm va : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vEor3 vd vn vm va)))

def sha3Bcax (vd vn vm va : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vBcax vd vn vm va)))

def sha3Rax1 (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vRax1 vd vn vm)))

def sha3Xar (imm6 : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vXar imm6 vd vn vm)))

def sha3EncodingSamples : List (Instr × UInt32) :=
  [ (sha3Eor3 (x 0) (x 1) (x 2) (x 3), 0xCE020C20)
  , (sha3Eor3 (x 5) (x 6) (x 7) (x 8), 0xCE0720C5)
  , (sha3Eor3 (x 31) (x 30) (x 29) (x 28), 0xCE1D73DF)
  , (sha3Bcax (x 0) (x 1) (x 2) (x 3), 0xCE220C20)
  , (sha3Bcax (x 5) (x 6) (x 7) (x 8), 0xCE2720C5)
  , (sha3Bcax (x 31) (x 30) (x 29) (x 28), 0xCE3D73DF)
  , (sha3Rax1 (x 0) (x 1) (x 2), 0xCE628C20)
  , (sha3Rax1 (x 5) (x 6) (x 7), 0xCE678CC5)
  , (sha3Rax1 (x 31) (x 30) (x 29), 0xCE7D8FDF)
  , (sha3Xar 0 (x 0) (x 1) (x 2), 0xCE820020)
  , (sha3Xar 1 (x 0) (x 1) (x 2), 0xCE820420)
  , (sha3Xar 32 (x 0) (x 1) (x 2), 0xCE828020)
  , (sha3Xar 63 (x 0) (x 1) (x 2), 0xCE82FC20)
  , (sha3Xar 45 (x 5) (x 6) (x 7), 0xCE87B4C5)
  , (sha3Xar 63 (x 31) (x 30) (x 29), 0xCE9DFFDF)
  ]

theorem sha3_vec_encodings :
    sha3EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (sha3Xar 64 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def sha3Fp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def sha3Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def sha3Check : Bool :=
  let v1 : VReg := { lo := 0x0123456789ABCDEF, hi := 0x1122334455667788 }
  let v2 : VReg := { lo := 0x0F0E0D0C0B0A0908, hi := 0x1F1E1D1C1B1A1918 }
  let v3 : VReg := { lo := 0x0A0B0C0D0E0F1011, hi := 0x2021222324252627 }
  let s0 : State :=
    { pc := 0x4000
      fp := sha3Fp [(1, v1), (2, v2), (3, v3)] }
  let e : VReg := (sha3Run s0 (sha3Eor3 (x 0) (x 1) (x 2) (x 3))).fp.getV (x 0)
  let b : VReg := (sha3Run s0 (sha3Bcax (x 0) (x 1) (x 2) (x 3))).fp.getV (x 0)
  let r : VReg := (sha3Run s0 (sha3Rax1 (x 0) (x 1) (x 2))).fp.getV (x 0)
  let x1 : VReg := (sha3Run s0 (sha3Xar 1 (x 0) (x 1) (x 2))).fp.getV (x 0)
  let x32 : VReg := (sha3Run s0 (sha3Xar 32 (x 0) (x 1) (x 2))).fp.getV (x 0)
  let x63 : VReg := (sha3Run s0 (sha3Xar 63 (x 0) (x 1) (x 2))).fp.getV (x 0)
  let x0 : VReg := (sha3Run s0 (sha3Xar 0 (x 0) (x 1) (x 2))).fp.getV (x 0)
  let eor0 : Bool := decide ((sha3Run s0 (sha3Eor3 (x 0) (x 1) (x 2) (x 3))).pc = 0x4004)
  decide (e.lo = 0x042644668CAED4F6) && decide (e.hi = 0x2E1D0C7B6A5948B7) &&
  decide (b.lo = 0x0427446788ABC4E7) && decide (b.hi = 0x0E3C2E584E7C6E90) &&
  decide (r.lo = 0x1F3F5F7F9FBFDFFF) && decide (r.hi = 0x2F1E097C635245B8) &&
  decide (x1.lo = 0x8716A435C150E273) && decide (x1.hi = 0x071E172C273E3748) &&
  decide (x32.lo = 0x82A1C4E70E2D486B) && decide (x32.hi = 0x4E7C6E900E3C2E58) &&
  decide (x63.lo = 0x1C5A90D7054389CE) && decide (x63.hi = 0x1C785CB09CF8DD20) &&
  decide (x0.lo = (v1.lo ^^^ v2.lo)) && decide (x0.hi = (v1.hi ^^^ v2.hi)) &&
  eor0

theorem sha3_vec_execution : sha3Check = true := by
  native_decide

theorem sha3_vec_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vEor3 (x 4) (x 1) (x 2) (x 3))) = true ∧
    miscNeedsFa64 (.smeZtOp (.vBcax (x 4) (x 1) (x 2) (x 3))) = true ∧
    miscNeedsFa64 (.smeZtOp (.vRax1 (x 4) (x 1) (x 2))) = true ∧
    miscNeedsFa64 (.smeZtOp (.vXar 1 (x 4) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (sha3Eor3 (x 4) (x 1) (x 2) (x 3)) = true ∧
    instrNeedsFa64 (sha3Bcax (x 4) (x 1) (x 2) (x 3)) = true ∧
    instrNeedsFa64 (sha3Rax1 (x 4) (x 1) (x 2)) = true ∧
    instrNeedsFa64 (sha3Xar 1 (x 4) (x 1) (x 2)) = true := by
  native_decide
