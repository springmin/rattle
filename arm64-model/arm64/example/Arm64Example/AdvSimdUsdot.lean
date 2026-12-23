-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD USDOT unsigned-by-signed dot product: vector 2S/4S and
    indexed-element forms with 4-byte groups and 32-bit wrapping
    accumulation. -/

def advUsdot (indexed q : Bool) (index : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vUsdot indexed q index vd vn vm)))

def usdotEncodingSamples : List (Instr × UInt32) :=
  [ (advUsdot false false 0 (x 0) (x 1) (x 2), 0x0E829C20)
  , (advUsdot false true 0 (x 0) (x 1) (x 2), 0x4E829C20)
  , (advUsdot true false 0 (x 0) (x 1) (x 2), 0x0F82F020)
  , (advUsdot true false 1 (x 0) (x 1) (x 2), 0x0FA2F020)
  , (advUsdot true false 2 (x 0) (x 1) (x 2), 0x0F82F820)
  , (advUsdot true false 3 (x 0) (x 1) (x 2), 0x0FA2F820)
  , (advUsdot true true 0 (x 0) (x 1) (x 2), 0x4F82F020)
  , (advUsdot true true 3 (x 0) (x 1) (x 2), 0x4FA2F820)
  , (advUsdot false true 0 (x 5) (x 7) (x 11), 0x4E8B9CE5)
  , (advUsdot true true 2 (x 5) (x 7) (x 11), 0x4F8BF8E5)
  ]

theorem adv_usdot_encodings :
    usdotEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advUsdot true true 4 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def usdotFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def usdotRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x10000, fp := usdotFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def usdotWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def usdotVn : VReg := { lo := 0x0807060580FF0201, hi := 0x100FFE0D0C0B0A81 }
def usdotVm : VReg := { lo := 0x0100800000010001, hi := 0x018001000101FF02 }
def usdotVd : VReg := { lo := 0x000000C800000064, hi := 0x000001900000012C }

def usdotExecCheck : Bool :=
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot false true 0 (x 0) (x 1) (x 2))) ==
      [0x00000164, 0xFFFFFDD0, 0x0000023B, 0xFFFFFB1E] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot false false 0 (x 0) (x 1) (x 2))) ==
      [0x00000164, 0xFFFFFDD0, 0, 0] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true true 0 (x 0) (x 1) (x 2))) ==
      [0x00000164, 0x000000D4, 0x000001B8, 0x000001AC] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true true 1 (x 0) (x 1) (x 2))) ==
      [0xFFFFFFE4, 0xFFFFFDD0, 0xFFFFFC38, 0xFFFF82A0] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true true 2 (x 0) (x 1) (x 2))) ==
      [0x000001E3, 0x000000DB, 0x0000023B, 0x000000CB] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true true 3 (x 0) (x 1) (x 2))) ==
      [0xFFFF8166, 0xFFFFFD56, 0xFFFFFBC2, 0xFFFFFB1E] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true false 0 (x 0) (x 1) (x 2))) ==
      [0x00000164, 0x000000D4, 0, 0] &&
  usdotWords (usdotRun usdotVd usdotVn usdotVm
    (advUsdot true false 3 (x 0) (x 1) (x 2))) ==
      [0xFFFF8166, 0xFFFFFD56, 0, 0]

theorem adv_usdot_execution : usdotExecCheck = true := by
  native_decide

theorem adv_usdot_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vUsdot true true 2 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advUsdot false true 0 (x 0) (x 1) (x 2)) = true := by
  native_decide
