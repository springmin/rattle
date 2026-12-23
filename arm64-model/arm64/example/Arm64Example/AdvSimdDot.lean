-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD DOT product instructions SDOT/UDOT: 4S/2S vector forms,
    4-byte indexed-element forms with 0..3 group selection, signed
    and unsigned byte products, 32-bit wrapping accumulation, and
    upper-half zeroing for 2S destinations. -/

def advDot (isSigned indexed q : Bool) (index : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vDotProd isSigned indexed q index vd vn vm)))

def dotEncodingSamples : List (Instr × UInt32) :=
  [ (advDot true false true 0 (x 0) (x 1) (x 2), 0x4E829420)
  , (advDot true false false 0 (x 0) (x 1) (x 2), 0x0E829420)
  , (advDot false false true 0 (x 0) (x 1) (x 2), 0x6E829420)
  , (advDot false false false 0 (x 0) (x 1) (x 2), 0x2E829420)
  , (advDot true true true 0 (x 0) (x 1) (x 2), 0x4F82E020)
  , (advDot true true true 1 (x 0) (x 1) (x 2), 0x4FA2E020)
  , (advDot true true true 2 (x 0) (x 1) (x 2), 0x4F82E820)
  , (advDot true true true 3 (x 0) (x 1) (x 2), 0x4FA2E820)
  , (advDot true true false 0 (x 0) (x 1) (x 2), 0x0F82E020)
  , (advDot true true false 1 (x 0) (x 1) (x 2), 0x0FA2E020)
  , (advDot false true true 2 (x 0) (x 1) (x 2), 0x6F82E820)
  , (advDot false true false 3 (x 0) (x 1) (x 2), 0x2FA2E820)
  ]

theorem adv_dot_encodings :
    dotEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advDot true true true 4 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def dotFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def dotRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x3000, fp := dotFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def dotWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def dotExecCheck : Bool :=
  let v1 : VReg :=
    { lo := 0xFE03FF7F020180FF, hi := 0xFF0155AA40302010 }
  let v2 : VReg :=
    { lo := 0x0403020104FF0302, hi := 0x030302020101FFFF }
  let zero : VReg := {}
  let init : VReg :=
    { lo := 0x0000000200000001, hi := 0x0000000400000003 }
  dotWords (dotRun zero v1 v2 (advDot true false true 0 (x 0) (x 1) (x 2))) ==
    [0xFFFFFE85, 0x7E, 0x40, 0xFFFFFFFE] &&
  dotWords (dotRun zero v1 v2 (advDot true false false 0 (x 0) (x 1) (x 2))) ==
    [0xFFFFFE85, 0x7E, 0, 0] &&
  dotWords (dotRun zero v1 v2 (advDot false false true 0 (x 0) (x 1) (x 2))) ==
    [0x485, 0x67E, 0x3040, 0x4FE] &&
  dotWords (dotRun zero v1 v2 (advDot false false false 0 (x 0) (x 1) (x 2))) ==
    [0x485, 0x67E, 0, 0] &&
  dotWords (dotRun zero v1 v2 (advDot true true true 0 (x 0) (x 1) (x 2))) ==
    [0xFFFFFE85, 0xF0, 0x150, 0x4E] &&
  dotWords (dotRun zero v1 v2 (advDot true true true 1 (x 0) (x 1) (x 2))) ==
    [0xFFFFFF0A, 0x7E, 0x1E0, 0x53] &&
  dotWords (dotRun zero v1 v2 (advDot true true true 2 (x 0) (x 1) (x 2))) ==
    [0x84, 0xFFFFFF83, 0x40, 0x1] &&
  dotWords (dotRun zero v1 v2 (advDot true true true 3 (x 0) (x 1) (x 2))) ==
    [0xFFFFFF07, 0xFF, 0x1B0, 0xFFFFFFFE] &&
  dotWords (dotRun zero v1 v2 (advDot true true false 2 (x 0) (x 1) (x 2))) ==
    [0x84, 0xFFFFFF83, 0, 0] &&
  dotWords (dotRun zero v1 v2 (advDot false true true 1 (x 0) (x 1) (x 2))) ==
    [0x20A, 0x67E, 0x1E0, 0x553] &&
  dotWords (dotRun init v1 v2 (advDot true false true 0 (x 0) (x 1) (x 2))) ==
    [0xFFFFFE86, 0x80, 0x43, 2]

theorem adv_dot_execution : dotExecCheck = true := by
  native_decide

theorem adv_dot_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vDotProd true false true 0 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advDot true true true 1 (x 0) (x 1) (x 2)) = true := by
  native_decide
