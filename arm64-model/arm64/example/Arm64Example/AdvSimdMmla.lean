-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD I8MM integer matrix multiply-accumulate: SMMLA, UMMLA
    and USMMLA (2x8 by 8x2 int8 matrices into 2x2 int32 accumulators). -/

def advMmla (kind : SveMmlaKind) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vMmla kind vd vn vm)))

def mmlaEncodingSamples : List (Instr × UInt32) :=
  [ (advMmla .smmla (x 0) (x 1) (x 2), 0x4E82A420)
  , (advMmla .ummla (x 0) (x 1) (x 2), 0x6E82A420)
  , (advMmla .usmmla (x 0) (x 1) (x 2), 0x4E82AC20)
  ]

theorem adv_mmla_encodings :
    mmlaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x6E82AC20 = none := by
  native_decide

def mmlaFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def mmlaRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x8000, fp := mmlaFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def mmlaWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def mmlaExecCheck : Bool :=
  let vn : VReg := { lo := 0x0807060504030201, hi := 0x100F800D0C0B0AFF }
  let vm : VReg := { lo := 0x0001000100010001, hi := 0x0100010001008000 }
  let vd : VReg := { lo := 0x000000C800000064, hi := 0x000001900000012C }
  mmlaWords (mmlaRun vd vn vm (advMmla .smmla (x 0) (x 1) (x 2))) ==
    [0x00000074, 0xFFFFFFDA, 0x00000152, 0xFFFFFC2C] &&
  mmlaWords (mmlaRun vd vn vm (advMmla .ummla (x 0) (x 1) (x 2))) ==
    [0x00000074, 0x000001DA, 0x00000252, 0x0000072C] &&
  mmlaWords (mmlaRun vd vn vm (advMmla .usmmla (x 0) (x 1) (x 2))) ==
    [0x00000074, 0xFFFFFFDA, 0x00000252, 0xFFFFFD2C]

theorem adv_mmla_execution : mmlaExecCheck = true := by
  native_decide

theorem adv_mmla_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vMmla .ummla (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advMmla .usmmla (x 0) (x 1) (x 2)) = true := by
  native_decide
