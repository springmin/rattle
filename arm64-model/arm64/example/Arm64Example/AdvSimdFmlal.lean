-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP16 widening fused multiply-add/subtract long instructions:
    FMLAL/FMLAL2/FMLSL/FMLSL2 for 2S/4S destinations, low/upper source
    element selection and single-rounded FP32 accumulation. -/

def advFmlal (isSub isUpper q : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFmlal isSub isUpper q vd vn vm)))

def fmlalEncodingSamples : List (Instr × UInt32) :=
  [ (advFmlal false false false (x 0) (x 1) (x 2), 0x0E22EC20)
  , (advFmlal false false true (x 0) (x 1) (x 2), 0x4E22EC20)
  , (advFmlal false true false (x 0) (x 1) (x 2), 0x2E22CC20)
  , (advFmlal false true true (x 0) (x 1) (x 2), 0x6E22CC20)
  , (advFmlal true false false (x 0) (x 1) (x 2), 0x0EA2EC20)
  , (advFmlal true false true (x 0) (x 1) (x 2), 0x4EA2EC20)
  , (advFmlal true true false (x 0) (x 1) (x 2), 0x2EA2CC20)
  , (advFmlal true true true (x 0) (x 1) (x 2), 0x6EA2CC20)
  ]

theorem adv_fmlal_encodings :
    fmlalEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fmlalFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fmlalRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x7000, fp := fmlalFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def fmlalWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def fmlalExecCheck : Bool :=
  let v1 : VReg := { lo := 0x4400420040003C00, hi := 0x4800470046004500 }
  let v2 : VReg := { lo := 0x4000400040004000, hi := 0x4900490049004900 }
  let vd : VReg := { lo := 0x4348000042C80000, hi := 0x43C8000043960000 }
  fmlalWords (fmlalRun vd v1 v2 (advFmlal false false false (x 0) (x 1) (x 2))) ==
    [0x42CC0000, 0x434C0000, 0, 0] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal false false true (x 0) (x 1) (x 2))) ==
    [0x42CC0000, 0x434C0000, 0x43990000, 0x43CC0000] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal false true false (x 0) (x 1) (x 2))) ==
    [0x42D40000, 0x43500000, 0, 0] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal false true true (x 0) (x 1) (x 2))) ==
    [0x43160000, 0x43820000, 0x43B90000, 0x43F00000] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal true false false (x 0) (x 1) (x 2))) ==
    [0x42C40000, 0x43440000, 0, 0] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal true false true (x 0) (x 1) (x 2))) ==
    [0x42C40000, 0x43440000, 0x43930000, 0x43C40000] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal true true false (x 0) (x 1) (x 2))) ==
    [0x42BC0000, 0x43400000, 0, 0] &&
  fmlalWords (fmlalRun vd v1 v2 (advFmlal true true true (x 0) (x 1) (x 2))) ==
    [0x42480000, 0x430C0000, 0x43660000, 0x43A00000]

theorem adv_fmlal_execution : fmlalExecCheck = true := by
  native_decide

theorem adv_fmlal_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFmlal false true true (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFmlal true false false (x 0) (x 1) (x 2)) = true := by
  native_decide
