-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FP16 <-> GPR conversion instructions: SCVTF/UCVTF H from
    W/X and FCVTZS/FCVTZU W/X from H, including truncation, saturation,
    infinities and NaNs. -/

def advFpScalarHIntCvt (kind : FpHIntCvtKind) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHIntCvt kind rd rn)))

def scalarHIntEncodingSamples : List (Instr × UInt32) :=
  [ (advFpScalarHIntCvt .scvtfW (x 0) (x 1), 0x1EE20020)
  , (advFpScalarHIntCvt .scvtfX (x 0) (x 1), 0x9EE20020)
  , (advFpScalarHIntCvt .ucvtfW (x 0) (x 1), 0x1EE30020)
  , (advFpScalarHIntCvt .ucvtfX (x 0) (x 1), 0x9EE30020)
  , (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1), 0x1EF80020)
  , (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1), 0x9EF80020)
  , (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1), 0x1EF90020)
  , (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1), 0x9EF90020)
  , (advFpScalarHIntCvt .scvtfW (x 5) (x 7), 0x1EE200E5)
  , (advFpScalarHIntCvt .scvtfX (x 5) (x 7), 0x9EE200E5)
  , (advFpScalarHIntCvt .fcvtzsW (x 5) (x 7), 0x1EF800E5)
  , (advFpScalarHIntCvt .fcvtzuX (x 5) (x 7), 0x9EF900E5)
  ]

theorem adv_fp_scalar_h_int_encodings :
    scalarHIntEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def hiFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def hiRunGpr (hs : VReg) (instr : Instr) : List UInt64 :=
  let s0 : State := { pc := 0x14000, fp := hiFp [(1, hs)] }
  match exec s0 instr with
  | .running s' =>
      let v := s'.getReg (x 0)
      [v &&& 0xFFFFFFFF, v >>> 32, v &&& 0xFFFFFFFF, v >>> 32]
  | _ => []

def hiRunFp (gpr : UInt64) (instr : Instr) : List UInt64 :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := ({ pc := 0x14000, fp := hiFp [(0, vd)] } : State).setReg (x 1) gpr
  match exec s0 instr with
  | .running s' =>
      let v := s'.fp.getV (x 0)
      [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]
  | _ => []

def hiH0 : VReg := { lo := 0x3F00, hi := 0 }
def hiH1 : VReg := { lo := 0xBF00, hi := 0 }
def hiH2 : VReg := { lo := 0x3C00, hi := 0 }
def hiH3 : VReg := { lo := 0x8000, hi := 0 }
def hiH4 : VReg := { lo := 0x7C00, hi := 0 }
def hiH5 : VReg := { lo := 0xFC00, hi := 0 }
def hiH6 : VReg := { lo := 0x7E01, hi := 0 }
def hiH7 : VReg := { lo := 0x7C01, hi := 0 }
def hiH8 : VReg := { lo := 0x7BFF, hi := 0 }
def hiH9 : VReg := { lo := 0xFBFF, hi := 0 }
def hiW0 : UInt64 := 0x1
def hiW1 : UInt64 := 0xFFFFFFFF
def hiW2 : UInt64 := 0x801
def hiW3 : UInt64 := 0xFFFEFFFF
def hiX0 : UInt64 := 0x1
def hiX1 : UInt64 := 0xFFFFFFFFFFFFFFFE
def hiX2 : UInt64 := 0x186A0
def hiX3 : UInt64 := 0x7FFFFFFFFFFFFFFF

def hiExecCheck : Bool :=
  hiRunGpr hiH0
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH0
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH1
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hiRunGpr hiH1
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH2
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH2
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH3
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH3
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH4
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0x7FFFFFFF, 0, 0x7FFFFFFF, 0] &&
  hiRunGpr hiH4
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hiRunGpr hiH5
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0x80000000, 0, 0x80000000, 0] &&
  hiRunGpr hiH5
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH6
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH6
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH7
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH7
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH8
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0x0000FFE0, 0, 0x0000FFE0, 0] &&
  hiRunGpr hiH8
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0x0000FFE0, 0, 0x0000FFE0, 0] &&
  hiRunGpr hiH9
    (advFpScalarHIntCvt .fcvtzsW (x 0) (x 1)) ==
      [0xFFFF0020, 0, 0xFFFF0020, 0] &&
  hiRunGpr hiH9
    (advFpScalarHIntCvt .fcvtzuW (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH0
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH0
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH1
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hiRunGpr hiH1
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH2
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH2
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hiRunGpr hiH3
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH3
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH4
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  hiRunGpr hiH4
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hiRunGpr hiH5
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0, 0x80000000, 0, 0x80000000] &&
  hiRunGpr hiH5
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH6
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH6
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH7
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH7
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunGpr hiH8
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0x0000FFE0, 0, 0x0000FFE0, 0] &&
  hiRunGpr hiH8
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0x0000FFE0, 0, 0x0000FFE0, 0] &&
  hiRunGpr hiH9
    (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) ==
      [0xFFFF0020, 0xFFFFFFFF, 0xFFFF0020, 0xFFFFFFFF] &&
  hiRunGpr hiH9
    (advFpScalarHIntCvt .fcvtzuX (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hiRunFp hiW0
    (advFpScalarHIntCvt .scvtfW (x 0) (x 1)) ==
      [0x00003C00, 0, 0, 0] &&
  hiRunFp hiW0
    (advFpScalarHIntCvt .ucvtfW (x 0) (x 1)) ==
      [0x00003C00, 0, 0, 0] &&
  hiRunFp hiW1
    (advFpScalarHIntCvt .scvtfW (x 0) (x 1)) ==
      [0x0000BC00, 0, 0, 0] &&
  hiRunFp hiW1
    (advFpScalarHIntCvt .ucvtfW (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiW2
    (advFpScalarHIntCvt .scvtfW (x 0) (x 1)) ==
      [0x00006800, 0, 0, 0] &&
  hiRunFp hiW2
    (advFpScalarHIntCvt .ucvtfW (x 0) (x 1)) ==
      [0x00006800, 0, 0, 0] &&
  hiRunFp hiW3
    (advFpScalarHIntCvt .scvtfW (x 0) (x 1)) ==
      [0x0000FC00, 0, 0, 0] &&
  hiRunFp hiW3
    (advFpScalarHIntCvt .ucvtfW (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiX0
    (advFpScalarHIntCvt .scvtfX (x 0) (x 1)) ==
      [0x00003C00, 0, 0, 0] &&
  hiRunFp hiX0
    (advFpScalarHIntCvt .ucvtfX (x 0) (x 1)) ==
      [0x00003C00, 0, 0, 0] &&
  hiRunFp hiX1
    (advFpScalarHIntCvt .scvtfX (x 0) (x 1)) ==
      [0x0000C000, 0, 0, 0] &&
  hiRunFp hiX1
    (advFpScalarHIntCvt .ucvtfX (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiX2
    (advFpScalarHIntCvt .scvtfX (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiX2
    (advFpScalarHIntCvt .ucvtfX (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiX3
    (advFpScalarHIntCvt .scvtfX (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0] &&
  hiRunFp hiX3
    (advFpScalarHIntCvt .ucvtfX (x 0) (x 1)) ==
      [0x00007C00, 0, 0, 0]

theorem adv_fp_scalar_h_int_execution : hiExecCheck = true := by
  native_decide

theorem adv_fp_scalar_h_int_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpScalarHIntCvt .scvtfW (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpScalarHIntCvt .fcvtzsX (x 0) (x 1)) = true := by
  native_decide
