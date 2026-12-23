-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FP16 arithmetic group: FADD/FSUB/FMUL/FDIV/FMAX/FMIN/
    FMAXNM/FMINNM/FABS/FNEG/FSQRT and FMADD/FMSUB/FNMADD/FNMSUB. -/

def advFpScalarH (op : FpScalarHKind) (rd rn rm ra : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarH op rd rn rm ra)))

def scalarHEncodingSamples : List (Instr × UInt32) :=
  [ (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0), 0x1EE22820)
  , (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0), 0x1EE23820)
  , (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0), 0x1EE20820)
  , (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0), 0x1EE21820)
  , (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0), 0x1EE24820)
  , (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0), 0x1EE25820)
  , (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0), 0x1EE26820)
  , (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0), 0x1EE27820)
  , (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0), 0x1EE0C020)
  , (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0), 0x1EE14020)
  , (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0), 0x1EE1C020)
  , (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3), 0x1FC20C20)
  , (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3), 0x1FC28C20)
  , (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3), 0x1FE20C20)
  , (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3), 0x1FE28C20)
  ]

theorem adv_fp_scalar_h_encodings :
    scalarHEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def shFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def shRun (h1 h2 h3 : VReg) (instr : Instr) : VReg :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := { pc := 0x12000, fp := shFp [(0, vd), (1, h1), (2, h2), (3, h3)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def shWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def sh0h1 : VReg := { lo := 0x3E00, hi := 0 }
def sh0h2 : VReg := { lo := 0x4000, hi := 0 }
def sh0h3 : VReg := { lo := 0x4900, hi := 0 }
def sh1h1 : VReg := { lo := 0x0, hi := 0 }
def sh1h2 : VReg := { lo := 0xFC00, hi := 0 }
def sh1h3 : VReg := { lo := 0x3C00, hi := 0 }
def sh2h1 : VReg := { lo := 0x7E01, hi := 0 }
def sh2h2 : VReg := { lo := 0x3C00, hi := 0 }
def sh2h3 : VReg := { lo := 0x4000, hi := 0 }
def sh3h1 : VReg := { lo := 0x7C01, hi := 0 }
def sh3h2 : VReg := { lo := 0x8000, hi := 0 }
def sh3h3 : VReg := { lo := 0xBC00, hi := 0 }
def sh4h1 : VReg := { lo := 0xC400, hi := 0 }
def sh4h2 : VReg := { lo := 0x4200, hi := 0 }
def sh4h3 : VReg := { lo := 0x4000, hi := 0 }

def shExecCheck : Bool :=
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004300, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000B800, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004200, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0))) ==
      [0x00003A00, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004000, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0))) ==
      [0x00003E00, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004000, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00003E00, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0))) ==
      [0x00003E00, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0))) ==
      [0x0000BE00, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0))) ==
      [0x00003CE6, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00004A80, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00004700, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000CA80, 0, 0, 0] &&
  shWords (shRun sh0h1 sh0h2 sh0h3
    (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000C700, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000FC00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007C00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0))) ==
      [0x00008000, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0))) ==
      [0, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000FC00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0))) ==
      [0, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000FC00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0))) ==
      [0, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0))) ==
      [0x00008000, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0))) ==
      [0, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh1h1 sh1h2 sh1h3
    (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00003C00, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00003C00, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0))) ==
      [0x0000FE01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000FE01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000FE01, 0, 0, 0] &&
  shWords (shRun sh2h1 sh2h2 sh2h3
    (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0))) ==
      [0x00007C01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0))) ==
      [0x0000FC01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000FE01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000FE01, 0, 0, 0] &&
  shWords (shRun sh3h1 sh3h2 sh3h3
    (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00007E01, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000BC00, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fsub (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000C700, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmul (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000CA00, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fdiv (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000BD55, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmax (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004200, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmin (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000C400, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmaxnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x00004200, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fminnm (x 0) (x 1) (x 2) (x 0))) ==
      [0x0000C400, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fabs (x 0) (x 1) (x 0) (x 0))) ==
      [0x00004400, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fneg (x 0) (x 1) (x 0) (x 0))) ==
      [0x00004400, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fsqrt (x 0) (x 1) (x 0) (x 0))) ==
      [0x00007E00, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000C900, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x00004B00, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fnmadd (x 0) (x 1) (x 2) (x 3))) ==
      [0x00004900, 0, 0, 0] &&
  shWords (shRun sh4h1 sh4h2 sh4h3
    (advFpScalarH .fnmsub (x 0) (x 1) (x 2) (x 3))) ==
      [0x0000CB00, 0, 0, 0]

theorem adv_fp_scalar_h_execution : shExecCheck = true := by
  native_decide

theorem adv_fp_scalar_h_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpScalarH .fadd (x 0) (x 1) (x 2) (x 0))) = true ∧
    instrNeedsFa64 (advFpScalarH .fmadd (x 0) (x 1) (x 2) (x 3)) = true := by
  native_decide
