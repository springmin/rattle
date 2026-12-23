-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FP16 compare, rounding, move and conversion instructions:
    FCMP/FCMPE/zero forms, FRINTN/P/M/Z/A/X/I, FMOV H,H and
    FCVT H<->S/D conversions. -/

def advFpScalarHCompare (isZero raising : Bool) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHCompare isZero raising rn rm)))

def advFpScalarHRint (mode : FRintSKind) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHRint mode rd rn)))

def advFpScalarHMove (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHMove rd rn)))

def advFpScalarHCvt (kind : FpHalfCvtKind) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHCvt kind rd rn)))

def scalarH2EncodingSamples : List (Instr × UInt32) :=
  [ (advFpScalarHCompare false false (x 0) (x 1), 0x1EE12000)
  , (advFpScalarHCompare false true (x 0) (x 1), 0x1EE12010)
  , (advFpScalarHCompare true false (x 0) (x 0), 0x1EE02008)
  , (advFpScalarHCompare true true (x 0) (x 0), 0x1EE02018)
  , (advFpScalarHCompare false false (x 5) (x 7), 0x1EE720A0)
  , (advFpScalarHRint .n (x 0) (x 1), 0x1EE44020)
  , (advFpScalarHRint .p (x 0) (x 1), 0x1EE4C020)
  , (advFpScalarHRint .m (x 0) (x 1), 0x1EE54020)
  , (advFpScalarHRint .z (x 0) (x 1), 0x1EE5C020)
  , (advFpScalarHRint .a (x 0) (x 1), 0x1EE64020)
  , (advFpScalarHRint .x (x 0) (x 1), 0x1EE74020)
  , (advFpScalarHRint .i (x 0) (x 1), 0x1EE7C020)
  , (advFpScalarHMove (x 0) (x 1), 0x1EE04020)
  , (advFpScalarHMove (x 5) (x 7), 0x1EE040E5)
  , (advFpScalarHCvt .hFromS (x 0) (x 1), 0x1E23C020)
  , (advFpScalarHCvt .hFromD (x 0) (x 1), 0x1E63C020)
  , (advFpScalarHCvt .sFromH (x 0) (x 1), 0x1EE24020)
  , (advFpScalarHCvt .dFromH (x 0) (x 1), 0x1EE2C020)
  ]

theorem adv_fp_scalar_h2_encodings :
    scalarH2EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def ch2Fp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def ch2Run (src : VReg) (instr : Instr) : VReg :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := { pc := 0x13000, fp := ch2Fp [(0, vd), (1, src)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def ch2Words (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def ch2CmpRun (x y : VReg) (instr : Instr) : Flags :=
  let s0 : State := { pc := 0x13000, fp := ch2Fp [(0, x), (1, y)] }
  match exec s0 instr with
  | .running s' => s'.flags
  | _ => {}

def ch2S0 : VReg := { lo := 0x3FC00000, hi := 0 }
def ch2S1 : VReg := { lo := 0x7FC00001, hi := 0 }
def ch2S2 : VReg := { lo := 0x7F800001, hi := 0 }
def ch2S3 : VReg := { lo := 0x40490FDB, hi := 0 }
def ch2D0 : VReg := { lo := 0x3FF8000000000000, hi := 0 }
def ch2D1 : VReg := { lo := 0x7FF8000000000001, hi := 0 }
def ch2D2 : VReg := { lo := 0x7FF0000000000001, hi := 0 }
def ch2D3 : VReg := { lo := 0x400921FB54442D18, hi := 0 }
def ch2H0 : VReg := { lo := 0x3E00, hi := 0 }
def ch2H1 : VReg := { lo := 0x7E01, hi := 0 }
def ch2H2 : VReg := { lo := 0x7C01, hi := 0 }
def ch2H3 : VReg := { lo := 0x4100, hi := 0 }
def ch2H4 : VReg := { lo := 0xC100, hi := 0 }
def ch2H5 : VReg := { lo := 0x3D00, hi := 0 }
def ch2H6 : VReg := { lo := 0x8000, hi := 0 }
def ch2H7 : VReg := { lo := 0x7C00, hi := 0 }

def ch2ExecCheck : Bool :=
  ch2Words (ch2Run ch2S0
    (advFpScalarHCvt .hFromS (x 0) (x 1))) ==
      [0x00003E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2S1
    (advFpScalarHCvt .hFromS (x 0) (x 1))) ==
      [0x00007E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2S2
    (advFpScalarHCvt .hFromS (x 0) (x 1))) ==
      [0x00007E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2S3
    (advFpScalarHCvt .hFromS (x 0) (x 1))) ==
      [0x00004248, 0, 0, 0] &&
  ch2Words (ch2Run ch2D0
    (advFpScalarHCvt .hFromD (x 0) (x 1))) ==
      [0x00003E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2D1
    (advFpScalarHCvt .hFromD (x 0) (x 1))) ==
      [0x00007E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2D2
    (advFpScalarHCvt .hFromD (x 0) (x 1))) ==
      [0x00007E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2D3
    (advFpScalarHCvt .hFromD (x 0) (x 1))) ==
      [0x00004248, 0, 0, 0] &&
  ch2Words (ch2Run ch2H0
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x3FC00000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x7FC02000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x7FC02000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x40200000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0xC0200000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H5
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x3FA00000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H6
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x80000000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H7
    (advFpScalarHCvt .sFromH (x 0) (x 1))) ==
      [0x7F800000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H0
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x3FF80000, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x7FF80400, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x7FF80400, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x40040000, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0xC0040000, 0, 0] &&
  ch2Words (ch2Run ch2H5
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x3FF40000, 0, 0] &&
  ch2Words (ch2Run ch2H6
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x80000000, 0, 0] &&
  ch2Words (ch2Run ch2H7
    (advFpScalarHCvt .dFromH (x 0) (x 1))) ==
      [0, 0x7FF00000, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .n (x 0) (x 1))) ==
      [0x00004000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .n (x 0) (x 1))) ==
      [0x0000C000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .n (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .n (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .p (x 0) (x 1))) ==
      [0x00004200, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .p (x 0) (x 1))) ==
      [0x0000C000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .p (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .p (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .m (x 0) (x 1))) ==
      [0x00004000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .m (x 0) (x 1))) ==
      [0x0000C200, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .m (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .m (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .z (x 0) (x 1))) ==
      [0x00004000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .z (x 0) (x 1))) ==
      [0x0000C000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .z (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .z (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .a (x 0) (x 1))) ==
      [0x00004200, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .a (x 0) (x 1))) ==
      [0x0000C200, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .a (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .a (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .x (x 0) (x 1))) ==
      [0x00004000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .x (x 0) (x 1))) ==
      [0x0000C000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .x (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .x (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHRint .i (x 0) (x 1))) ==
      [0x00004000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H4
    (advFpScalarHRint .i (x 0) (x 1))) ==
      [0x0000C000, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHRint .i (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHRint .i (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H0
    (advFpScalarHMove (x 0) (x 1))) ==
      [0x00003E00, 0, 0, 0] &&
  ch2Words (ch2Run ch2H1
    (advFpScalarHMove (x 0) (x 1))) ==
      [0x00007E01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H2
    (advFpScalarHMove (x 0) (x 1))) ==
      [0x00007C01, 0, 0, 0] &&
  ch2Words (ch2Run ch2H3
    (advFpScalarHMove (x 0) (x 1))) ==
      [0x00004100, 0, 0, 0]
  && ch2CmpRun ch2H0 ch2H0
      (advFpScalarHCompare false false (x 0) (x 1)) ==
      ⟨false, true, true, false⟩
  && ch2CmpRun ch2H0 ch2H3
      (advFpScalarHCompare false false (x 0) (x 1)) ==
      ⟨true, false, false, false⟩
  && ch2CmpRun ch2H3 ch2H0
      (advFpScalarHCompare false false (x 0) (x 1)) ==
      ⟨false, false, true, false⟩
  && ch2CmpRun ch2H1 ch2H0
      (advFpScalarHCompare false false (x 0) (x 1)) ==
      ⟨false, false, true, true⟩
  && ch2CmpRun ch2H2 ch2H0
      (advFpScalarHCompare false true (x 0) (x 1)) ==
      ⟨false, false, true, true⟩
  && ch2CmpRun ch2H6 ch2H0
      (advFpScalarHCompare true false (x 0) (x 0)) ==
      ⟨false, true, true, false⟩
  && ch2CmpRun ch2H1 ch2H0
      (advFpScalarHCompare true true (x 0) (x 0)) ==
      ⟨false, false, true, true⟩

theorem adv_fp_scalar_h2_execution : ch2ExecCheck = true := by
  native_decide

theorem adv_fp_scalar_h2_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpScalarHCompare false false (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpScalarHCvt .hFromS (x 0) (x 1)) = true := by
  native_decide
