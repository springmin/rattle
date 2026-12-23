-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FP16 to GPR rounded integer conversions: FCVTNS/NU, FCVTPS/
    PU, FCVTMS/MU and FCVTAS/AU for W/X destinations. -/

def advFpScalarHRoundCvt (mode : FCvtIntSKind) (is64 : Bool)
    (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHRoundCvt mode is64 rd rn)))

def scalarHRoundEncodingSamples : List (Instr × UInt32) :=
  [ (advFpScalarHRoundCvt .ns false (x 0) (x 1), 0x1EE00020),
  (advFpScalarHRoundCvt .ns true (x 0) (x 1), 0x9EE00020),
  (advFpScalarHRoundCvt .nu false (x 0) (x 1), 0x1EE10020),
  (advFpScalarHRoundCvt .nu true (x 0) (x 1), 0x9EE10020),
  (advFpScalarHRoundCvt .ps false (x 0) (x 1), 0x1EE80020),
  (advFpScalarHRoundCvt .ps true (x 0) (x 1), 0x9EE80020),
  (advFpScalarHRoundCvt .pu false (x 0) (x 1), 0x1EE90020),
  (advFpScalarHRoundCvt .pu true (x 0) (x 1), 0x9EE90020),
  (advFpScalarHRoundCvt .ms false (x 0) (x 1), 0x1EF00020),
  (advFpScalarHRoundCvt .ms true (x 0) (x 1), 0x9EF00020),
  (advFpScalarHRoundCvt .mu false (x 0) (x 1), 0x1EF10020),
  (advFpScalarHRoundCvt .mu true (x 0) (x 1), 0x9EF10020),
  (advFpScalarHRoundCvt .as false (x 0) (x 1), 0x1EE40020),
  (advFpScalarHRoundCvt .as true (x 0) (x 1), 0x9EE40020),
  (advFpScalarHRoundCvt .au false (x 0) (x 1), 0x1EE50020),
  (advFpScalarHRoundCvt .au true (x 0) (x 1), 0x9EE50020),
  (advFpScalarHRoundCvt .ns false (x 5) (x 7), 0x1EE000E5),
  (advFpScalarHRoundCvt .mu true (x 5) (x 7), 0x9EF100E5),
  (advFpScalarHRoundCvt .as false (x 5) (x 7), 0x1EE400E5),
  (advFpScalarHRoundCvt .au true (x 5) (x 7), 0x9EE500E5)
  ]

theorem adv_fp_scalar_h_round_encodings :
    scalarHRoundEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def hrFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def hrRunGpr (hs : VReg) (instr : Instr) : List UInt64 :=
  let s0 : State := { pc := 0x15000, fp := hrFp [(1, hs)] }
  match exec s0 instr with
  | .running s' =>
      let v := s'.getReg (x 0)
      [v &&& 0xFFFFFFFF, v >>> 32, v &&& 0xFFFFFFFF, v >>> 32]
  | _ => []

def hrH0 : VReg := { lo := 0x3E00, hi := 0 }
def hrH1 : VReg := { lo := 0x4100, hi := 0 }
def hrH2 : VReg := { lo := 0xBE00, hi := 0 }
def hrH3 : VReg := { lo := 0xC100, hi := 0 }
def hrH4 : VReg := { lo := 0x3400, hi := 0 }
def hrH5 : VReg := { lo := 0xB400, hi := 0 }
def hrH6 : VReg := { lo := 0x7C00, hi := 0 }
def hrH7 : VReg := { lo := 0x7E01, hi := 0 }

def hrExecCheck : Bool :=
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH0
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0x00000002, 0, 0x00000002, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH1
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0x00000003, 0, 0x00000003, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0xFFFFFFFE, 0, 0xFFFFFFFE, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0xFFFFFFFE, 0, 0xFFFFFFFE, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0xFFFFFFFE, 0, 0xFFFFFFFE, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH2
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0xFFFFFFFE, 0, 0xFFFFFFFE, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0xFFFFFFFE, 0, 0xFFFFFFFE, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0xFFFFFFFD, 0, 0xFFFFFFFD, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0xFFFFFFFD, 0xFFFFFFFF, 0xFFFFFFFD, 0xFFFFFFFF] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0xFFFFFFFD, 0, 0xFFFFFFFD, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0xFFFFFFFD, 0xFFFFFFFF, 0xFFFFFFFD, 0xFFFFFFFF] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH3
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0x00000001, 0, 0x00000001, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH4
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH5
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0x7FFFFFFF, 0, 0x7FFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0x7FFFFFFF, 0, 0x7FFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0x7FFFFFFF, 0, 0x7FFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0x7FFFFFFF, 0, 0x7FFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0xFFFFFFFF, 0, 0xFFFFFFFF, 0] &&
  hrRunGpr hrH6
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ns false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ns true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .nu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .nu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ps false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ps true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .pu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .pu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ms false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .ms true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .mu false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .mu true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .as false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .as true (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .au false (x 0) (x 1)) ==
      [0, 0, 0, 0] &&
  hrRunGpr hrH7
    (advFpScalarHRoundCvt .au true (x 0) (x 1)) ==
      [0, 0, 0, 0]

theorem adv_fp_scalar_h_round_execution : hrExecCheck = true := by
  native_decide

theorem adv_fp_scalar_h_round_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpScalarHRoundCvt .ns false (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpScalarHRoundCvt .au true (x 0) (x 1)) = true := by
  native_decide
