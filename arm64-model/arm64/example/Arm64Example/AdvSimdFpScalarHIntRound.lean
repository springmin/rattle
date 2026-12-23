-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar AdvSIMD FP16-to-integer-in-H-register conversions:
    FCVTNS/NU, FCVTPS/PU, FCVTMS/MU and FCVTAS/AU writing a 16-bit
    saturated integer result into the low half of Hd with upper bits 0. -/

def advFpScalarHIntRound (mode : FCvtIntSKind) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHIntRound mode rd rn)))

def scalarHIntRoundEncodingSamples : List (Instr × UInt32) :=
  [ (advFpScalarHIntRound .ns (x 0) (x 1), 0x5E79A820),
  (advFpScalarHIntRound .nu (x 0) (x 1), 0x7E79A820),
  (advFpScalarHIntRound .ps (x 0) (x 1), 0x5EF9A820),
  (advFpScalarHIntRound .pu (x 0) (x 1), 0x7EF9A820),
  (advFpScalarHIntRound .ms (x 0) (x 1), 0x5E79B820),
  (advFpScalarHIntRound .mu (x 0) (x 1), 0x7E79B820),
  (advFpScalarHIntRound .as (x 0) (x 1), 0x5E79C820),
  (advFpScalarHIntRound .au (x 0) (x 1), 0x7E79C820),
  (advFpScalarHIntRound .ns (x 5) (x 7), 0x5E79A8E5),
  (advFpScalarHIntRound .nu (x 5) (x 7), 0x7E79A8E5),
  (advFpScalarHIntRound .ps (x 5) (x 7), 0x5EF9A8E5),
  (advFpScalarHIntRound .pu (x 5) (x 7), 0x7EF9A8E5),
  (advFpScalarHIntRound .ms (x 5) (x 7), 0x5E79B8E5),
  (advFpScalarHIntRound .mu (x 5) (x 7), 0x7E79B8E5),
  (advFpScalarHIntRound .as (x 5) (x 7), 0x5E79C8E5),
  (advFpScalarHIntRound .au (x 5) (x 7), 0x7E79C8E5)
  ]

theorem adv_fp_scalar_h_int_round_encodings :
    scalarHIntRoundEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def hirFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def hirRun (hs : VReg) (instr : Instr) : VReg :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := { pc := 0x17000, fp := hirFp [(0, vd), (1, hs)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def hirWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def hirH0 : VReg := { lo := 0x3E00, hi := 0 }
def hirH1 : VReg := { lo := 0x4100, hi := 0 }
def hirH2 : VReg := { lo := 0xBE00, hi := 0 }
def hirH3 : VReg := { lo := 0xC100, hi := 0 }
def hirH4 : VReg := { lo := 0x3400, hi := 0 }
def hirH5 : VReg := { lo := 0xB400, hi := 0 }
def hirH6 : VReg := { lo := 0x7C00, hi := 0 }
def hirH7 : VReg := { lo := 0xFC00, hi := 0 }
def hirH8 : VReg := { lo := 0x7E01, hi := 0 }
def hirH9 : VReg := { lo := 0x7C01, hi := 0 }

def hirExecCheck : Bool :=
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x00000001, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0x00000001, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH0
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x00000003, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0x00000003, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0x00000002, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x00000003, 0, 0, 0] &&
  hirWords (hirRun hirH1
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0x00000003, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x0000FFFE, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x0000FFFE, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x0000FFFE, 0, 0, 0] &&
  hirWords (hirRun hirH2
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x0000FFFE, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x0000FFFE, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x0000FFFD, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x0000FFFD, 0, 0, 0] &&
  hirWords (hirRun hirH3
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x00000001, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0x00000001, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH4
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH5
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x00007FFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x00007FFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x00007FFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x00007FFF, 0, 0, 0] &&
  hirWords (hirRun hirH6
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0x0000FFFF, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0x00008000, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0x00008000, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0x00008000, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0x00008000, 0, 0, 0] &&
  hirWords (hirRun hirH7
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH8
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .ns (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .nu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .ps (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .pu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .ms (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .mu (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .as (x 0) (x 1))) ==
      [0, 0, 0, 0] &&
  hirWords (hirRun hirH9
    (advFpScalarHIntRound .au (x 0) (x 1))) ==
      [0, 0, 0, 0]

theorem adv_fp_scalar_h_int_round_execution : hirExecCheck = true := by
  native_decide

theorem adv_fp_scalar_h_int_round_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpScalarHIntRound .ns (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpScalarHIntRound .au (x 0) (x 1)) = true := by
  native_decide
