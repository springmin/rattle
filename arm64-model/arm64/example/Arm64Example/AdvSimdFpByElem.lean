-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD floating-point by-element FMLA/FMLS/FMUL for 2S/4S,
    4H/8H and 2D forms with indexed source element selection. -/

def advFpByElem (kind : VFpByElemKind) (bits : UInt32) (q : Bool)
    (index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpByElem kind bits q index vd vn vm)))

def fpByElemEncodingSamples : List (Instr × UInt32) :=
  [ (advFpByElem .fmla 16 false 0 (x 0) (x 1) (x 2), 0x0F021020)
  , (advFpByElem .fmla 16 false 3 (x 0) (x 1) (x 2), 0x0F321020)
  , (advFpByElem .fmla 16 false 7 (x 0) (x 1) (x 2), 0x0F321820)
  , (advFpByElem .fmla 16 true 0 (x 0) (x 1) (x 2), 0x4F021020)
  , (advFpByElem .fmla 16 true 3 (x 0) (x 1) (x 2), 0x4F321020)
  , (advFpByElem .fmla 16 true 7 (x 0) (x 1) (x 2), 0x4F321820)
  , (advFpByElem .fmla 32 false 0 (x 0) (x 1) (x 2), 0x0F821020)
  , (advFpByElem .fmla 32 false 1 (x 0) (x 1) (x 2), 0x0FA21020)
  , (advFpByElem .fmla 32 false 2 (x 0) (x 1) (x 2), 0x0F821820)
  , (advFpByElem .fmla 32 false 3 (x 0) (x 1) (x 2), 0x0FA21820)
  , (advFpByElem .fmla 32 true 0 (x 0) (x 1) (x 2), 0x4F821020)
  , (advFpByElem .fmla 32 true 3 (x 0) (x 1) (x 2), 0x4FA21820)
  , (advFpByElem .fmla 64 true 0 (x 0) (x 1) (x 2), 0x4FC21020)
  , (advFpByElem .fmla 64 true 1 (x 0) (x 1) (x 2), 0x4FC21820)
  , (advFpByElem .fmls 32 true 1 (x 0) (x 1) (x 2), 0x4FA25020)
  , (advFpByElem .fmls 16 true 5 (x 0) (x 1) (x 2), 0x4F125820)
  , (advFpByElem .fmls 64 true 0 (x 0) (x 1) (x 2), 0x4FC25020)
  , (advFpByElem .fmul 32 true 2 (x 0) (x 1) (x 2), 0x4F829820)
  , (advFpByElem .fmul 16 false 2 (x 0) (x 1) (x 2), 0x0F229020)
  , (advFpByElem .fmul 16 true 5 (x 0) (x 1) (x 2), 0x4F129820)
  , (advFpByElem .fmul 32 false 2 (x 0) (x 1) (x 2), 0x0F829820)
  , (advFpByElem .fmul 64 true 1 (x 0) (x 1) (x 2), 0x4FC29820)
  , (advFpByElem .fmla 32 true 0 (x 0) (x 1) (x 16), 0x4F901020)
  , (advFpByElem .fmla 16 false 7 (x 0) (x 1) (x 15), 0x0F3F1820)
  ]

theorem adv_fp_by_elem_encodings :
    fpByElemEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFpByElem .fmla 8 true 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpByElem .fmla 16 false 0 (x 0) (x 1) (x 16)) = 0 ∧
    encode (advFpByElem .fmla 64 false 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpByElem .fmla 16 true 8 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpByElem .fmla 32 true 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpByElem .fmla 64 true 2 (x 0) (x 1) (x 2)) = 0 ∧
    decode? 0x0F421020 = none ∧
    decode? 0x0F00D020 = none ∧
    decode? 0x0FC21020 = none ∧
    decode? 0x4FE21020 = none := by
  native_decide

def fpByElemFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fpByElemRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0xC000, fp := fpByElemFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def fpByElemWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def peSvn : VReg := { lo := 0xC00000003FC00000, hi := 0x4080000040500000 }
def peSvm : VReg := { lo := 0xC040000040000000, hi := 0x40E000003F000000 }
def peSvd : VReg := { lo := 0x41A0000041200000, hi := 0x4220000041F00000 }
def peHvn : VReg := { lo := 0x4400420040003C00, hi := 0x4800470046004500 }
def peHvm : VReg := { lo := 0x430041003E003800, hi := 0x4780468045804480 }
def peHvd : VReg := { lo := 0x51004F804D004900, hi := 0x5500546053805240 }
def peDvn : VReg := { lo := 0x3FF8000000000000, hi := 0xC002000000000000 }
def peDvm : VReg := { lo := 0x4008000000000000, hi := 0x4012000000000000 }
def peDvd : VReg := { lo := 0x4059000000000000, hi := 0x4069000000000000 }

def fpByElemExecCheck : Bool :=
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmla 32 true 0 (x 0) (x 1) (x 2))) ==
      [0x41500000, 0x41800000, 0x42120000, 0x42400000] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmla 32 true 3 (x 0) (x 1) (x 2))) ==
      [0x41A40000, 0x40C00000, 0x42530000, 0x42880000] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmls 32 true 1 (x 0) (x 1) (x 2))) ==
      [0x41680000, 0x41600000, 0x421F0000, 0x42500000] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmul 32 true 2 (x 0) (x 1) (x 2))) ==
      [0x3F400000, 0xBF800000, 0x3FD00000, 0x40000000] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmla 32 false 2 (x 0) (x 1) (x 2))) ==
      [0x412C0000, 0x41980000, 0, 0] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmls 32 false 3 (x 0) (x 1) (x 2))) ==
      [0xBF000000, 0x42080000, 0, 0] &&
  fpByElemWords (fpByElemRun peSvd peSvn peSvm
    (advFpByElem .fmul 32 false 1 (x 0) (x 1) (x 2))) ==
      [0xC0900000, 0x40C00000, 0, 0] &&
  fpByElemWords (fpByElemRun peHvd peHvn peHvm
    (advFpByElem .fmla 16 false 0 (x 0) (x 1) (x 2))) ==
      [0x4D404940, 0x51404FE0, 0, 0] &&
  fpByElemWords (fpByElemRun peHvd peHvn peHvm
    (advFpByElem .fmla 16 true 7 (x 0) (x 1) (x 2))) ==
      [0x50604C60, 0x54605290, 0x56905578, 0x586057A8] &&
  fpByElemWords (fpByElemRun peHvd peHvn peHvm
    (advFpByElem .fmls 16 true 5 (x 0) (x 1) (x 2))) ==
      [0x48804480, 0x4C804AC0, 0x4EC04DA0, 0x50804FE0] &&
  fpByElemWords (fpByElemRun peHvd peHvn peHvm
    (advFpByElem .fmul 16 true 2 (x 0) (x 1) (x 2))) ==
      [0x45004100, 0x49004780, 0x4B804A40, 0x4D004C60] &&
  fpByElemWords (fpByElemRun peHvd peHvn peHvm
    (advFpByElem .fmul 16 false 3 (x 0) (x 1) (x 2))) ==
      [0x47004300, 0x4B004940, 0, 0] &&
  fpByElemWords (fpByElemRun peDvd peDvn peDvm
    (advFpByElem .fmla 64 true 0 (x 0) (x 1) (x 2))) ==
      [0, 0x405A2000, 0, 0x40682800] &&
  fpByElemWords (fpByElemRun peDvd peDvn peDvm
    (advFpByElem .fmls 64 true 1 (x 0) (x 1) (x 2))) ==
      [0, 0x40575000, 0, 0x406A4400] &&
  fpByElemWords (fpByElemRun peDvd peDvn peDvm
    (advFpByElem .fmul 64 true 0 (x 0) (x 1) (x 2))) ==
      [0, 0x40120000, 0, 0xC01B0000]

theorem adv_fp_by_elem_execution : fpByElemExecCheck = true := by
  native_decide

theorem adv_fp_by_elem_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpByElem .fmla 16 true 7 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFpByElem .fmul 64 true 1 (x 0) (x 1) (x 2)) = true := by
  native_decide
