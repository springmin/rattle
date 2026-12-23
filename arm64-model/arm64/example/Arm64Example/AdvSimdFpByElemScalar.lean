-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD floating-point by-element extensions: vector FMULX by
    element and scalar FMLA/FMLS/FMUL/FMULX by element for H/S/D. -/

def advFpByElem (kind : VFpByElemKind) (bits : UInt32) (q : Bool)
    (index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpByElem kind bits q index vd vn vm)))

def advFpByElemScalar (kind : VFpByElemKind) (bits : UInt32)
    (index : UInt32) (hd sn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpByElemScalar kind bits index hd sn vm)))

def beEncodingSamples : List (Instr × UInt32) :=
  [ (advFpByElem .fmulx 32 false 0 (x 0) (x 1) (x 2), 0x2F829020)
  , (advFpByElem .fmulx 32 false 3 (x 0) (x 1) (x 2), 0x2FA29820)
  , (advFpByElem .fmulx 32 true 0 (x 0) (x 1) (x 2), 0x6F829020)
  , (advFpByElem .fmulx 32 true 3 (x 0) (x 1) (x 2), 0x6FA29820)
  , (advFpByElem .fmulx 16 false 0 (x 0) (x 1) (x 2), 0x2F029020)
  , (advFpByElem .fmulx 16 false 7 (x 0) (x 1) (x 2), 0x2F329820)
  , (advFpByElem .fmulx 16 true 0 (x 0) (x 1) (x 2), 0x6F029020)
  , (advFpByElem .fmulx 16 true 7 (x 0) (x 1) (x 2), 0x6F329820)
  , (advFpByElem .fmulx 64 true 0 (x 0) (x 1) (x 2), 0x6FC29020)
  , (advFpByElem .fmulx 64 true 1 (x 0) (x 1) (x 2), 0x6FC29820)
  , (advFpByElemScalar .fmla 16 5 (x 0) (x 1) (x 2), 0x5F121820)
  , (advFpByElemScalar .fmls 16 5 (x 0) (x 1) (x 2), 0x5F125820)
  , (advFpByElemScalar .fmul 16 5 (x 0) (x 1) (x 2), 0x5F129820)
  , (advFpByElemScalar .fmulx 16 5 (x 0) (x 1) (x 2), 0x7F129820)
  , (advFpByElemScalar .fmla 32 3 (x 0) (x 1) (x 2), 0x5FA21820)
  , (advFpByElemScalar .fmls 32 3 (x 0) (x 1) (x 2), 0x5FA25820)
  , (advFpByElemScalar .fmul 32 3 (x 0) (x 1) (x 2), 0x5FA29820)
  , (advFpByElemScalar .fmulx 32 3 (x 0) (x 1) (x 2), 0x7FA29820)
  , (advFpByElemScalar .fmla 64 1 (x 0) (x 1) (x 2), 0x5FC21820)
  , (advFpByElemScalar .fmls 64 1 (x 0) (x 1) (x 2), 0x5FC25820)
  , (advFpByElemScalar .fmul 64 1 (x 0) (x 1) (x 2), 0x5FC29820)
  , (advFpByElemScalar .fmulx 64 1 (x 0) (x 1) (x 2), 0x7FC29820)
  , (advFpByElemScalar .fmulx 32 0 (x 0) (x 1) (x 2), 0x7F829020)
  ]

theorem adv_fp_by_elem2_encodings :
    beEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFpByElem .fmulx 16 false 0 (x 0) (x 1) (x 16)) = 0 ∧
    encode (advFpByElemScalar .fmulx 16 0 (x 0) (x 1) (x 16)) = 0 ∧
    encode (advFpByElemScalar .fmla 8 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpByElemScalar .fmul 32 4 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def beFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def beRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x11000, fp := beFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def beWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def beSVn : VReg := { lo := 0xC00000003FC00000, hi := 0x4080000040500000 }
def beSVm : VReg := { lo := 0xC040000040000000, hi := 0x40E000003F000000 }
def beSSpVn : VReg := { lo := 0x8000000000000000, hi := 0x7F8000017FC00001 }
def beSSpVm : VReg := { lo := 0x3F800000FF800000, hi := 0x4040000040000000 }
def beHVn : VReg := { lo := 0x4400420040003C00, hi := 0x4800470046004500 }
def beHVm : VReg := { lo := 0x430041003E003800, hi := 0x4780468045804480 }
def beDVn : VReg := { lo := 0x3FF8000000000000, hi := 0xC002000000000000 }
def beDVm : VReg := { lo := 0x4008000000000000, hi := 0x4012000000000000 }
def beHdst : VReg := { lo := 0x3C00, hi := 0 }
def beHsn : VReg := { lo := 0x4000, hi := 0 }
def beHdstInit : VReg := { lo := 0xFFFFFFFFFFFF3C00, hi := 0xFFFFFFFFFFFFFFFF }
def beSdst : VReg := { lo := 0x41200000, hi := 0 }
def beSsn : VReg := { lo := 0x3FC00000, hi := 0 }
def beSdstInit : VReg := { lo := 0xFFFFFFFF41200000, hi := 0xFFFFFFFFFFFFFFFF }
def beDdst : VReg := { lo := 0x4059000000000000, hi := 0 }
def beDsn : VReg := { lo := 0x3FF8000000000000, hi := 0 }
def beDdstInit : VReg := { lo := 0x4059000000000000, hi := 0xFFFFFFFFFFFFFFFF }
def beZero : VReg := { lo := 0, hi := 0 }
def beAllOnes : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }

def beExecCheck : Bool :=
  beWords (beRun beAllOnes beSVn beSVm
    (advFpByElem .fmulx 32 false 0 (x 0) (x 1) (x 2))) ==
      [0x40400000, 0xC0800000, 0, 0] &&
  beWords (beRun beAllOnes beSVn beSVm
    (advFpByElem .fmulx 32 false 3 (x 0) (x 1) (x 2))) ==
      [0x41280000, 0xC1600000, 0, 0] &&
  beWords (beRun beAllOnes beSVn beSVm
    (advFpByElem .fmulx 32 true 0 (x 0) (x 1) (x 2))) ==
      [0x40400000, 0xC0800000, 0x40D00000, 0x41000000] &&
  beWords (beRun beAllOnes beSVn beSVm
    (advFpByElem .fmulx 32 true 3 (x 0) (x 1) (x 2))) ==
      [0x41280000, 0xC1600000, 0x41B60000, 0x41E00000] &&
  beWords (beRun beAllOnes beHVn beHVm
    (advFpByElem .fmulx 16 false 0 (x 0) (x 1) (x 2))) ==
      [0x3C003800, 0x40003E00, 0, 0] &&
  beWords (beRun beAllOnes beHVn beHVm
    (advFpByElem .fmulx 16 false 7 (x 0) (x 1) (x 2))) ==
      [0x4B804780, 0x4F804DA0, 0, 0] &&
  beWords (beRun beAllOnes beHVn beHVm
    (advFpByElem .fmulx 16 true 0 (x 0) (x 1) (x 2))) ==
      [0x3C003800, 0x40003E00, 0x42004100, 0x44004300] &&
  beWords (beRun beAllOnes beHVn beHVm
    (advFpByElem .fmulx 16 true 7 (x 0) (x 1) (x 2))) ==
      [0x4B804780, 0x4F804DA0, 0x51A050B0, 0x53805290] &&
  beWords (beRun beAllOnes beDVn beDVm
    (advFpByElem .fmulx 64 true 0 (x 0) (x 1) (x 2))) ==
      [0, 0x40120000, 0, 0xC01B0000] &&
  beWords (beRun beAllOnes beDVn beDVm
    (advFpByElem .fmulx 64 true 1 (x 0) (x 1) (x 2))) ==
      [0, 0x401B0000, 0, 0xC0244000] &&
  beWords (beRun beAllOnes beSSpVn beSSpVm
    (advFpByElem .fmulx 32 true 0 (x 0) (x 1) (x 2))) ==
      [0xC0000000, 0x40000000, 0x7FC00001, 0x7FC00001] &&
  beWords (beRun beHdstInit beHsn beHVm
    (advFpByElemScalar .fmla 16 5 (x 0) (x 1) (x 2))) ==
      [0x00004A00, 0, 0, 0] &&
  beWords (beRun beHdstInit beHsn beHVm
    (advFpByElemScalar .fmls 16 5 (x 0) (x 1) (x 2))) ==
      [0x0000C900, 0, 0, 0] &&
  beWords (beRun beAllOnes beHsn beHVm
    (advFpByElemScalar .fmul 16 5 (x 0) (x 1) (x 2))) ==
      [0x00004980, 0, 0, 0] &&
  beWords (beRun beAllOnes beHsn beHVm
    (advFpByElemScalar .fmulx 16 5 (x 0) (x 1) (x 2))) ==
      [0x00004980, 0, 0, 0] &&
  beWords (beRun beSdstInit beSsn beSVm
    (advFpByElemScalar .fmla 32 3 (x 0) (x 1) (x 2))) ==
      [0x41A40000, 0, 0, 0] &&
  beWords (beRun beSdstInit beSsn beSVm
    (advFpByElemScalar .fmls 32 3 (x 0) (x 1) (x 2))) ==
      [0xBF000000, 0, 0, 0] &&
  beWords (beRun beAllOnes beSsn beSVm
    (advFpByElemScalar .fmul 32 3 (x 0) (x 1) (x 2))) ==
      [0x41280000, 0, 0, 0] &&
  beWords (beRun beAllOnes beSsn beSVm
    (advFpByElemScalar .fmulx 32 3 (x 0) (x 1) (x 2))) ==
      [0x41280000, 0, 0, 0] &&
  beWords (beRun beDdstInit beDsn beDVm
    (advFpByElemScalar .fmla 64 1 (x 0) (x 1) (x 2))) ==
      [0, 0x405AB000, 0, 0] &&
  beWords (beRun beDdstInit beDsn beDVm
    (advFpByElemScalar .fmls 64 1 (x 0) (x 1) (x 2))) ==
      [0, 0x40575000, 0, 0] &&
  beWords (beRun beAllOnes beDsn beDVm
    (advFpByElemScalar .fmul 64 1 (x 0) (x 1) (x 2))) ==
      [0, 0x401B0000, 0, 0] &&
  beWords (beRun beAllOnes beDsn beDVm
    (advFpByElemScalar .fmulx 64 1 (x 0) (x 1) (x 2))) ==
      [0, 0x401B0000, 0, 0] &&
  beWords (beRun beAllOnes beZero beSSpVm
    (advFpByElemScalar .fmulx 32 0 (x 0) (x 1) (x 2))) ==
      [0xC0000000, 0, 0, 0]

theorem adv_fp_by_elem2_execution : beExecCheck = true := by
  native_decide

theorem adv_fp_by_elem2_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpByElemScalar .fmulx 32 0 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFpByElem .fmulx 64 true 1 (x 0) (x 1) (x 2)) = true := by
  native_decide
