-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD long saturating doubling multiply instructions SQDMULL,
    SQDMLAL and SQDMLSL, including the 2 (upper-half) source forms for
    H->S and S->D widening. -/

def advSqdmull (kind : VSqdmullKind) (isHigh : Bool) (srcBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSqdmull kind isHigh srcBits vd vn vm)))

def sqdmullEncodingSamples : List (Instr × UInt32) :=
  [ (advSqdmull .sqdmull false 16 (x 0) (x 1) (x 2), 0x0E62D020)
  , (advSqdmull .sqdmull true 16 (x 0) (x 1) (x 2), 0x4E62D020)
  , (advSqdmull .sqdmull false 32 (x 0) (x 1) (x 2), 0x0EA2D020)
  , (advSqdmull .sqdmull true 32 (x 0) (x 1) (x 2), 0x4EA2D020)
  , (advSqdmull .sqdmlal false 16 (x 0) (x 1) (x 2), 0x0E629020)
  , (advSqdmull .sqdmlal true 16 (x 0) (x 1) (x 2), 0x4E629020)
  , (advSqdmull .sqdmlal false 32 (x 0) (x 1) (x 2), 0x0EA29020)
  , (advSqdmull .sqdmlal true 32 (x 0) (x 1) (x 2), 0x4EA29020)
  , (advSqdmull .sqdmlsl false 16 (x 0) (x 1) (x 2), 0x0E62B020)
  , (advSqdmull .sqdmlsl true 16 (x 0) (x 1) (x 2), 0x4E62B020)
  , (advSqdmull .sqdmlsl false 32 (x 0) (x 1) (x 2), 0x0EA2B020)
  , (advSqdmull .sqdmlsl true 32 (x 0) (x 1) (x 2), 0x4EA2B020)
  ]

theorem adv_sqdmull_encodings :
    sqdmullEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advSqdmull .sqdmull false 8 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def sqdLongFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def sqdLongRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x6000, fp := sqdLongFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def sqdLongWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def sqdmullExecCheck : Bool :=
  let ha : VReg := { lo := 0x000180007FFF8000, hi := 0x0002FFFFC0004000 }
  let hb : VReg := { lo := 0x7FFF00017FFF8000, hi := 0x0003000240004000 }
  let hacc : VReg := { lo := 0x7FFFFFFFFFFFFFFF, hi := 0x1234567880000000 }
  let sa : VReg := { lo := 0x7FFFFFFF80000000, hi := 0xC000000040000000 }
  let sb : VReg := { lo := 0x7FFFFFFF80000000, hi := 0x4000000040000000 }
  let sacc : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x7FFFFFFFFFFFFFFF }
  let z : VReg := {}
  sqdLongWords (sqdLongRun z ha hb (advSqdmull .sqdmull false 16 (x 0) (x 1) (x 2))) ==
    [0x7FFFFFFF, 0x7FFE0002, 0xFFFF0000, 0x0000FFFE] &&
  sqdLongWords (sqdLongRun z ha hb (advSqdmull .sqdmull true 16 (x 0) (x 1) (x 2))) ==
    [0x20000000, 0xE0000000, 0xFFFFFFFC, 0x0000000C] &&
  sqdLongWords (sqdLongRun z sa sb (advSqdmull .sqdmull false 32 (x 0) (x 1) (x 2))) ==
    [0xFFFFFFFF, 0x7FFFFFFF, 0x00000002, 0x7FFFFFFE] &&
  sqdLongWords (sqdLongRun z sa sb (advSqdmull .sqdmull true 32 (x 0) (x 1) (x 2))) ==
    [0x00000000, 0x20000000, 0x00000000, 0xE0000000] &&
  sqdLongWords (sqdLongRun hacc ha hb (advSqdmull .sqdmlal false 16 (x 0) (x 1) (x 2))) ==
    [0x7FFFFFFE, 0x7FFFFFFF, 0x80000000, 0x12355676] &&
  sqdLongWords (sqdLongRun hacc ha hb (advSqdmull .sqdmlal true 16 (x 0) (x 1) (x 2))) ==
    [0x1FFFFFFF, 0x5FFFFFFF, 0x80000000, 0x12345684] &&
  sqdLongWords (sqdLongRun sacc sa sb (advSqdmull .sqdmlal false 32 (x 0) (x 1) (x 2))) ==
    [0xFFFFFFFE, 0x7FFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF] &&
  sqdLongWords (sqdLongRun sacc sa sb (advSqdmull .sqdmlal true 32 (x 0) (x 1) (x 2))) ==
    [0xFFFFFFFF, 0x1FFFFFFF, 0xFFFFFFFF, 0x5FFFFFFF] &&
  sqdLongWords (sqdLongRun hacc ha hb (advSqdmull .sqdmlsl false 16 (x 0) (x 1) (x 2))) ==
    [0x80000000, 0x0001FFFD, 0x80010000, 0x1233567A] &&
  sqdLongWords (sqdLongRun hacc ha hb (advSqdmull .sqdmlsl true 16 (x 0) (x 1) (x 2))) ==
    [0xDFFFFFFF, 0x7FFFFFFF, 0x80000004, 0x1234566C] &&
  sqdLongWords (sqdLongRun sacc sa sb (advSqdmull .sqdmlsl false 32 (x 0) (x 1) (x 2))) ==
    [0x00000000, 0x80000000, 0xFFFFFFFD, 0x00000001] &&
  sqdLongWords (sqdLongRun sacc sa sb (advSqdmull .sqdmlsl true 32 (x 0) (x 1) (x 2))) ==
    [0xFFFFFFFF, 0xDFFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF]

theorem adv_sqdmull_execution : sqdmullExecCheck = true := by
  native_decide

theorem adv_sqdmull_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vSqdmull .sqdmlal true 16 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advSqdmull .sqdmlsl false 32 (x 0) (x 1) (x 2)) = true := by
  native_decide
