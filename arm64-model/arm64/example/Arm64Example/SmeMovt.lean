-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 MOVT register/table transfers for ZT0. -/

theorem sme_movt_encodes :
    encode (.vFp (.misc (.smeZtOp (.movVector 0 (x 0))))) = 0xC04F03E0 ∧
    encode (.vFp (.misc (.smeZtOp (.movVector 1 (x 5))))) = 0xC04F13E5 ∧
    encode (.vFp (.misc (.smeZtOp (.movVector 2 (x 31))))) = 0xC04F23FF ∧
    encode (.vFp (.misc (.smeZtOp (.movVector 3 (x 10))))) = 0xC04F33EA ∧
    encode (.vFp (.misc (.smeZtOp (.movToTable 0 (x 0))))) = 0xC04E03E0 ∧
    encode (.vFp (.misc (.smeZtOp (.movToTable 7 (x 7))))) = 0xC04E73E7 ∧
    encode (.vFp (.misc (.smeZtOp (.movFromTable 4 (x 5))))) = 0xC04C43E5 := by
  decide +kernel

theorem sme_movt_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp (.movVector 0 (x 0)))))) =
      some (.vFp (.misc (.smeZtOp (.movVector 0 (x 0))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.movVector 1 (x 5)))))) =
      some (.vFp (.misc (.smeZtOp (.movVector 1 (x 5))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.movVector 3 (x 10)))))) =
      some (.vFp (.misc (.smeZtOp (.movVector 3 (x 10))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.movToTable 7 (x 7)))))) =
      some (.vFp (.misc (.smeZtOp (.movToTable 7 (x 7))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.movFromTable 4 (x 5)))))) =
      some (.vFp (.misc (.smeZtOp (.movFromTable 4 (x 5))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.loadMem (x 2)))))) =
      some (.vFp (.misc (.smeZtOp (.loadMem (x 2))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.storeMem (x 3)))))) =
      some (.vFp (.misc (.smeZtOp (.storeMem (x 3))))) := by
  decide +kernel

def smeBytesZl : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => smeBytesZl (i + 1) vs (acc.setLane 8 i v)

def smeBytesZ (vs : List UInt64) : ZReg := smeBytesZl 0 vs ZReg.zero

def smeInitZt0 : ZReg :=
  smeBytesZ [0,1,2,3,4,5,6,7, 8,9,10,11,12,13,14,15,
             16,17,18,19,20,21,22,23, 24,25,26,27,28,29,30,31,
             32,33,34,35,36,37,38,39, 40,41,42,43,44,45,46,47,
             48,49,50,51,52,53,54,55, 56,57,58,59,60,61,62,63]

def smeSrc16Z : ZReg :=
  smeBytesZ [0xA0,0xA1,0xA2,0xA3,0xA4,0xA5,0xA6,0xA7,
             0xA8,0xA9,0xAA,0xAB,0xAC,0xAD,0xAE,0xAF]

def smeSrc32Z : ZReg :=
  smeBytesZ [0xB0,0xB1,0xB2,0xB3,0xB4,0xB5,0xB6,0xB7,
             0xB8,0xB9,0xBA,0xBB,0xBC,0xBD,0xBE,0xBF,
             0xC0,0xC1,0xC2,0xC3,0xC4,0xC5,0xC6,0xC7,
             0xC8,0xC9,0xCA,0xCB,0xCC,0xCD,0xCE,0xCF]

theorem sme_movt_vector_vl128 :
    let r0 := smeMovtVectorZ smeInitZt0 smeSrc16Z 0 128
    let r1 := smeMovtVectorZ smeInitZt0 smeSrc16Z 1 128
    let r2 := smeMovtVectorZ smeInitZt0 smeSrc16Z 2 128
    let r3 := smeMovtVectorZ smeInitZt0 smeSrc16Z 3 128
    (r0.getLane 8 0 = 0xA0 ∧ r0.getLane 8 15 = 0xAF ∧
      r0.getLane 8 16 = 0 ∧ r0.getLane 8 63 = 0) ∧
    (r1.getLane 8 0 = 0 ∧ r1.getLane 8 15 = 15 ∧
      r1.getLane 8 16 = 0xA0 ∧ r1.getLane 8 31 = 0xAF ∧
      r1.getLane 8 32 = 32 ∧ r1.getLane 8 63 = 63) ∧
    (r2.getLane 8 0 = 0 ∧ r2.getLane 8 15 = 15 ∧
      r2.getLane 8 16 = 16 ∧ r2.getLane 8 32 = 0xA0 ∧
      r2.getLane 8 47 = 0xAF ∧ r2.getLane 8 48 = 48) ∧
    (r3.getLane 8 0 = 0 ∧ r3.getLane 8 47 = 47 ∧
      r3.getLane 8 48 = 0xA0 ∧ r3.getLane 8 63 = 0xAF) := by
  decide +kernel

theorem sme_movt_vector_vl256 :
    let r0 := smeMovtVectorZ smeInitZt0 smeSrc32Z 0 256
    let r1 := smeMovtVectorZ smeInitZt0 smeSrc32Z 1 256
    let r2 := smeMovtVectorZ smeInitZt0 smeSrc32Z 2 256
    let r3 := smeMovtVectorZ smeInitZt0 smeSrc32Z 3 256
    (r0.getLane 8 0 = 0xB0 ∧ r0.getLane 8 31 = 0xCF ∧
      r0.getLane 8 32 = 0 ∧ r0.getLane 8 63 = 0) ∧
    (r1.getLane 8 0 = 0 ∧ r1.getLane 8 31 = 31 ∧
      r1.getLane 8 32 = 0xB0 ∧ r1.getLane 8 63 = 0xCF) ∧
    (r2.getLane 8 0 = 0xB0 ∧ r2.getLane 8 31 = 0xCF ∧
      r2.getLane 8 32 = 32 ∧ r2.getLane 8 63 = 63) ∧
    (r3.getLane 8 0 = 0 ∧ r3.getLane 8 31 = 31 ∧
      r3.getLane 8 32 = 0xB0 ∧ r3.getLane 8 63 = 0xCF) := by
  decide +kernel

theorem sme_movt_scalar_offsets :
    let t0 := smeMovtToTable smeInitZt0 0 0x1122334455667788
    let t7 := smeMovtToTable smeInitZt0 7 0x99AABBCCDDEEFF00
    smeMovtFromTable t0 0 = 0x1122334455667788 ∧
    smeMovtFromTable t0 1 = 0x0F0E0D0C0B0A0908 ∧
    smeMovtFromTable t7 7 = 0x99AABBCCDDEEFF00 ∧
    smeMovtFromTable t7 6 = 0x3736353433323130 := by
  decide +kernel

def smeMovtExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             z := fun j => if j = (x 0) then smeSrc16Z else ZReg.zero }
    sme := { sm := true, zaActive := true, zt0 := smeInitZt0 } }

theorem sme_movt_exec :
    let s1 := match exec smeMovtExecState
        (.vFp (.misc (.smeZtOp (.movVector 1 (x 0))))) with
      | .running s => s
      | _ => {}
    let s2 := match exec s1
        (.vFp (.misc (.smeZtOp (.movToTable 3 (x 5))))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x2004 ∧
    s1.sme.zt0.getLane 8 0 = 0 ∧
    s1.sme.zt0.getLane 8 15 = 15 ∧
    s1.sme.zt0.getLane 8 16 = 0xA0 ∧
    s1.sme.zt0.getLane 8 31 = 0xAF ∧
    s1.sme.zt0.getLane 8 32 = 32 ∧
    s2.pc = 0x2008 ∧
    smeMovtFromTable s2.sme.zt0 3 = s2.getReg (x 5) := by
  decide +kernel
