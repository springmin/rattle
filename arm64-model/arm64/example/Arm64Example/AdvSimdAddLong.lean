-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD widening add/subtract SADDL/UADDL/SSUBL/USUBL (low and high). -/

def advAddLong (isUnsigned subtract high : Bool) (srcBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAddLong isUnsigned subtract high srcBits vd vn vm)))

def addLongEncodingSamples : List (Instr × UInt32) :=
  [ (advAddLong false false false 8 (x 0) (x 1) (x 2), 0x0E220020)
  , (advAddLong false false true 8 (x 0) (x 1) (x 2), 0x4E220020)
  , (advAddLong false false false 16 (x 0) (x 1) (x 2), 0x0E620020)
  , (advAddLong false false true 16 (x 0) (x 1) (x 2), 0x4E620020)
  , (advAddLong false false false 32 (x 0) (x 1) (x 2), 0x0EA20020)
  , (advAddLong false false true 32 (x 0) (x 1) (x 2), 0x4EA20020)
  , (advAddLong true false false 8 (x 0) (x 1) (x 2), 0x2E220020)
  , (advAddLong true false true 8 (x 0) (x 1) (x 2), 0x6E220020)
  , (advAddLong true false false 16 (x 0) (x 1) (x 2), 0x2E620020)
  , (advAddLong true false true 16 (x 0) (x 1) (x 2), 0x6E620020)
  , (advAddLong true false false 32 (x 0) (x 1) (x 2), 0x2EA20020)
  , (advAddLong true false true 32 (x 0) (x 1) (x 2), 0x6EA20020)
  , (advAddLong false true false 8 (x 0) (x 1) (x 2), 0x0E222020)
  , (advAddLong false true true 8 (x 0) (x 1) (x 2), 0x4E222020)
  , (advAddLong false true false 16 (x 0) (x 1) (x 2), 0x0E622020)
  , (advAddLong false true true 16 (x 0) (x 1) (x 2), 0x4E622020)
  , (advAddLong false true false 32 (x 0) (x 1) (x 2), 0x0EA22020)
  , (advAddLong false true true 32 (x 0) (x 1) (x 2), 0x4EA22020)
  , (advAddLong true true false 8 (x 0) (x 1) (x 2), 0x2E222020)
  , (advAddLong true true true 8 (x 0) (x 1) (x 2), 0x6E222020)
  , (advAddLong true true false 16 (x 0) (x 1) (x 2), 0x2E622020)
  , (advAddLong true true true 16 (x 0) (x 1) (x 2), 0x6E622020)
  , (advAddLong true true false 32 (x 0) (x 1) (x 2), 0x2EA22020)
  , (advAddLong true true true 32 (x 0) (x 1) (x 2), 0x6EA22020)
  ]

theorem adv_add_long_encodings :
    addLongEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_add_long_invalid_decoding :
    decode? 0x0EE20020 = none := by
  native_decide

def addLongFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def addLongRun (rn rm : VReg) (instr : Instr) : FpState :=
  let fp := addLongFp [(1, rn), (2, rm)]
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

theorem adv_add_long_execution :
    let r1 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false false 8 (x 3) (x 1) (x 2))
    let r2 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false true 8 (x 3) (x 1) (x 2))
    let r3 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false false 16 (x 3) (x 1) (x 2))
    let r4 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false true 16 (x 3) (x 1) (x 2))
    let r5 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false false 32 (x 3) (x 1) (x 2))
    let r6 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false false true 32 (x 3) (x 1) (x 2))
    let r7 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false false 8 (x 3) (x 1) (x 2))
    let r8 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false true 8 (x 3) (x 1) (x 2))
    let r9 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false false 16 (x 3) (x 1) (x 2))
    let r10 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false true 16 (x 3) (x 1) (x 2))
    let r11 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false false 32 (x 3) (x 1) (x 2))
    let r12 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true false true 32 (x 3) (x 1) (x 2))
    let r13 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true false 8 (x 3) (x 1) (x 2))
    let r14 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true true 8 (x 3) (x 1) (x 2))
    let r15 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true false 16 (x 3) (x 1) (x 2))
    let r16 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true true 16 (x 3) (x 1) (x 2))
    let r17 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true false 32 (x 3) (x 1) (x 2))
    let r18 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong false true true 32 (x 3) (x 1) (x 2))
    let r19 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true false 8 (x 3) (x 1) (x 2))
    let r20 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true true 8 (x 3) (x 1) (x 2))
    let r21 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true false 16 (x 3) (x 1) (x 2))
    let r22 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true true 16 (x 3) (x 1) (x 2))
    let r23 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true false 32 (x 3) (x 1) (x 2))
    let r24 := addLongRun { lo := 0x7FFE8100FF017F80, hi := 0x7E02008101FF807F } { lo := 0xFE0200817F80FF01, hi := 0x02FE8100FF017F80 } (advAddLong true true true 32 (x 3) (x 1) (x 2))
    r1.getV (x 3) = { lo := 0x007EFF81007EFF81, hi := 0x007D0000FF81FF81 } ∧
    r2.getV (x 3) = { lo := 0x00000000FFFFFFFF, hi := 0x00800000FF81FF81 } ∧
    r3.getV (x 3) = { lo := 0x00007E8100007E81, hi := 0x00007E00FFFF8181 } ∧
    r4.getV (x 3) = { lo := 0x00000100FFFFFFFF, hi := 0x00008100FFFF8181 } ∧
    r5.getV (x 3) = { lo := 0x000000007E827E81, hi := 0x000000007E008181 } ∧
    r6.getV (x 3) = { lo := 0x000000000100FFFF, hi := 0x0000000081008181 } ∧
    r7.getV (x 3) = { lo := 0x017E0081017E0081, hi := 0x017D010000810081 } ∧
    r8.getV (x 3) = { lo := 0x0100010000FF00FF, hi := 0x0080010000810081 } ∧
    r9.getV (x 3) = { lo := 0x00017E8100017E81, hi := 0x00017E0000008181 } ∧
    r10.getV (x 3) = { lo := 0x000101000000FFFF, hi := 0x0000810000008181 } ∧
    r11.getV (x 3) = { lo := 0x000000017E827E81, hi := 0x000000017E008181 } ∧
    r12.getV (x 3) = { lo := 0x000000010100FFFF, hi := 0x0000000081008181 } ∧
    r13.getV (x 3) = { lo := 0xFF8000810080FF7F, hi := 0x0081FFFCFF81007F } ∧
    r14.getV (x 3) = { lo := 0x0002FFFEFF0100FF, hi := 0x007C0004007FFF81 } ∧
    r15.getV (x 3) = { lo := 0xFFFF7F810000807F, hi := 0x000081FCFFFF807F } ∧
    r16.getV (x 3) = { lo := 0x000002FEFFFF00FF, hi := 0x00007B0400007F81 } ∧
    r17.getV (x 3) = { lo := 0xFFFFFFFF7F80807F, hi := 0x0000000081FC807F } ∧
    r18.getV (x 3) = { lo := 0x0000000002FE00FF, hi := 0x000000007B037F81 } ∧
    r19.getV (x 3) = { lo := 0x0080FF81FF80007F, hi := 0xFF8100FC0081FF7F } ∧
    r20.getV (x 3) = { lo := 0xFF0200FE0001FFFF, hi := 0x007CFF04FF7F0081 } ∧
    r21.getV (x 3) = { lo := 0x00007F81FFFF807F, hi := 0xFFFF81FC0000807F } ∧
    r22.getV (x 3) = { lo := 0xFFFF02FE000000FF, hi := 0x00007B04FFFF7F81 } ∧
    r23.getV (x 3) = { lo := 0x000000007F80807F, hi := 0xFFFFFFFF81FC807F } ∧
    r24.getV (x 3) = { lo := 0xFFFFFFFF02FE00FF, hi := 0x000000007B037F81 } := by
  native_decide
