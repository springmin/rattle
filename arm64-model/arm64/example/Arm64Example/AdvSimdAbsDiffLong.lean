-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD widening absolute difference SABDL/UABDL and accumulate SABAL/UABAL. -/

def advAbsDiffLong (isUnsigned accumulate high : Bool) (srcBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAbsDiffLong isUnsigned accumulate high srcBits vd vn vm)))

def absDiffLongEncodingSamples : List (Instr × UInt32) :=
  [ (advAbsDiffLong false false false 8 (x 0) (x 1) (x 2), 0x0E227020)
  , (advAbsDiffLong false false true 8 (x 0) (x 1) (x 2), 0x4E227020)
  , (advAbsDiffLong false false false 16 (x 0) (x 1) (x 2), 0x0E627020)
  , (advAbsDiffLong false false true 16 (x 0) (x 1) (x 2), 0x4E627020)
  , (advAbsDiffLong false false false 32 (x 0) (x 1) (x 2), 0x0EA27020)
  , (advAbsDiffLong false false true 32 (x 0) (x 1) (x 2), 0x4EA27020)
  , (advAbsDiffLong true false false 8 (x 0) (x 1) (x 2), 0x2E227020)
  , (advAbsDiffLong true false true 8 (x 0) (x 1) (x 2), 0x6E227020)
  , (advAbsDiffLong true false false 16 (x 0) (x 1) (x 2), 0x2E627020)
  , (advAbsDiffLong true false true 16 (x 0) (x 1) (x 2), 0x6E627020)
  , (advAbsDiffLong true false false 32 (x 0) (x 1) (x 2), 0x2EA27020)
  , (advAbsDiffLong true false true 32 (x 0) (x 1) (x 2), 0x6EA27020)
  , (advAbsDiffLong false true false 8 (x 0) (x 1) (x 2), 0x0E225020)
  , (advAbsDiffLong false true true 8 (x 0) (x 1) (x 2), 0x4E225020)
  , (advAbsDiffLong false true false 16 (x 0) (x 1) (x 2), 0x0E625020)
  , (advAbsDiffLong false true true 16 (x 0) (x 1) (x 2), 0x4E625020)
  , (advAbsDiffLong false true false 32 (x 0) (x 1) (x 2), 0x0EA25020)
  , (advAbsDiffLong false true true 32 (x 0) (x 1) (x 2), 0x4EA25020)
  , (advAbsDiffLong true true false 8 (x 0) (x 1) (x 2), 0x2E225020)
  , (advAbsDiffLong true true true 8 (x 0) (x 1) (x 2), 0x6E225020)
  , (advAbsDiffLong true true false 16 (x 0) (x 1) (x 2), 0x2E625020)
  , (advAbsDiffLong true true true 16 (x 0) (x 1) (x 2), 0x6E625020)
  , (advAbsDiffLong true true false 32 (x 0) (x 1) (x 2), 0x2EA25020)
  , (advAbsDiffLong true true true 32 (x 0) (x 1) (x 2), 0x6EA25020)
  ]

theorem adv_absdiff_long_encodings :
    absDiffLongEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_absdiff_long_invalid_decoding :
    decode? 0x0EE27020 = none := by
  native_decide

def absDiffLongFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def absDiffLongRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def absDiffLongState : FpState :=
  absDiffLongFp [
    (1, { lo := 0x7FFE8100FF017F80, hi := 0x0402F010AA550080 }),
    (2, { lo := 0x7E02008101FF807F, hi := 0x0204102055AAFF01 }),
    (3, { lo := 0x02FE10007FFF8001, hi := 0x3412F00FCC33AA55 })
  ]

theorem adv_absdiff_long_execution :
    let r1 := absDiffLongRun absDiffLongState (advAbsDiffLong false false false 8 (x 3) (x 1) (x 2))
    let r2 := absDiffLongRun absDiffLongState (advAbsDiffLong false false true 8 (x 3) (x 1) (x 2))
    let r3 := absDiffLongRun absDiffLongState (advAbsDiffLong true false false 8 (x 3) (x 1) (x 2))
    let r4 := absDiffLongRun absDiffLongState (advAbsDiffLong true false true 8 (x 3) (x 1) (x 2))
    let r5 := absDiffLongRun absDiffLongState (advAbsDiffLong false true false 8 (x 3) (x 1) (x 2))
    let r6 := absDiffLongRun absDiffLongState (advAbsDiffLong false true true 8 (x 3) (x 1) (x 2))
    let r7 := absDiffLongRun absDiffLongState (advAbsDiffLong true true false 8 (x 3) (x 1) (x 2))
    let r8 := absDiffLongRun absDiffLongState (advAbsDiffLong false false true 16 (x 3) (x 1) (x 2))
    let r9 := absDiffLongRun absDiffLongState (advAbsDiffLong true false false 16 (x 3) (x 1) (x 2))
    let r10 := absDiffLongRun absDiffLongState (advAbsDiffLong false true false 16 (x 3) (x 1) (x 2))
    let r11 := absDiffLongRun absDiffLongState (advAbsDiffLong false true true 16 (x 3) (x 1) (x 2))
    let r12 := absDiffLongRun absDiffLongState (advAbsDiffLong true true true 16 (x 3) (x 1) (x 2))
    let r13 := absDiffLongRun absDiffLongState (advAbsDiffLong false false false 32 (x 3) (x 1) (x 2))
    let r14 := absDiffLongRun absDiffLongState (advAbsDiffLong false false true 32 (x 3) (x 1) (x 2))
    let r15 := absDiffLongRun absDiffLongState (advAbsDiffLong true false false 32 (x 3) (x 1) (x 2))
    let r16 := absDiffLongRun absDiffLongState (advAbsDiffLong true false true 32 (x 3) (x 1) (x 2))
    let r17 := absDiffLongRun absDiffLongState (advAbsDiffLong false true false 32 (x 3) (x 1) (x 2))
    let r18 := absDiffLongRun absDiffLongState (advAbsDiffLong false true true 32 (x 3) (x 1) (x 2))
    let r19 := absDiffLongRun absDiffLongState (advAbsDiffLong true true false 32 (x 3) (x 1) (x 2))
    let r20 := absDiffLongRun absDiffLongState (advAbsDiffLong true true true 32 (x 3) (x 1) (x 2))
    r1.getV (x 3) = { lo := 0x0002000200FF00FF, hi := 0x00010004007F007F } ∧
    r2.getV (x 3) = { lo := 0x00AB00AB00010081, hi := 0x0002000200200010 } ∧
    r3.getV (x 3) = { lo := 0x00FE00FE00010001, hi := 0x000100FC00810081 } ∧
    r4.getV (x 3) = { lo := 0x0055005500FF007F, hi := 0x0002000200E00010 } ∧
    r5.getV (x 3) = { lo := 0x0300100280FE8100, hi := 0x3413F013CCB2AAD4 } ∧
    r6.getV (x 3) = { lo := 0x03A910AB80008082, hi := 0x3414F011CC53AA65 } ∧
    r7.getV (x 3) = { lo := 0x03FC10FE80008002, hi := 0x3413F10BCCB4AAD6 } ∧
    r8.getV (x 3) = { lo := 0x0000AB550000017F, hi := 0x000001FE00002010 } ∧
    r9.getV (x 3) = { lo := 0x0000FD02000000FF, hi := 0x000001FC0000807F } ∧
    r10.getV (x 3) = { lo := 0x02FE12FE80007F02, hi := 0x3412F20BCC3429D6 } ∧
    r11.getV (x 3) = { lo := 0x02FEBB557FFF8180, hi := 0x3412F20DCC33CA65 } ∧
    r12.getV (x 3) = { lo := 0x02FE64AB80007E82, hi := 0x3412F20DCC348A45 } ∧
    r13.getV (x 3) = { lo := 0x0000000002FE00FF, hi := 0x0000000001FC807F } ∧
    r14.getV (x 3) = { lo := 0x00000000AB55FE81, hi := 0x0000000001FEDFF0 } ∧
    r15.getV (x 3) = { lo := 0x00000000FD01FF01, hi := 0x0000000001FC807F } ∧
    r16.getV (x 3) = { lo := 0x0000000054AA017F, hi := 0x0000000001FEDFF0 } ∧
    r17.getV (x 3) = { lo := 0x02FE100082FD8100, hi := 0x3412F00FCE302AD4 } ∧
    r18.getV (x 3) = { lo := 0x02FE10012B557E82, hi := 0x3412F00FCE328A45 } ∧
    r19.getV (x 3) = { lo := 0x02FE10017D017F02, hi := 0x3412F00FCE302AD4 } ∧
    r20.getV (x 3) = { lo := 0x02FE1000D4A98180, hi := 0x3412F00FCE328A45 } := by
  native_decide
