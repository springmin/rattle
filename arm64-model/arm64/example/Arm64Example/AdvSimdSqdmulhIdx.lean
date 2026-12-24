-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD indexed-element SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH. -/

def advSqdmulhIdx (kind : VSqdmulhKind) (bits : UInt32) (q : Bool)
    (index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSqdmulhIdx kind bits q index vd vn vm)))

def sqdmulhIdxEncodingSamples : List (Instr × UInt32) :=
  [ (advSqdmulhIdx .sqdmulh 16 false 0 (x 0) (x 1) (x 2), 0x0F42C020)
  , (advSqdmulhIdx .sqdmulh 16 false 3 (x 0) (x 1) (x 2), 0x0F72C020)
  , (advSqdmulhIdx .sqdmulh 16 false 4 (x 0) (x 1) (x 2), 0x0F42C820)
  , (advSqdmulhIdx .sqdmulh 16 false 7 (x 0) (x 1) (x 2), 0x0F72C820)
  , (advSqdmulhIdx .sqdmulh 16 true 0 (x 0) (x 1) (x 2), 0x4F42C020)
  , (advSqdmulhIdx .sqdmulh 16 true 3 (x 0) (x 1) (x 2), 0x4F72C020)
  , (advSqdmulhIdx .sqdmulh 16 true 4 (x 0) (x 1) (x 2), 0x4F42C820)
  , (advSqdmulhIdx .sqdmulh 16 true 7 (x 0) (x 1) (x 2), 0x4F72C820)
  , (advSqdmulhIdx .sqdmulh 32 false 0 (x 0) (x 1) (x 2), 0x0F82C020)
  , (advSqdmulhIdx .sqdmulh 32 false 1 (x 0) (x 1) (x 2), 0x0FA2C020)
  , (advSqdmulhIdx .sqdmulh 32 false 2 (x 0) (x 1) (x 16), 0x0F90C820)
  , (advSqdmulhIdx .sqdmulh 32 false 3 (x 0) (x 1) (x 16), 0x0FB0C820)
  , (advSqdmulhIdx .sqdmulh 32 true 0 (x 0) (x 1) (x 2), 0x4F82C020)
  , (advSqdmulhIdx .sqdmulh 32 true 1 (x 0) (x 1) (x 2), 0x4FA2C020)
  , (advSqdmulhIdx .sqdmulh 32 true 2 (x 0) (x 1) (x 16), 0x4F90C820)
  , (advSqdmulhIdx .sqdmulh 32 true 3 (x 0) (x 1) (x 16), 0x4FB0C820)
  , (advSqdmulhIdx .sqrdmulh 16 false 0 (x 0) (x 1) (x 2), 0x0F42D020)
  , (advSqdmulhIdx .sqrdmulh 16 false 3 (x 0) (x 1) (x 2), 0x0F72D020)
  , (advSqdmulhIdx .sqrdmulh 16 false 4 (x 0) (x 1) (x 2), 0x0F42D820)
  , (advSqdmulhIdx .sqrdmulh 16 false 7 (x 0) (x 1) (x 2), 0x0F72D820)
  , (advSqdmulhIdx .sqrdmulh 16 true 0 (x 0) (x 1) (x 2), 0x4F42D020)
  , (advSqdmulhIdx .sqrdmulh 16 true 3 (x 0) (x 1) (x 2), 0x4F72D020)
  , (advSqdmulhIdx .sqrdmulh 16 true 4 (x 0) (x 1) (x 2), 0x4F42D820)
  , (advSqdmulhIdx .sqrdmulh 16 true 7 (x 0) (x 1) (x 2), 0x4F72D820)
  , (advSqdmulhIdx .sqrdmulh 32 false 0 (x 0) (x 1) (x 2), 0x0F82D020)
  , (advSqdmulhIdx .sqrdmulh 32 false 1 (x 0) (x 1) (x 2), 0x0FA2D020)
  , (advSqdmulhIdx .sqrdmulh 32 false 2 (x 0) (x 1) (x 16), 0x0F90D820)
  , (advSqdmulhIdx .sqrdmulh 32 false 3 (x 0) (x 1) (x 16), 0x0FB0D820)
  , (advSqdmulhIdx .sqrdmulh 32 true 0 (x 0) (x 1) (x 2), 0x4F82D020)
  , (advSqdmulhIdx .sqrdmulh 32 true 1 (x 0) (x 1) (x 2), 0x4FA2D020)
  , (advSqdmulhIdx .sqrdmulh 32 true 2 (x 0) (x 1) (x 16), 0x4F90D820)
  , (advSqdmulhIdx .sqrdmulh 32 true 3 (x 0) (x 1) (x 16), 0x4FB0D820)
  , (advSqdmulhIdx .sqrdmlah 16 false 0 (x 0) (x 1) (x 2), 0x2F42D020)
  , (advSqdmulhIdx .sqrdmlah 16 false 3 (x 0) (x 1) (x 2), 0x2F72D020)
  , (advSqdmulhIdx .sqrdmlah 16 false 4 (x 0) (x 1) (x 2), 0x2F42D820)
  , (advSqdmulhIdx .sqrdmlah 16 false 7 (x 0) (x 1) (x 2), 0x2F72D820)
  , (advSqdmulhIdx .sqrdmlah 16 true 0 (x 0) (x 1) (x 2), 0x6F42D020)
  , (advSqdmulhIdx .sqrdmlah 16 true 3 (x 0) (x 1) (x 2), 0x6F72D020)
  , (advSqdmulhIdx .sqrdmlah 16 true 4 (x 0) (x 1) (x 2), 0x6F42D820)
  , (advSqdmulhIdx .sqrdmlah 16 true 7 (x 0) (x 1) (x 2), 0x6F72D820)
  , (advSqdmulhIdx .sqrdmlah 32 false 0 (x 0) (x 1) (x 2), 0x2F82D020)
  , (advSqdmulhIdx .sqrdmlah 32 false 1 (x 0) (x 1) (x 2), 0x2FA2D020)
  , (advSqdmulhIdx .sqrdmlah 32 false 2 (x 0) (x 1) (x 16), 0x2F90D820)
  , (advSqdmulhIdx .sqrdmlah 32 false 3 (x 0) (x 1) (x 16), 0x2FB0D820)
  , (advSqdmulhIdx .sqrdmlah 32 true 0 (x 0) (x 1) (x 2), 0x6F82D020)
  , (advSqdmulhIdx .sqrdmlah 32 true 1 (x 0) (x 1) (x 2), 0x6FA2D020)
  , (advSqdmulhIdx .sqrdmlah 32 true 2 (x 0) (x 1) (x 16), 0x6F90D820)
  , (advSqdmulhIdx .sqrdmlah 32 true 3 (x 0) (x 1) (x 16), 0x6FB0D820)
  , (advSqdmulhIdx .sqrdmlsh 16 false 0 (x 0) (x 1) (x 2), 0x2F42F020)
  , (advSqdmulhIdx .sqrdmlsh 16 false 3 (x 0) (x 1) (x 2), 0x2F72F020)
  , (advSqdmulhIdx .sqrdmlsh 16 false 4 (x 0) (x 1) (x 2), 0x2F42F820)
  , (advSqdmulhIdx .sqrdmlsh 16 false 7 (x 0) (x 1) (x 2), 0x2F72F820)
  , (advSqdmulhIdx .sqrdmlsh 16 true 0 (x 0) (x 1) (x 2), 0x6F42F020)
  , (advSqdmulhIdx .sqrdmlsh 16 true 3 (x 0) (x 1) (x 2), 0x6F72F020)
  , (advSqdmulhIdx .sqrdmlsh 16 true 4 (x 0) (x 1) (x 2), 0x6F42F820)
  , (advSqdmulhIdx .sqrdmlsh 16 true 7 (x 0) (x 1) (x 2), 0x6F72F820)
  , (advSqdmulhIdx .sqrdmlsh 32 false 0 (x 0) (x 1) (x 2), 0x2F82F020)
  , (advSqdmulhIdx .sqrdmlsh 32 false 1 (x 0) (x 1) (x 2), 0x2FA2F020)
  , (advSqdmulhIdx .sqrdmlsh 32 false 2 (x 0) (x 1) (x 16), 0x2F90F820)
  , (advSqdmulhIdx .sqrdmlsh 32 false 3 (x 0) (x 1) (x 16), 0x2FB0F820)
  , (advSqdmulhIdx .sqrdmlsh 32 true 0 (x 0) (x 1) (x 2), 0x6F82F020)
  , (advSqdmulhIdx .sqrdmlsh 32 true 1 (x 0) (x 1) (x 2), 0x6FA2F020)
  , (advSqdmulhIdx .sqrdmlsh 32 true 2 (x 0) (x 1) (x 16), 0x6F90F820)
  , (advSqdmulhIdx .sqrdmlsh 32 true 3 (x 0) (x 1) (x 16), 0x6FB0F820)
  ]

theorem adv_sqdmulh_idx_encodings :
    sqdmulhIdxEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_sqdmulh_idx_invalid_decoding :
    decode? 0x0F00C000 = none := by
  native_decide

def sqdmulhIdxFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def sqdmulhIdxRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def sqdmulhIdxState : FpState :=
  sqdmulhIdxFp [
    (1, { lo := 0x40C000017FFF8000, hi := 0xF00FAA5544332211 }),
    (2, { lo := 0xFFFE123480007FFF, hi := 0x800000007FFFFFFF }),
    (3, { lo := 0x56781234FFFE0001, hi := 0xFFFFFFFE00000001 }),
    (16, { lo := 0xF0DEBC9A78563412, hi := 0x7161514131211101 })
  ]

theorem adv_sqdmulh_idx_execution :
    let r1 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 16 false 0 (x 3) (x 1) (x 2))
    let r2 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 16 true 4 (x 3) (x 1) (x 2))
    let r3 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 16 true 7 (x 3) (x 1) (x 2))
    let r4 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 32 false 1 (x 3) (x 1) (x 2))
    let r5 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 32 true 2 (x 3) (x 1) (x 16))
    let r6 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqdmulh 32 true 3 (x 3) (x 1) (x 16))
    let r7 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 16 false 0 (x 3) (x 1) (x 2))
    let r8 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 16 true 4 (x 3) (x 1) (x 2))
    let r9 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 16 true 7 (x 3) (x 1) (x 2))
    let r10 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 32 false 1 (x 3) (x 1) (x 2))
    let r11 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 32 true 2 (x 3) (x 1) (x 16))
    let r12 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmulh 32 true 3 (x 3) (x 1) (x 16))
    let r13 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 16 false 0 (x 3) (x 1) (x 2))
    let r14 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 16 true 4 (x 3) (x 1) (x 2))
    let r15 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 16 true 7 (x 3) (x 1) (x 2))
    let r16 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 32 false 1 (x 3) (x 1) (x 2))
    let r17 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 32 true 2 (x 3) (x 1) (x 16))
    let r18 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlah 32 true 3 (x 3) (x 1) (x 16))
    let r19 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 16 false 0 (x 3) (x 1) (x 2))
    let r20 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 16 true 4 (x 3) (x 1) (x 2))
    let r21 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 16 true 7 (x 3) (x 1) (x 2))
    let r22 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 32 false 1 (x 3) (x 1) (x 2))
    let r23 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 32 true 2 (x 3) (x 1) (x 16))
    let r24 := sqdmulhIdxRun sqdmulhIdxState (advSqdmulhIdx .sqrdmlsh 32 true 3 (x 3) (x 1) (x 16))
    r1.getV (x 3) = { lo := 0x40BF00007FFE8001, hi := 0x0000000000000000 } ∧
    r2.getV (x 3) = { lo := 0xFFFFFFFFFFFF0001, hi := 0x00000000FFFFFFFF } ∧
    r3.getV (x 3) = { lo := 0xBF40FFFF80017FFF, hi := 0x0FF155ABBBCDDDEF } ∧
    r4.getV (x 3) = { lo := 0xFFFF0635FFFE1235, hi := 0x0000000000000000 } ∧
    r5.getV (x 3) = { lo := 0x18DA3A1A3120DFDF, hi := 0xF9E1E1201A2D3148 } ∧
    r6.getV (x 3) = { lo := 0x395ABA9B7160DFDF, hi := 0xF1E1B61F3C68FE1D } ∧
    r7.getV (x 3) = { lo := 0x40BF00017FFE8001, hi := 0x0000000000000000 } ∧
    r8.getV (x 3) = { lo := 0xFFFF0000FFFF0001, hi := 0x00000001FFFF0000 } ∧
    r9.getV (x 3) = { lo := 0xBF40FFFF80017FFF, hi := 0x0FF155ABBBCDDDEF } ∧
    r10.getV (x 3) = { lo := 0xFFFF0635FFFE1236, hi := 0x0000000000000000 } ∧
    r11.getV (x 3) = { lo := 0x18DA3A1A3120DFE0, hi := 0xF9E1E1201A2D3149 } ∧
    r12.getV (x 3) = { lo := 0x395ABA9B7160DFE0, hi := 0xF1E1B6203C68FE1E } ∧
    r13.getV (x 3) = { lo := 0x7FFF12357FFC8002, hi := 0x0000000000000000 } ∧
    r14.getV (x 3) = { lo := 0x56771234FFFD0002, hi := 0xFFFFFFFFFFFF0001 } ∧
    r15.getV (x 3) = { lo := 0x15B8123380007FFF, hi := 0x0FF055A9BBCDDDF0 } ∧
    r16.getV (x 3) = { lo := 0x56771869FFFC1237, hi := 0x0000000000000000 } ∧
    r17.getV (x 3) = { lo := 0x6F524C4E311EDFE1, hi := 0xF9E1E11E1A2D314A } ∧
    r18.getV (x 3) = { lo := 0x7FFFFFFF715EDFE1, hi := 0xF1E1B61E3C68FE1F } ∧
    r19.getV (x 3) = { lo := 0x15B9123380007FFF, hi := 0x0000000000000000 } ∧
    r20.getV (x 3) = { lo := 0x56791234FFFF0000, hi := 0xFFFFFFFD00010001 } ∧
    r21.getV (x 3) = { lo := 0x7FFF12357FFD8001, hi := 0xF00EAA5344332212 } ∧
    r22.getV (x 3) = { lo := 0x56790BFFFFFFEDCB, hi := 0x0000000000000000 } ∧
    r23.getV (x 3) = { lo := 0x3D9DD81ACEDD2021, hi := 0x061E1EDEE5D2CEB8 } ∧
    r24.getV (x 3) = { lo := 0x1D1D57998E9D2021, hi := 0x0E1E49DEC39701E3 } := by
  native_decide
