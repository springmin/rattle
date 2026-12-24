-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD saturating narrow conversions:
    SQXTN/SQXTN2, UQXTN/UQXTN2 and SQXTUN/SQXTUN2 for 8B<-8H, 4H<-4S,
    2S<-2D. -/

def advSatNarrow (kind : VSqxtnKind) (high : Bool) (destBits : UInt32)
    (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSatNarrow kind high destBits vd vn)))

def satNarrowEncodingSamples : List (Instr × UInt32) :=
  [ (advSatNarrow .sqxtn false 8 (x 0) (x 1), 0x0E214820)
  , (advSatNarrow .sqxtn true 8 (x 0) (x 1), 0x4E214820)
  , (advSatNarrow .uqxtn false 8 (x 0) (x 1), 0x2E214820)
  , (advSatNarrow .uqxtn true 8 (x 0) (x 1), 0x6E214820)
  , (advSatNarrow .sqxtun false 8 (x 0) (x 1), 0x2E212820)
  , (advSatNarrow .sqxtun true 8 (x 0) (x 1), 0x6E212820)
  , (advSatNarrow .sqxtn false 16 (x 0) (x 1), 0x0E614820)
  , (advSatNarrow .sqxtn true 16 (x 0) (x 1), 0x4E614820)
  , (advSatNarrow .uqxtn false 16 (x 0) (x 1), 0x2E614820)
  , (advSatNarrow .sqxtun false 16 (x 0) (x 1), 0x2E612820)
  , (advSatNarrow .sqxtn false 32 (x 0) (x 1), 0x0EA14820)
  , (advSatNarrow .sqxtn true 32 (x 0) (x 1), 0x4EA14820)
  , (advSatNarrow .uqxtn false 32 (x 0) (x 1), 0x2EA14820)
  , (advSatNarrow .sqxtun false 32 (x 0) (x 1), 0x2EA12820)
  ]

theorem adv_sat_narrow_encodings :
    satNarrowEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_sat_narrow_invalid_decoding :
    decode? 0x0EE14820 = none := by
  native_decide

def satNarrowFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def satNarrowRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def satNarrowState : FpState :=
  satNarrowFp [
    (1, { lo := 0x7FFFFF00010000, hi := 0xFF80007FFF0080 }),
    (2, { lo := 0x3E8FF01FF7F0100, hi := 0xFF80007FFFFC18 }),
    (3, { lo := 0xFFFF800000008000, hi := 0xFFFFFC180000FFFF }),
    (4, { lo := 0xFFFE7960000186A0, hi := 0x800000007FFFFFFF }),
    (5, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x000000007FFFFFFF }),
    (6, { lo := 0x0000000080000000, hi := 0x0000000100000000 }),
    (7, { lo := 0x8000000000000000, hi := 0x00000000FFFFFFFF }),
    (8, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (26, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (27, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (28, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (29, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 })
  ]

theorem adv_sat_narrow_h_execution :
    let a1 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn false 8 (x 20) (x 1))
    let a2 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn true 8 (x 21) (x 1))
    let a3 := satNarrowRun satNarrowState
      (advSatNarrow .uqxtn false 8 (x 22) (x 1))
    let a4 := satNarrowRun satNarrowState
      (advSatNarrow .uqxtn true 8 (x 23) (x 1))
    let a5 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtun false 8 (x 24) (x 1))
    let a6 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtun true 8 (x 25) (x 1))
    a1.getV (x 20) = { lo := 0x7F807F7F7FFF0100, hi := 0 } ∧
    a2.getV (x 21) = { lo := 0, hi := 0x7F807F7F7FFF0100 } ∧
    a3.getV (x 22) = { lo := 0xFFFFFF807FFF0100, hi := 0 } ∧
    a4.getV (x 23) = { lo := 0, hi := 0xFFFFFF807FFF0100 } ∧
    a5.getV (x 24) = { lo := 0xFF00FF807F000100, hi := 0 } ∧
    a6.getV (x 25) = { lo := 0, hi := 0xFF00FF807F000100 } := by
  native_decide

theorem adv_sat_narrow_sd_execution :
    let s1 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn false 16 (x 20) (x 4))
    let s2 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn true 16 (x 21) (x 4))
    let s3 := satNarrowRun satNarrowState
      (advSatNarrow .uqxtn false 16 (x 22) (x 4))
    let s4 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtun false 16 (x 23) (x 4))
    let s5 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtun true 16 (x 26) (x 4))
    let d1 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn false 32 (x 24) (x 5))
    let d2 := satNarrowRun satNarrowState
      (advSatNarrow .uqxtn false 32 (x 25) (x 6))
    let d3 := satNarrowRun satNarrowState
      (advSatNarrow .uqxtn true 32 (x 27) (x 6))
    let d4 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtun false 32 (x 28) (x 6))
    let d5 := satNarrowRun satNarrowState
      (advSatNarrow .sqxtn false 32 (x 29) (x 7))
    s1.getV (x 20) = { lo := 0x80007FFF80007FFF, hi := 0 } ∧
    s2.getV (x 21) = { lo := 0, hi := 0x80007FFF80007FFF } ∧
    s3.getV (x 22) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 } ∧
    s4.getV (x 23) = { lo := 0x0000FFFF0000FFFF, hi := 0 } ∧
    s5.getV (x 26) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0x0000FFFF0000FFFF } ∧
    d1.getV (x 24) = { lo := 0x7FFFFFFFFFFFFFFF, hi := 0 } ∧
    d2.getV (x 25) = { lo := 0xFFFFFFFF80000000, hi := 0 } ∧
    d3.getV (x 27) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0xFFFFFFFF80000000 } ∧
    d4.getV (x 28) = { lo := 0xFFFFFFFF80000000, hi := 0 } ∧
    d5.getV (x 29) = { lo := 0x7FFFFFFF80000000, hi := 0 } := by
  native_decide
