-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FP16 remaining instructions: SCVTF/UCVTF H,H,
    FCVTZS/FCVTZU H,H, FRECPX H, and scalar SQDMULH/SQRDMULH H/S. -/

def advHIntLane (isUnsigned isToFloat : Bool) (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHIntLane isUnsigned isToFloat rd rn)))

def advHFrecpx (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpScalarHRecpx rd rn)))

def advScalarSqdmulh (rounding : Bool) (bits : UInt32)
    (hd sn sm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vScalarSqdmulh rounding bits hd sn sm)))

def scalarHMiscEncodingSamples : List (Instr × UInt32) :=
  [ (advHIntLane false true (x 0) (x 1), 0x5E79D820)
  , (advHIntLane true true (x 0) (x 1), 0x7E79D820)
  , (advHIntLane false false (x 0) (x 1), 0x5EF9B820)
  , (advHIntLane true false (x 0) (x 1), 0x7EF9B820)
  , (advHFrecpx (x 0) (x 1), 0x5EF9F820)
  , (advScalarSqdmulh false 16 (x 0) (x 1) (x 2), 0x5E62B420)
  , (advScalarSqdmulh true 16 (x 0) (x 1) (x 2), 0x7E62B420)
  , (advScalarSqdmulh false 32 (x 0) (x 1) (x 2), 0x5EA2B420)
  , (advScalarSqdmulh true 32 (x 0) (x 1) (x 2), 0x7EA2B420)
  ]

theorem adv_scalar_h_misc_encodings :
    scalarHMiscEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def scalarHMiscFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def scalarHMiscRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def scalarHState (a b : UInt64) : FpState :=
  scalarHMiscFp [
    (0, { lo := 0 }),
    (1, { lo := a, hi := 0xFFFFFFFFFFFFFFFF }),
    (2, { lo := b, hi := 0xFFFFFFFFFFFFFFFF })
  ]

def scalarHResult (fp : FpState) : VReg := fp.getV (x 0)

theorem adv_scalar_h_int_conversion_execution :
    scalarHResult (scalarHMiscRun (scalarHState 0x0001 0)
      (advHIntLane false true (x 0) (x 1))) =
      { lo := 0x3C00, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x3C00 0)
      (advHIntLane false true (x 0) (x 1))) =
      { lo := 0x7380, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x8000 0)
      (advHIntLane false true (x 0) (x 1))) =
      { lo := 0xF800, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xBC00 0)
      (advHIntLane true true (x 0) (x 1))) =
      { lo := 0x79E0, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFFFF 0)
      (advHIntLane true true (x 0) (x 1))) =
      { lo := 0x7C00, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x3E00 0)
      (advHIntLane false false (x 0) (x 1))) =
      { lo := 1, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xBC00 0)
      (advHIntLane false false (x 0) (x 1))) =
      { lo := 0xFFFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7C00 0)
      (advHIntLane false false (x 0) (x 1))) =
      { lo := 0x7FFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFC00 0)
      (advHIntLane false false (x 0) (x 1))) =
      { lo := 0x8000, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7C0B 0)
      (advHIntLane true false (x 0) (x 1))) =
      { lo := 0, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7C00 0)
      (advHIntLane true false (x 0) (x 1))) =
      { lo := 0xFFFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x8000 0)
      (advHIntLane true false (x 0) (x 1))) =
      { lo := 0, hi := 0 } := by
  native_decide

theorem adv_scalar_h_frecpx_execution :
    scalarHResult (scalarHMiscRun (scalarHState 0x3C00 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0x4000, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xBC00 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0xC000, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x0000 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0x7800, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x8000 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0xF800, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7C00 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFC00 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0x8000, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7C0B 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0x7E0B, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7FFF 0)
      (advHFrecpx (x 0) (x 1))) = { lo := 0x7FFF, hi := 0 } := by
  native_decide

theorem adv_scalar_sqdmulh_execution :
    scalarHResult (scalarHMiscRun (scalarHState 0x7FFF 0x7FFF)
      (advScalarSqdmulh false 16 (x 0) (x 1) (x 2))) =
      { lo := 0x7FFE, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x8000 0x8000)
      (advScalarSqdmulh false 16 (x 0) (x 1) (x 2))) =
      { lo := 0x7FFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFFFF 0x0002)
      (advScalarSqdmulh false 16 (x 0) (x 1) (x 2))) =
      { lo := 0xFFFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFFFF 0x0002)
      (advScalarSqdmulh true 16 (x 0) (x 1) (x 2))) =
      { lo := 0, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x7FFFFFFF 0x7FFFFFFF)
      (advScalarSqdmulh false 32 (x 0) (x 1) (x 2))) =
      { lo := 0x7FFFFFFE, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0x80000000 0x80000000)
      (advScalarSqdmulh false 32 (x 0) (x 1) (x 2))) =
      { lo := 0x7FFFFFFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFFFFFFFF 0x00000002)
      (advScalarSqdmulh false 32 (x 0) (x 1) (x 2))) =
      { lo := 0xFFFFFFFF, hi := 0 } ∧
    scalarHResult (scalarHMiscRun (scalarHState 0xFFFFFFFF 0x00000002)
      (advScalarSqdmulh true 32 (x 0) (x 1) (x 2))) =
      { lo := 0, hi := 0 } := by
  native_decide
