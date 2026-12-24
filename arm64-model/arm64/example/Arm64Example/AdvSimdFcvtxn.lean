-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FCVTXN/FCVTXN2 and scalar FCVTXN round-to-odd FP64->FP32 conversions. -/

def advFcvtXN (high scalar : Bool) (rd rn : Reg) : Instr :=
  .vFp (.vFcvtXN high scalar rd rn)

def fcvtxnEncodingSamples : List (Instr × UInt32) :=
  [ (advFcvtXN false true (x 0) (x 1), 0x7E616820)
  , (advFcvtXN false false (x 0) (x 1), 0x2E616820)
  , (advFcvtXN true false (x 0) (x 1), 0x6E616820)
  ]

theorem adv_fcvtxn_encodings :
    fcvtxnEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fcvtxnFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fcvtxnRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fcvtxnState : FpState :=
  fcvtxnFp [
    (1, { lo := 0x3FF0000000000000, hi := 0x4000000000000000 }),
    (2, { lo := 0x3FF0000008000000, hi := 0x3FF0000004000000 }),
    (3, { lo := 0x7FF8000000000001, hi := 0x7FF0000000000000 }),
    (4, { lo := 0x0000000000000001, hi := 0x8000000000000000 }),
    (5, { lo := 0xBFEFFFFFFFFFFFFF, hi := 0x3FE0000000000001 }),
    (20, { lo := 0x44332211DDCCBBAA, hi := 0x3412009988776655 })
  ]

def fcvtxnExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advFcvtXN false true (x 20) (x 1), 0x000000003F800000, 0x0000000000000000),
    (advFcvtXN false false (x 20) (x 1), 0x400000003F800000, 0x0000000000000000),
    (advFcvtXN false true (x 20) (x 2), 0x000000003F800001, 0x0000000000000000),
    (advFcvtXN false false (x 20) (x 2), 0x3F8000013F800001, 0x0000000000000000),
    (advFcvtXN false true (x 20) (x 3), 0x000000007FC00000, 0x0000000000000000),
    (advFcvtXN false false (x 20) (x 3), 0x7F8000007FC00000, 0x0000000000000000),
    (advFcvtXN false true (x 20) (x 4), 0x0000000000000001, 0x0000000000000000),
    (advFcvtXN false false (x 20) (x 4), 0x8000000000000001, 0x0000000000000000),
    (advFcvtXN false true (x 20) (x 5), 0x00000000BF7FFFFF, 0x0000000000000000),
    (advFcvtXN false false (x 20) (x 5), 0x3F000001BF7FFFFF, 0x0000000000000000),
    (advFcvtXN true false (x 20) (x 1), 0x44332211DDCCBBAA, 0x400000003F800000)
  ]

theorem adv_fcvtxn_execution :
    fcvtxnExecCases.all (fun c =>
      let fp := fcvtxnRun fcvtxnState c.1
      fp.getV (x 20) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
