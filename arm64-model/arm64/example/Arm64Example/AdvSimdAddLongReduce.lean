-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD across-lane widening add long SADDLV/UADDLV for 8B/16B, 4H/8H and 4S. -/

def advAddLongReduce (unsigned : Bool) (size : VecSize) (rd rn : Reg) : Instr :=
  .vFp (.vAddLongReduce unsigned size rd rn)

def addLongReduceEncodingSamples : List (Instr × UInt32) :=
  [ (advAddLongReduce false .b8 (x 0) (x 1), 0x0E303820),
    (advAddLongReduce false .b16 (x 0) (x 1), 0x4E303820),
    (advAddLongReduce false .h4 (x 0) (x 1), 0x0E703820),
    (advAddLongReduce false .h8 (x 0) (x 1), 0x4E703820),
    (advAddLongReduce false .s4 (x 0) (x 1), 0x4EB03820),
    (advAddLongReduce true .b8 (x 0) (x 1), 0x2E303820),
    (advAddLongReduce true .b16 (x 0) (x 1), 0x6E303820),
    (advAddLongReduce true .h4 (x 0) (x 1), 0x2E703820),
    (advAddLongReduce true .h8 (x 0) (x 1), 0x6E703820),
    (advAddLongReduce true .s4 (x 0) (x 1), 0x6EB03820)
  ]

theorem adv_addlv_encodings :
    addLongReduceEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_addlv_invalid_s2 :
    decode? 0x0EB03820 = none := by
  native_decide

def addLongFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def addLongRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def addLongState : FpState :=
  addLongFp [
    (1, { lo := 0xF010FE02FF80017F, hi := 0xD030E02080807F7F }),
    (3, { lo := 0xFFFF800000017FFF, hi := 0xFFFE800100027FFE }),
    (5, { lo := 0x000000017FFFFFFF, hi := 0xFFFFFFFF80000000 }),
    (20, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF })
  ]

def addLongExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advAddLongReduce false .b8 (x 20) (x 1), 0x000000000000FFFF, 0x0000000000000000),
    (advAddLongReduce false .b16 (x 20) (x 1), 0x000000000000FFFD, 0x0000000000000000),
    (advAddLongReduce false .h4 (x 20) (x 3), 0x00000000FFFFFFFF, 0x0000000000000000),
    (advAddLongReduce false .h8 (x 20) (x 3), 0x00000000FFFFFFFE, 0x0000000000000000),
    (advAddLongReduce false .s4 (x 20) (x 5), 0xFFFFFFFFFFFFFFFF, 0x0000000000000000),
    (advAddLongReduce true .b8 (x 20) (x 1), 0x00000000000003FF, 0x0000000000000000),
    (advAddLongReduce true .b16 (x 20) (x 1), 0x00000000000007FD, 0x0000000000000000),
    (advAddLongReduce true .h4 (x 20) (x 3), 0x000000000001FFFF, 0x0000000000000000),
    (advAddLongReduce true .h8 (x 20) (x 3), 0x000000000003FFFE, 0x0000000000000000),
    (advAddLongReduce true .s4 (x 20) (x 5), 0x00000001FFFFFFFF, 0x0000000000000000)
  ]

theorem adv_addlv_execution :
    addLongExecCases.all (fun c =>
      let fp := addLongRun addLongState c.1
      fp.getV (x 20) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
