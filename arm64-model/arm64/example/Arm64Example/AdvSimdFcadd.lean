-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FCADD complex addition for 4H/8H/2S/4S/2D at #90/#270. -/

def advFcadd (rot270 : Bool) (bits : UInt32) (q : Bool) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFcadd rot270 bits q rd rn rm)))

def fcaddEncodingSamples : List (Instr × UInt32) :=
  [ (advFcadd false 16 false (x 0) (x 1) (x 2), 0x2E42E420),
    (advFcadd true 16 false (x 0) (x 1) (x 2), 0x2E42F420),
    (advFcadd false 16 true (x 0) (x 1) (x 2), 0x6E42E420),
    (advFcadd true 16 true (x 0) (x 1) (x 2), 0x6E42F420),
    (advFcadd false 32 false (x 0) (x 1) (x 2), 0x2E82E420),
    (advFcadd true 32 false (x 0) (x 1) (x 2), 0x2E82F420),
    (advFcadd false 32 true (x 0) (x 1) (x 2), 0x6E82E420),
    (advFcadd true 32 true (x 0) (x 1) (x 2), 0x6E82F420),
    (advFcadd false 64 true (x 0) (x 1) (x 2), 0x6EC2E420),
    (advFcadd true 64 true (x 0) (x 1) (x 2), 0x6EC2F420)
  ]

theorem adv_fcadd_encodings :
    fcaddEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_fcadd_invalid_decoding :
    decode? 0x2E02E420 = none ∧ decode? 0x2EC2E420 = none := by
  native_decide

def fcaddFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fcaddRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fcaddState : FpState :=
  fcaddFp [
    (1, { lo := 0x4400420040003C00, hi := 0x4800470046004500 }),
    (2, { lo := 0x430041003E003800, hi := 0x4780468045804480 }),
    (3, { lo := 0x400000003F800000, hi := 0x4080000040400000 }),
    (4, { lo := 0x40C0000040A00000, hi := 0x4100000040E00000 }),
    (5, { lo := 0x3FF0000000000000, hi := 0x4000000000000000 }),
    (6, { lo := 0x4014000000000000, hi := 0x4018000000000000 }),
    (20, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF })
  ]

def fcaddExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advFcadd false 16 false (x 20) (x 1) (x 2), 0x4680B8004100B800, 0x0000000000000000),
    (advFcadd true 16 false (x 20) (x 1) (x 2), 0x3E0046803E004100, 0x0000000000000000),
    (advFcadd false 16 true (x 20) (x 1) (x 2), 0x4680B8004100B800, 0x4B40B8004940B800),
    (advFcadd true 16 true (x 20) (x 1) (x 2), 0x3E0046803E004100, 0x3E004B403E004940),
    (advFcadd false 32 false (x 20) (x 3) (x 4), 0x40E00000C0A00000, 0x0000000000000000),
    (advFcadd true 32 false (x 20) (x 3) (x 4), 0xC040000040E00000, 0x0000000000000000),
    (advFcadd false 32 true (x 20) (x 3) (x 4), 0x40E00000C0A00000, 0x41300000C0A00000),
    (advFcadd true 32 true (x 20) (x 3) (x 4), 0xC040000040E00000, 0xC040000041300000),
    (advFcadd false 64 true (x 20) (x 5) (x 6), 0xC014000000000000, 0x401C000000000000),
    (advFcadd true 64 true (x 20) (x 5) (x 6), 0x401C000000000000, 0xC008000000000000)
  ]

theorem adv_fcadd_execution :
    fcaddExecCases.all (fun c =>
      let fp := fcaddRun fcaddState c.1
      fp.getV (x 20) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
