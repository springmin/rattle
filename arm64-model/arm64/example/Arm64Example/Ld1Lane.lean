-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! LD1/ST1 single-structure one-register lane accesses for B/H/S/D,
    no-offset, immediate post-index and register post-index forms. -/

def ld1Lane (isLoad : Bool) (lane : UInt32) (size : VecSize) (isPost : Bool)
    (rm rt rn : Reg) : Instr :=
  .vFp (.misc (.structSingle isLoad 1 true lane size isPost rm rt rn))

def ld1LaneEncodingSamples : List (Instr × UInt32) :=
  [ (ld1Lane true 3 .b8 false (x 0) (x 0) (x 1), 0x0D400C20)
  , (ld1Lane false 3 .b8 false (x 0) (x 0) (x 1), 0x0D000C20)
  , (ld1Lane true 3 .b8 true (x 31) (x 0) (x 1), 0x0DDF0C20)
  , (ld1Lane false 3 .b8 true (x 31) (x 0) (x 1), 0x0D9F0C20)
  , (ld1Lane true 3 .b8 true (x 2) (x 0) (x 1), 0x0DC20C20)
  , (ld1Lane false 3 .b8 true (x 2) (x 0) (x 1), 0x0D820C20)
  , (ld1Lane true 5 .h4 false (x 0) (x 0) (x 1), 0x4D404820)
  , (ld1Lane true 5 .h4 true (x 31) (x 0) (x 1), 0x4DDF4820)
  , (ld1Lane true 5 .h4 true (x 2) (x 0) (x 1), 0x4DC24820)
  , (ld1Lane false 5 .h4 true (x 2) (x 0) (x 1), 0x4D824820)
  , (ld1Lane true 2 .s2 false (x 0) (x 0) (x 1), 0x4D408020)
  , (ld1Lane true 2 .s2 true (x 31) (x 0) (x 1), 0x4DDF8020)
  , (ld1Lane true 2 .s2 true (x 2) (x 0) (x 1), 0x4DC28020)
  , (ld1Lane true 1 .d2 false (x 0) (x 0) (x 1), 0x4D408420)
  , (ld1Lane true 1 .d2 true (x 31) (x 0) (x 1), 0x4DDF8420)
  , (ld1Lane true 1 .d2 true (x 2) (x 0) (x 1), 0x4DC28420)
  , (ld1Lane true 15 .b8 true (x 31) (x 0) (x 30), 0x4DDF1FC0)
  , (ld1Lane false 15 .b8 true (x 31) (x 0) (x 30), 0x4D9F1FC0)
  , (ld1Lane true 15 .b8 true (x 2) (x 31) (x 1), 0x4DC21C3F)
  , (ld1Lane false 15 .b8 true (x 2) (x 31) (x 1), 0x4D821C3F)
  ]

theorem ld1_lane_encodings :
    ld1LaneEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def ld1LaneMem : Memory :=
  let m0 := Memory.zero.write8 0x4000 0xAA
  let m1 := m0.write8 0x4001 0xBB
  let m2 := m1.write8 0x4004 0x34
  let m3 := m2.write8 0x4005 0x12
  let m4 := m3.write32 0x4008 0xA1B2C3D4
  let m5 := m4.write32 0x400C 0x55667788
  m5.write64 0x4010 0x0123456789ABCDEF

def ld1LaneState : State :=
  { pc := 0x1000, sp := 0x7FFF_F000
    flags := { n := false, z := false, c := false, v := false }
    mem := ld1LaneMem
    regs := ((RegFile.zero.set (x 1) 0x4000).set (x 2) 6)
    fp := { regs := { v := fun _ => { lo := 0, hi := 0 } } } }

def checkLaneExec (i : Instr) (setup : State) (cond : State → Bool) : Bool :=
  match exec setup i with
  | .running s' => cond s'
  | _ => false

def ld1LaneExecCheck : Bool :=
  -- B lane3 no-offset load at 0x4000.
  checkLaneExec (ld1Lane true 3 .b8 false (x 0) (x 0) (x 1)) ld1LaneState
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0x00000000AA000000, hi := 0 }) &&
      decide (s'.getReg (x 1) = 0x4000)) &&
  -- B lane3 load preserves other lanes.
  checkLaneExec (ld1Lane true 3 .b8 false (x 0) (x 0) (x 1))
    { ld1LaneState with
      fp := { regs := { v := fun _ => { lo := 0x1122334455667788, hi := 0x99AABBCCDDEEFF00 } } } }
    (fun s' => decide (s'.fp.getV (x 0) =
      { lo := 0x11223344AA667788, hi := 0x99AABBCCDDEEFF00 })) &&
  -- B lane15 immediate post-index (#1) and register post-index (x2=6).
  checkLaneExec (ld1Lane true 15 .b8 true (x 31) (x 0) (x 1)) ld1LaneState
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0, hi := 0xAA00000000000000 }) &&
      decide (s'.getReg (x 1) = 0x4001)) &&
  checkLaneExec (ld1Lane true 3 .b8 true (x 2) (x 0) (x 1)) ld1LaneState
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0x00000000AA000000, hi := 0 }) &&
      decide (s'.getReg (x 1) = 0x4006)) &&
  -- H lane5 at 0x4004, immediate #2 and register post-index x2=6.
  checkLaneExec (ld1Lane true 5 .h4 false (x 0) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4004).set (x 2) 6) }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0, hi := 0x0000000012340000 })) &&
  checkLaneExec (ld1Lane true 5 .h4 true (x 31) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4004).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x4006)) &&
  checkLaneExec (ld1Lane true 5 .h4 true (x 2) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4004).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x400A)) &&
  -- S lane2 at 0x4008, immediate #4 and register post-index x2=6.
  checkLaneExec (ld1Lane true 2 .s2 false (x 0) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4008).set (x 2) 6) }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0, hi := 0x00000000A1B2C3D4 })) &&
  checkLaneExec (ld1Lane true 2 .s2 true (x 31) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4008).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x400C)) &&
  checkLaneExec (ld1Lane true 2 .s2 true (x 2) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4008).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x400E)) &&
  -- D lane1 at 0x4010, immediate #8 and register post-index x2=6.
  checkLaneExec (ld1Lane true 1 .d2 false (x 0) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4010).set (x 2) 6) }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0, hi := 0x0123456789ABCDEF })) &&
  checkLaneExec (ld1Lane true 1 .d2 true (x 31) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4010).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x4018)) &&
  checkLaneExec (ld1Lane true 1 .d2 true (x 2) (x 0) (x 1))
    { ld1LaneState with regs := ((RegFile.zero.set (x 1) 0x4010).set (x 2) 6) }
    (fun s' => decide (s'.getReg (x 1) = 0x4016)) &&
  -- ST1 B lane3 no-offset / immediate / register post-index.
  checkLaneExec (ld1Lane false 3 .b8 false (x 0) (x 0) (x 1))
    { ld1LaneState with
      regs := RegFile.zero.set (x 1) 0x4100,
      fp := { regs := { v := fun _ => { lo := 0x000000005A000000, hi := 0 } } } }
    (fun s' => decide (s'.mem.read8 0x4100 = 0x5A) &&
      decide (s'.getReg (x 1) = 0x4100)) &&
  checkLaneExec (ld1Lane false 3 .b8 true (x 31) (x 0) (x 1))
    { ld1LaneState with
      regs := RegFile.zero.set (x 1) 0x4100,
      fp := { regs := { v := fun _ => { lo := 0x000000005A000000, hi := 0 } } } }
    (fun s' => decide (s'.mem.read8 0x4100 = 0x5A) &&
      decide (s'.getReg (x 1) = 0x4101)) &&
  checkLaneExec (ld1Lane false 3 .b8 true (x 2) (x 0) (x 1))
    { ld1LaneState with
      regs := ((RegFile.zero.set (x 1) 0x4100).set (x 2) 6),
      fp := { regs := { v := fun _ => { lo := 0x000000005A000000, hi := 0 } } } }
    (fun s' => decide (s'.mem.read8 0x4100 = 0x5A) &&
      decide (s'.getReg (x 1) = 0x4106)) &&
  -- ST1 H lane5, S lane2, D lane1.
  checkLaneExec (ld1Lane false 5 .h4 false (x 0) (x 0) (x 1))
    { ld1LaneState with
      regs := RegFile.zero.set (x 1) 0x4200,
      fp := { regs := { v := fun _ => { lo := 0, hi := 0x00000000BEEF0000 } } } }
    (fun s' => decide (s'.mem.read32 0x4200 = 0xBEEF)) &&
  checkLaneExec (ld1Lane false 2 .s2 false (x 0) (x 0) (x 1))
    { ld1LaneState with
      regs := RegFile.zero.set (x 1) 0x4300,
      fp := { regs := { v := fun _ => { lo := 0, hi := 0x00000000DEADBEEF } } } }
    (fun s' => decide (s'.mem.read32 0x4300 = 0xDEADBEEF)) &&
  checkLaneExec (ld1Lane false 1 .d2 false (x 0) (x 0) (x 1))
    { ld1LaneState with
      regs := RegFile.zero.set (x 1) 0x4400,
      fp := { regs := { v := fun _ => { lo := 0, hi := 0x1122334455667788 } } } }
    (fun s' => decide (s'.mem.read64 0x4400 = 0x1122334455667788))

theorem ld1_lane_execution : ld1LaneExecCheck = true := by
  native_decide
