-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD floating-point FMULX, FRECPS and FRSQRTS for 4H/8H,
    2S/4S and 2D, including 0*Inf special values, signed zeros,
    infinities and NaN propagation/quieting. -/

def advFpRecp (kind : VFpRecpKind) (bits : UInt32) (q : Bool)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpStep kind bits q vd vn vm)))

def recEncodingSamples : List (Instr × UInt32) :=
  [ (advFpRecp .fmulx 16 false (x 0) (x 1) (x 2), 0x0E421C20)
  , (advFpRecp .fmulx 16 true (x 0) (x 1) (x 2), 0x4E421C20)
  , (advFpRecp .fmulx 32 false (x 0) (x 1) (x 2), 0x0E22DC20)
  , (advFpRecp .fmulx 32 true (x 0) (x 1) (x 2), 0x4E22DC20)
  , (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2), 0x4E62DC20)
  , (advFpRecp .frecps 16 false (x 0) (x 1) (x 2), 0x0E423C20)
  , (advFpRecp .frecps 16 true (x 0) (x 1) (x 2), 0x4E423C20)
  , (advFpRecp .frecps 32 false (x 0) (x 1) (x 2), 0x0E22FC20)
  , (advFpRecp .frecps 32 true (x 0) (x 1) (x 2), 0x4E22FC20)
  , (advFpRecp .frecps 64 true (x 0) (x 1) (x 2), 0x4E62FC20)
  , (advFpRecp .frsqrts 16 false (x 0) (x 1) (x 2), 0x0EC23C20)
  , (advFpRecp .frsqrts 16 true (x 0) (x 1) (x 2), 0x4EC23C20)
  , (advFpRecp .frsqrts 32 false (x 0) (x 1) (x 2), 0x0EA2FC20)
  , (advFpRecp .frsqrts 32 true (x 0) (x 1) (x 2), 0x4EA2FC20)
  , (advFpRecp .frsqrts 64 true (x 0) (x 1) (x 2), 0x4EE2FC20)
  , (advFpRecp .fmulx 32 true (x 5) (x 7) (x 11), 0x4E2BDCE5)
  , (advFpRecp .frecps 64 true (x 5) (x 7) (x 11), 0x4E6BFCE5)
  , (advFpRecp .frsqrts 16 true (x 5) (x 7) (x 11), 0x4ECB3CE5)
  ]

theorem adv_fp_recp_encodings :
    recEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFpRecp .fmulx 8 true (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFpRecp .frecps 64 false (x 0) (x 1) (x 2)) = 0 ∧
    decode? 0x0E62DC20 = none := by
  native_decide

def recFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def recRun (vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0xD000, fp := recFp [(1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def recWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def recS0x : VReg := { lo := 0x0000000040000000, hi := 0x7F80000080000000 }
def recS0y : VReg := { lo := 0x7F80000040400000, hi := 0x00000000FF800000 }
def recS1x : VReg := { lo := 0x80000000C0000000, hi := 0xFF8000007F800000 }
def recS1y : VReg := { lo := 0x7F800000C0400000, hi := 0xFF8000007F800000 }
def recS2x : VReg := { lo := 0x7F8000017FC00001, hi := 0xBF8000003F800000 }
def recS2y : VReg := { lo := 0x3F8000003F800000, hi := 0xBF8000003F800000 }
def recS3x : VReg := { lo := 0x401000003FC00000, hi := 0x4090000040700000 }
def recS3y : VReg := { lo := 0xBFA000003F000000, hi := 0xBE80000040000000 }
def recH0x : VReg := { lo := 0x7C00800000004000, hi := 0x7C017E018000C000 }
def recH0y : VReg := { lo := 0x0000FC007C004200, hi := 0x3C003C007C00C200 }
def recH1x : VReg := { lo := 0x4200C0003E003800, hi := 0x3C004700B4004400 }
def recH1y : VReg := { lo := 0xBC00380040003C00, hi := 0x3C00300044003400 }
def recD0x : VReg := { lo := 0x4000000000000000, hi := 0x0000000000000000 }
def recD0y : VReg := { lo := 0x4008000000000000, hi := 0x7FF0000000000000 }
def recD1x : VReg := { lo := 0x8000000000000000, hi := 0xFFF0000000000000 }
def recD1y : VReg := { lo := 0xFFF0000000000000, hi := 0x0000000000000000 }
def recD2x : VReg := { lo := 0x3FF8000000000000, hi := 0xC002000000000000 }
def recD2y : VReg := { lo := 0x3FE0000000000000, hi := 0x3FF8000000000000 }
def recD3x : VReg := { lo := 0x7FF8000000000001, hi := 0x7FF0000000000001 }
def recD3y : VReg := { lo := 0x3FF0000000000000, hi := 0x3FF0000000000000 }

def recExecCheck : Bool :=
  recWords (recRun recS0x recS0y
    (advFpRecp .fmulx 32 true (x 0) (x 1) (x 2))) ==
      [0x40C00000, 0x40000000, 0x40000000, 0x40000000] &&
  recWords (recRun recS0x recS0y
    (advFpRecp .frecps 32 true (x 0) (x 1) (x 2))) ==
      [0xC0800000, 0x40000000, 0x40000000, 0x40000000] &&
  recWords (recRun recS0x recS0y
    (advFpRecp .frsqrts 32 true (x 0) (x 1) (x 2))) ==
      [0xBFC00000, 0x3FC00000, 0x3FC00000, 0x3FC00000] &&
  recWords (recRun recS1x recS1y
    (advFpRecp .fmulx 32 true (x 0) (x 1) (x 2))) ==
      [0x40C00000, 0xC0000000, 0x7F800000, 0x7F800000] &&
  recWords (recRun recS1x recS1y
    (advFpRecp .frecps 32 true (x 0) (x 1) (x 2))) ==
      [0xC0800000, 0x40000000, 0xFF800000, 0xFF800000] &&
  recWords (recRun recS1x recS1y
    (advFpRecp .frsqrts 32 true (x 0) (x 1) (x 2))) ==
      [0xBFC00000, 0x3FC00000, 0xFF800000, 0xFF800000] &&
  recWords (recRun recS2x recS2y
    (advFpRecp .fmulx 32 true (x 0) (x 1) (x 2))) ==
      [0x7FC00001, 0x7FC00001, 0x3F800000, 0x3F800000] &&
  recWords (recRun recS2x recS2y
    (advFpRecp .frecps 32 true (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0xFFC00001, 0x3F800000, 0x3F800000] &&
  recWords (recRun recS2x recS2y
    (advFpRecp .frsqrts 32 true (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0xFFC00001, 0x3F800000, 0x3F800000] &&
  recWords (recRun recS3x recS3y
    (advFpRecp .fmulx 32 true (x 0) (x 1) (x 2))) ==
      [0x3F400000, 0xC0340000, 0x40F00000, 0xBF900000] &&
  recWords (recRun recS3x recS3y
    (advFpRecp .frecps 32 true (x 0) (x 1) (x 2))) ==
      [0x3FA00000, 0x409A0000, 0xC0B00000, 0x40480000] &&
  recWords (recRun recS3x recS3y
    (advFpRecp .frsqrts 32 true (x 0) (x 1) (x 2))) ==
      [0x3F900000, 0x403A0000, 0xC0100000, 0x40040000] &&
  recWords (recRun recS0x recS0y
    (advFpRecp .fmulx 32 false (x 0) (x 1) (x 2))) ==
      [0x40C00000, 0x40000000, 0, 0] &&
  recWords (recRun recS0x recS0y
    (advFpRecp .frecps 32 false (x 0) (x 1) (x 2))) ==
      [0xC0800000, 0x40000000, 0, 0] &&
  recWords (recRun recS0x recS0y
    (advFpRecp .frsqrts 32 false (x 0) (x 1) (x 2))) ==
      [0xBFC00000, 0x3FC00000, 0, 0] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .fmulx 16 true (x 0) (x 1) (x 2))) ==
      [0x40004600, 0x40004000, 0xC0004600, 0x7E017E01] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .frecps 16 true (x 0) (x 1) (x 2))) ==
      [0x4000C400, 0x40004000, 0x4000C400, 0xFE01FE01] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .frsqrts 16 true (x 0) (x 1) (x 2))) ==
      [0x3E00BE00, 0x3E003E00, 0x3E00BE00, 0xFE01FE01] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .fmulx 16 false (x 0) (x 1) (x 2))) ==
      [0x40004600, 0x40004000, 0, 0] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .frecps 16 false (x 0) (x 1) (x 2))) ==
      [0x4000C400, 0x40004000, 0, 0] &&
  recWords (recRun recH0x recH0y
    (advFpRecp .frsqrts 16 false (x 0) (x 1) (x 2))) ==
      [0x3E00BE00, 0x3E003E00, 0, 0] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .fmulx 16 true (x 0) (x 1) (x 2))) ==
      [0x42003800, 0xC200BC00, 0xBC003C00, 0x3C003B00] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .frecps 16 true (x 0) (x 1) (x 2))) ==
      [0xBC003E00, 0x45004200, 0x42003C00, 0x3C003C80] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .frsqrts 16 true (x 0) (x 1) (x 2))) ==
      [0x00003D00, 0x42004000, 0x40003C00, 0x3C003C40] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .fmulx 16 false (x 0) (x 1) (x 2))) ==
      [0x42003800, 0xC200BC00, 0, 0] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .frecps 16 false (x 0) (x 1) (x 2))) ==
      [0xBC003E00, 0x45004200, 0, 0] &&
  recWords (recRun recH1x recH1y
    (advFpRecp .frsqrts 16 false (x 0) (x 1) (x 2))) ==
      [0x00003D00, 0x42004000, 0, 0] &&
  recWords (recRun recD0x recD0y
    (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x40180000, 0, 0x40000000] &&
  recWords (recRun recD0x recD0y
    (advFpRecp .frecps 64 true (x 0) (x 1) (x 2))) ==
      [0, 0xC0100000, 0, 0x40000000] &&
  recWords (recRun recD0x recD0y
    (advFpRecp .frsqrts 64 true (x 0) (x 1) (x 2))) ==
      [0, 0xBFF80000, 0, 0x3FF80000] &&
  recWords (recRun recD1x recD1y
    (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0xC0000000] &&
  recWords (recRun recD1x recD1y
    (advFpRecp .frecps 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0x40000000] &&
  recWords (recRun recD1x recD1y
    (advFpRecp .frsqrts 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x3FF80000, 0, 0x3FF80000] &&
  recWords (recRun recD2x recD2y
    (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x3FE80000, 0, 0xC00B0000] &&
  recWords (recRun recD2x recD2y
    (advFpRecp .frecps 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x3FF40000, 0, 0x40158000] &&
  recWords (recRun recD2x recD2y
    (advFpRecp .frsqrts 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x3FF20000, 0, 0x40098000] &&
  recWords (recRun recD3x recD3y
    (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2))) ==
      [0x00000001, 0x7FF80000, 0x00000001, 0x7FF80000] &&
  recWords (recRun recD3x recD3y
    (advFpRecp .frecps 64 true (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0x00000001, 0xFFF80000] &&
  recWords (recRun recD3x recD3y
    (advFpRecp .frsqrts 64 true (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0x00000001, 0xFFF80000]

theorem adv_fp_recp_execution : recExecCheck = true := by
  native_decide

theorem adv_fp_recp_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpRecpStep .frsqrts 16 true (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFpRecp .fmulx 64 true (x 0) (x 1) (x 2)) = true := by
  native_decide
