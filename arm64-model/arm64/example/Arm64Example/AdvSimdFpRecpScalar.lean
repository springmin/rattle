-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar AdvSIMD FMULX/FRECPS/FRSQRTS for H/S/D, including special
    values, NaN propagation and upper-bit clearing. -/

def advFpRecpScalar (kind : VFpRecpKind) (bits : UInt32)
    (hd sn sm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpScalar kind bits hd sn sm)))

def recScalarEncodingSamples : List (Instr × UInt32) :=
  [ (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2), 0x5E421C20)
  , (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2), 0x5E423C20)
  , (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2), 0x5EC23C20)
  , (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2), 0x5E22DC20)
  , (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2), 0x5E22FC20)
  , (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2), 0x5EA2FC20)
  , (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2), 0x5E62DC20)
  , (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2), 0x5E62FC20)
  , (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2), 0x5EE2FC20)
  , (advFpRecpScalar .fmulx 16 (x 5) (x 7) (x 11), 0x5E4B1CE5)
  , (advFpRecpScalar .frecps 32 (x 5) (x 7) (x 11), 0x5E2BFCE5)
  , (advFpRecpScalar .frsqrts 64 (x 5) (x 7) (x 11), 0x5EEBFCE5)
  ]

theorem adv_fp_recp_scalar_encodings :
    recScalarEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFpRecpScalar .fmulx 8 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def recSFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def recSRun (vn vm : VReg) (instr : Instr) : VReg :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := { pc := 0xE000, fp := recSFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def recSWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def rsh0x : VReg := { lo := 0x4000, hi := 0 }
def rsh0y : VReg := { lo := 0x4200, hi := 0 }
def rsh1x : VReg := { lo := 0x0, hi := 0 }
def rsh1y : VReg := { lo := 0x7C00, hi := 0 }
def rsh2x : VReg := { lo := 0x8000, hi := 0 }
def rsh2y : VReg := { lo := 0xFC00, hi := 0 }
def rsh3x : VReg := { lo := 0x3E00, hi := 0 }
def rsh3y : VReg := { lo := 0x3800, hi := 0 }
def rsh4x : VReg := { lo := 0x7E01, hi := 0 }
def rsh4y : VReg := { lo := 0x3C00, hi := 0 }
def rsh5x : VReg := { lo := 0x7C01, hi := 0 }
def rsh5y : VReg := { lo := 0x3C00, hi := 0 }
def rss0x : VReg := { lo := 0x40000000, hi := 0 }
def rss0y : VReg := { lo := 0x40400000, hi := 0 }
def rss1x : VReg := { lo := 0x0, hi := 0 }
def rss1y : VReg := { lo := 0x7F800000, hi := 0 }
def rss2x : VReg := { lo := 0x80000000, hi := 0 }
def rss2y : VReg := { lo := 0xFF800000, hi := 0 }
def rss3x : VReg := { lo := 0x3FC00000, hi := 0 }
def rss3y : VReg := { lo := 0x3F000000, hi := 0 }
def rss4x : VReg := { lo := 0x7FC00001, hi := 0 }
def rss4y : VReg := { lo := 0x3F800000, hi := 0 }
def rss5x : VReg := { lo := 0x7F800001, hi := 0 }
def rss5y : VReg := { lo := 0x3F800000, hi := 0 }
def rsd0x : VReg := { lo := 0x4000000000000000, hi := 0 }
def rsd0y : VReg := { lo := 0x4008000000000000, hi := 0 }
def rsd1x : VReg := { lo := 0x0, hi := 0 }
def rsd1y : VReg := { lo := 0x7FF0000000000000, hi := 0 }
def rsd2x : VReg := { lo := 0x8000000000000000, hi := 0 }
def rsd2y : VReg := { lo := 0xFFF0000000000000, hi := 0 }
def rsd3x : VReg := { lo := 0x3FF8000000000000, hi := 0 }
def rsd3y : VReg := { lo := 0x3FE0000000000000, hi := 0 }
def rsd4x : VReg := { lo := 0x7FF8000000000001, hi := 0 }
def rsd4y : VReg := { lo := 0x3FF0000000000000, hi := 0 }
def rsd5x : VReg := { lo := 0x7FF0000000000001, hi := 0 }
def rsd5y : VReg := { lo := 0x3FF0000000000000, hi := 0 }

def recScalarExecCheck : Bool :=
  recSWords (recSRun rsh0x rsh0y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00004600, 0, 0, 0] &&
  recSWords (recSRun rsh0x rsh0y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x0000C400, 0, 0, 0] &&
  recSWords (recSRun rsh0x rsh0y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x0000BE00, 0, 0, 0] &&
  recSWords (recSRun rsh1x rsh1y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00004000, 0, 0, 0] &&
  recSWords (recSRun rsh1x rsh1y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x00004000, 0, 0, 0] &&
  recSWords (recSRun rsh1x rsh1y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x00003E00, 0, 0, 0] &&
  recSWords (recSRun rsh2x rsh2y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00004000, 0, 0, 0] &&
  recSWords (recSRun rsh2x rsh2y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x00004000, 0, 0, 0] &&
  recSWords (recSRun rsh2x rsh2y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x00003E00, 0, 0, 0] &&
  recSWords (recSRun rsh3x rsh3y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00003A00, 0, 0, 0] &&
  recSWords (recSRun rsh3x rsh3y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x00003D00, 0, 0, 0] &&
  recSWords (recSRun rsh3x rsh3y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x00003C80, 0, 0, 0] &&
  recSWords (recSRun rsh4x rsh4y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00007E01, 0, 0, 0] &&
  recSWords (recSRun rsh4x rsh4y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x0000FE01, 0, 0, 0] &&
  recSWords (recSRun rsh4x rsh4y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x0000FE01, 0, 0, 0] &&
  recSWords (recSRun rsh5x rsh5y
    (advFpRecpScalar .fmulx 16 (x 0) (x 1) (x 2))) ==
      [0x00007E01, 0, 0, 0] &&
  recSWords (recSRun rsh5x rsh5y
    (advFpRecpScalar .frecps 16 (x 0) (x 1) (x 2))) ==
      [0x0000FE01, 0, 0, 0] &&
  recSWords (recSRun rsh5x rsh5y
    (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2))) ==
      [0x0000FE01, 0, 0, 0] &&
  recSWords (recSRun rss0x rss0y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x40C00000, 0, 0, 0] &&
  recSWords (recSRun rss0x rss0y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0xC0800000, 0, 0, 0] &&
  recSWords (recSRun rss0x rss0y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0xBFC00000, 0, 0, 0] &&
  recSWords (recSRun rss1x rss1y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x40000000, 0, 0, 0] &&
  recSWords (recSRun rss1x rss1y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0x40000000, 0, 0, 0] &&
  recSWords (recSRun rss1x rss1y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0x3FC00000, 0, 0, 0] &&
  recSWords (recSRun rss2x rss2y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x40000000, 0, 0, 0] &&
  recSWords (recSRun rss2x rss2y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0x40000000, 0, 0, 0] &&
  recSWords (recSRun rss2x rss2y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0x3FC00000, 0, 0, 0] &&
  recSWords (recSRun rss3x rss3y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x3F400000, 0, 0, 0] &&
  recSWords (recSRun rss3x rss3y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0x3FA00000, 0, 0, 0] &&
  recSWords (recSRun rss3x rss3y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0x3F900000, 0, 0, 0] &&
  recSWords (recSRun rss4x rss4y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x7FC00001, 0, 0, 0] &&
  recSWords (recSRun rss4x rss4y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0, 0, 0] &&
  recSWords (recSRun rss4x rss4y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0, 0, 0] &&
  recSWords (recSRun rss5x rss5y
    (advFpRecpScalar .fmulx 32 (x 0) (x 1) (x 2))) ==
      [0x7FC00001, 0, 0, 0] &&
  recSWords (recSRun rss5x rss5y
    (advFpRecpScalar .frecps 32 (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0, 0, 0] &&
  recSWords (recSRun rss5x rss5y
    (advFpRecpScalar .frsqrts 32 (x 0) (x 1) (x 2))) ==
      [0xFFC00001, 0, 0, 0] &&
  recSWords (recSRun rsd0x rsd0y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0, 0x40180000, 0, 0] &&
  recSWords (recSRun rsd0x rsd0y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0, 0xC0100000, 0, 0] &&
  recSWords (recSRun rsd0x rsd0y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0, 0xBFF80000, 0, 0] &&
  recSWords (recSRun rsd1x rsd1y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0] &&
  recSWords (recSRun rsd1x rsd1y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0] &&
  recSWords (recSRun rsd1x rsd1y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FF80000, 0, 0] &&
  recSWords (recSRun rsd2x rsd2y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0] &&
  recSWords (recSRun rsd2x rsd2y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0, 0x40000000, 0, 0] &&
  recSWords (recSRun rsd2x rsd2y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FF80000, 0, 0] &&
  recSWords (recSRun rsd3x rsd3y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FE80000, 0, 0] &&
  recSWords (recSRun rsd3x rsd3y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FF40000, 0, 0] &&
  recSWords (recSRun rsd3x rsd3y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FF20000, 0, 0] &&
  recSWords (recSRun rsd4x rsd4y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0x7FF80000, 0, 0] &&
  recSWords (recSRun rsd4x rsd4y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0, 0] &&
  recSWords (recSRun rsd4x rsd4y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0, 0] &&
  recSWords (recSRun rsd5x rsd5y
    (advFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0x7FF80000, 0, 0] &&
  recSWords (recSRun rsd5x rsd5y
    (advFpRecpScalar .frecps 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0, 0] &&
  recSWords (recSRun rsd5x rsd5y
    (advFpRecpScalar .frsqrts 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0xFFF80000, 0, 0]

theorem adv_fp_recp_scalar_execution : recScalarExecCheck = true := by
  native_decide

theorem adv_fp_recp_scalar_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFpRecpScalar .fmulx 64 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFpRecpScalar .frsqrts 16 (x 0) (x 1) (x 2)) = true := by
  native_decide
