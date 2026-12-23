-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FABD floating-point absolute difference for 2S/4S, 4H/8H,
    2D and scalar H/S/D, including NaN propagation, invalid inf-inf
    results, signed-zero handling and upper-bit clearing. -/

def advFabd (bits : UInt32) (q : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFabd bits q vd vn vm)))

def advFabdScalar (bits : UInt32) (hd sn sm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFabdScalar bits hd sn sm)))

def fabdEncodingSamples : List (Instr × UInt32) :=
  [ (advFabd 16 false (x 0) (x 1) (x 2), 0x2EC21420)
  , (advFabd 16 true (x 0) (x 1) (x 2), 0x6EC21420)
  , (advFabd 32 false (x 0) (x 1) (x 2), 0x2EA2D420)
  , (advFabd 32 true (x 0) (x 1) (x 2), 0x6EA2D420)
  , (advFabd 64 true (x 0) (x 1) (x 2), 0x6EE2D420)
  , (advFabdScalar 16 (x 0) (x 1) (x 2), 0x7EC21420)
  , (advFabdScalar 32 (x 0) (x 1) (x 2), 0x7EA2D420)
  , (advFabdScalar 64 (x 0) (x 1) (x 2), 0x7EE2D420)
  , (advFabd 32 true (x 5) (x 7) (x 11), 0x6EABD4E5)
  , (advFabd 16 true (x 5) (x 7) (x 11), 0x6ECB14E5)
  , (advFabdScalar 16 (x 5) (x 7) (x 11), 0x7ECB14E5)
  , (advFabdScalar 32 (x 5) (x 7) (x 11), 0x7EABD4E5)
  , (advFabdScalar 64 (x 5) (x 7) (x 11), 0x7EEBD4E5)
  ]

theorem adv_fabd_encodings :
    fabdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFabd 8 true (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFabd 64 false (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFabdScalar 8 (x 0) (x 1) (x 2)) = 0 ∧
    decode? 0x2EE2D420 = none := by
  native_decide

def fabdFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fabdRun (vn vm : VReg) (instr : Instr) : VReg :=
  let vd : VReg := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
  let s0 : State := { pc := 0xF000, fp := fabdFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def fabdWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def fabdS0x : VReg := { lo := 0xBF8000003F800000, hi := 0x8000000000000000 }
def fabdS0y : VReg := { lo := 0xC000000040000000, hi := 0x8000000000000000 }
def fabdS1x : VReg := { lo := 0xFF8000007F800000, hi := 0x000000007F800000 }
def fabdS1y : VReg := { lo := 0x7F8000007F800000, hi := 0x7F800000FF800000 }
def fabdS2x : VReg := { lo := 0x7F8000017FC00001, hi := 0xBF8000003F800000 }
def fabdS2y : VReg := { lo := 0x3F8000003F800000, hi := 0x7F8000037FC00002 }
def fabdS3x : VReg := { lo := 0x7F8000227FC00011, hi := 0xFFC000447F800033 }
def fabdS3y : VReg := { lo := 0x7FC000667F800055, hi := 0xFFC000887F800077 }
def fabdH0x : VReg := { lo := 0x80000000BC003C00, hi := 0x44004200C0004000 }
def fabdH0y : VReg := { lo := 0x8000000040004000, hi := 0x48003C004000C000 }
def fabdH1x : VReg := { lo := 0x00007C00FC007C00, hi := 0xBC003C007C017E01 }
def fabdH1y : VReg := { lo := 0x7C00FC007C007C00, hi := 0x7C037E023C003C00 }
def fabdH2x : VReg := { lo := 0xFE447C337C227E11, hi := 0x4000000080003E00 }
def fabdH2y : VReg := { lo := 0xFE887C777E667C55, hi := 0xC000000080003800 }
def fabdD0x : VReg := { lo := 0x3FF0000000000000, hi := 0xBFF0000000000000 }
def fabdD0y : VReg := { lo := 0x4000000000000000, hi := 0xC000000000000000 }
def fabdD1x : VReg := { lo := 0x7FF0000000000000, hi := 0x0000000000000000 }
def fabdD1y : VReg := { lo := 0x7FF0000000000000, hi := 0x7FF0000000000000 }
def fabdD2x : VReg := { lo := 0x7FF8000000000001, hi := 0x7FF0000000000001 }
def fabdD2y : VReg := { lo := 0x3FF0000000000000, hi := 0x3FF0000000000000 }
def fabdD3x : VReg := { lo := 0x7FF8000000000011, hi := 0x7FF0000000000022 }
def fabdD3y : VReg := { lo := 0x7FF0000000000033, hi := 0x7FF8000000000044 }
def fabdSch0x : VReg := { lo := 0x3E00, hi := 0 }
def fabdSch0y : VReg := { lo := 0x4000, hi := 0 }
def fabdSch1x : VReg := { lo := 0x7C00, hi := 0 }
def fabdSch1y : VReg := { lo := 0x7C00, hi := 0 }
def fabdSch2x : VReg := { lo := 0x7E01, hi := 0 }
def fabdSch2y : VReg := { lo := 0x3C00, hi := 0 }
def fabdSch3x : VReg := { lo := 0x3C00, hi := 0 }
def fabdSch3y : VReg := { lo := 0x7C03, hi := 0 }
def fabdScs0x : VReg := { lo := 0x3FC00000, hi := 0 }
def fabdScs0y : VReg := { lo := 0x40000000, hi := 0 }
def fabdScs1x : VReg := { lo := 0x7F800000, hi := 0 }
def fabdScs1y : VReg := { lo := 0x7F800000, hi := 0 }
def fabdScs2x : VReg := { lo := 0x7FC00001, hi := 0 }
def fabdScs2y : VReg := { lo := 0x3F800000, hi := 0 }
def fabdScs3x : VReg := { lo := 0x3F800000, hi := 0 }
def fabdScs3y : VReg := { lo := 0x7F800003, hi := 0 }
def fabdScd0x : VReg := { lo := 0x3FF8000000000000, hi := 0 }
def fabdScd0y : VReg := { lo := 0x4000000000000000, hi := 0 }
def fabdScd1x : VReg := { lo := 0x7FF0000000000000, hi := 0 }
def fabdScd1y : VReg := { lo := 0x7FF0000000000000, hi := 0 }
def fabdScd2x : VReg := { lo := 0x7FF8000000000001, hi := 0 }
def fabdScd2y : VReg := { lo := 0x3FF0000000000000, hi := 0 }
def fabdScd3x : VReg := { lo := 0x3FF0000000000000, hi := 0 }
def fabdScd3y : VReg := { lo := 0x7FF0000000000003, hi := 0 }

def fabdExecCheck : Bool :=
  fabdWords (fabdRun fabdS0x fabdS0y
    (advFabd 32 true (x 0) (x 1) (x 2))) ==
      [0x3F800000, 0x3F800000, 0, 0] &&
  fabdWords (fabdRun fabdS1x fabdS1y
    (advFabd 32 true (x 0) (x 1) (x 2))) ==
      [0x7FC00000, 0x7F800000, 0x7F800000, 0x7F800000] &&
  fabdWords (fabdRun fabdS2x fabdS2y
    (advFabd 32 true (x 0) (x 1) (x 2))) ==
      [0x7FC00001, 0x7FC00001, 0x7FC00002, 0x7FC00003] &&
  fabdWords (fabdRun fabdS3x fabdS3y
    (advFabd 32 true (x 0) (x 1) (x 2))) ==
      [0x7FC00055, 0x7FC00022, 0x7FC00033, 0x7FC00044] &&
  fabdWords (fabdRun fabdS0x fabdS0y
    (advFabd 32 false (x 0) (x 1) (x 2))) ==
      [0x3F800000, 0x3F800000, 0, 0] &&
  fabdWords (fabdRun fabdS1x fabdS1y
    (advFabd 32 false (x 0) (x 1) (x 2))) ==
      [0x7FC00000, 0x7F800000, 0, 0] &&
  fabdWords (fabdRun fabdH0x fabdH0y
    (advFabd 16 true (x 0) (x 1) (x 2))) ==
      [0x42003C00, 0, 0x44004400, 0x44004000] &&
  fabdWords (fabdRun fabdH1x fabdH1y
    (advFabd 16 true (x 0) (x 1) (x 2))) ==
      [0x7C007E00, 0x7C007C00, 0x7E017E01, 0x7E037E02] &&
  fabdWords (fabdRun fabdH2x fabdH2y
    (advFabd 16 true (x 0) (x 1) (x 2))) ==
      [0x7E227E55, 0x7E447E33, 0x00003C00, 0x44000000] &&
  fabdWords (fabdRun fabdH0x fabdH0y
    (advFabd 16 false (x 0) (x 1) (x 2))) ==
      [0x42003C00, 0, 0, 0] &&
  fabdWords (fabdRun fabdH1x fabdH1y
    (advFabd 16 false (x 0) (x 1) (x 2))) ==
      [0x7C007E00, 0x7C007C00, 0, 0] &&
  fabdWords (fabdRun fabdH2x fabdH2y
    (advFabd 16 false (x 0) (x 1) (x 2))) ==
      [0x7E227E55, 0x7E447E33, 0, 0] &&
  fabdWords (fabdRun fabdD0x fabdD0y
    (advFabd 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x3FF00000, 0, 0x3FF00000] &&
  fabdWords (fabdRun fabdD1x fabdD1y
    (advFabd 64 true (x 0) (x 1) (x 2))) ==
      [0, 0x7FF80000, 0, 0x7FF00000] &&
  fabdWords (fabdRun fabdD2x fabdD2y
    (advFabd 64 true (x 0) (x 1) (x 2))) ==
      [0x00000001, 0x7FF80000, 0x00000001, 0x7FF80000] &&
  fabdWords (fabdRun fabdD3x fabdD3y
    (advFabd 64 true (x 0) (x 1) (x 2))) ==
      [0x00000033, 0x7FF80000, 0x00000022, 0x7FF80000] &&
  fabdWords (fabdRun fabdSch0x fabdSch0y
    (advFabdScalar 16 (x 0) (x 1) (x 2))) ==
      [0x00003800, 0, 0, 0] &&
  fabdWords (fabdRun fabdSch1x fabdSch1y
    (advFabdScalar 16 (x 0) (x 1) (x 2))) ==
      [0x00007E00, 0, 0, 0] &&
  fabdWords (fabdRun fabdSch2x fabdSch2y
    (advFabdScalar 16 (x 0) (x 1) (x 2))) ==
      [0x00007E01, 0, 0, 0] &&
  fabdWords (fabdRun fabdSch3x fabdSch3y
    (advFabdScalar 16 (x 0) (x 1) (x 2))) ==
      [0x00007E03, 0, 0, 0] &&
  fabdWords (fabdRun fabdScs0x fabdScs0y
    (advFabdScalar 32 (x 0) (x 1) (x 2))) ==
      [0x3F000000, 0, 0, 0] &&
  fabdWords (fabdRun fabdScs1x fabdScs1y
    (advFabdScalar 32 (x 0) (x 1) (x 2))) ==
      [0x7FC00000, 0, 0, 0] &&
  fabdWords (fabdRun fabdScs2x fabdScs2y
    (advFabdScalar 32 (x 0) (x 1) (x 2))) ==
      [0x7FC00001, 0, 0, 0] &&
  fabdWords (fabdRun fabdScs3x fabdScs3y
    (advFabdScalar 32 (x 0) (x 1) (x 2))) ==
      [0x7FC00003, 0, 0, 0] &&
  fabdWords (fabdRun fabdScd0x fabdScd0y
    (advFabdScalar 64 (x 0) (x 1) (x 2))) ==
      [0, 0x3FE00000, 0, 0] &&
  fabdWords (fabdRun fabdScd1x fabdScd1y
    (advFabdScalar 64 (x 0) (x 1) (x 2))) ==
      [0, 0x7FF80000, 0, 0] &&
  fabdWords (fabdRun fabdScd2x fabdScd2y
    (advFabdScalar 64 (x 0) (x 1) (x 2))) ==
      [0x00000001, 0x7FF80000, 0, 0] &&
  fabdWords (fabdRun fabdScd3x fabdScd3y
    (advFabdScalar 64 (x 0) (x 1) (x 2))) ==
      [0x00000003, 0x7FF80000, 0, 0]

theorem adv_fabd_execution : fabdExecCheck = true := by
  native_decide

theorem adv_fabd_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFabd 32 true (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFabdScalar 16 (x 0) (x 1) (x 2)) = true := by
  native_decide
