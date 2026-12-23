-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD table lookup instructions TBL/TBX: 8B/16B destinations,
    1-4 consecutive 16-byte table registers with modulo-32 wrapping,
    out-of-range zeroing for TBL and destination preservation for TBX,
    upper-half zeroing for 8B forms, encode/decode and execution. -/

def advTbl (isTbx q : Bool) (numTables : UInt32) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vTbl isTbx q numTables rd rn rm)))

def advTblEncodingSamples : List (Instr × UInt32) :=
  [ (advTbl false true 1 (x 0) (x 1) (x 2), 0x4E020020)
  , (advTbl false true 2 (x 3) (x 4) (x 6), 0x4E062083)
  , (advTbl false true 3 (x 7) (x 8) (x 11), 0x4E0B4107)
  , (advTbl false true 4 (x 12) (x 13) (x 17), 0x4E1161AC)
  , (advTbl false false 1 (x 0) (x 1) (x 2), 0x0E020020)
  , (advTbl false false 2 (x 3) (x 4) (x 6), 0x0E062083)
  , (advTbl true true 1 (x 0) (x 1) (x 2), 0x4E021020)
  , (advTbl true true 2 (x 3) (x 4) (x 6), 0x4E063083)
  , (advTbl true true 3 (x 7) (x 8) (x 11), 0x4E0B5107)
  , (advTbl true true 4 (x 12) (x 13) (x 17), 0x4E1171AC)
  , (advTbl true false 1 (x 0) (x 1) (x 2), 0x0E021020)
  , (advTbl true false 2 (x 3) (x 4) (x 6), 0x0E063083)
  , (advTbl false true 2 (x 3) (x 31) (x 4), 0x4E0423E3)
  , (advTbl false false 1 (x 5) (x 31) (x 6), 0x0E0603E5)
  , (advTbl true false 1 (x 7) (x 31) (x 8), 0x0E0813E7)
  ]

theorem adv_tbl_encodings :
    advTblEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advTbl false true 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advTbl false true 5 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def advTblFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def advTblRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def advTblCheck : Bool :=
  let v31 : VReg := { lo := 0x1716151413121110, hi := 0x1F1E1D1C1B1A1918 }
  let idxA : VReg := { lo := 0x1101FF201F100F00, hi := 0x0706050403020100 }
  let idxB : VReg := { lo := 0x04030201FF100F00, hi := 0 }
  let t0 : VReg := { lo := 0x4746454443424140, hi := 0x4F4E4D4C4B4A4948 }
  let t1 : VReg := { lo := 0x5756555453525150, hi := 0x5F5E5D5C5B5A5958 }
  let t2 : VReg := { lo := 0x6766656463626160, hi := 0x6F6E6D6C6B6A6968 }
  let t3 : VReg := { lo := 0x7776757473727170, hi := 0x7F7E7D7C7B7A7978 }
  let idxD : VReg := { lo := 0x3F302F201F100F00, hi := 0x014637271707FF40 }
  let fill20 : VReg := { lo := 0x2020202020202020, hi := 0x2020202020202020 }
  let fillAA : VReg := { lo := 0xAAAAAAAAAAAAAAAA, hi := 0xAAAAAAAAAAAAAAAA }
  let fillBB : VReg := { lo := 0xBBBBBBBBBBBBBBBB, hi := 0xBBBBBBBBBBBBBBBB }
  let s0 : State :=
    { pc := 0x4000
      fp := advTblFp [ (31, v31), (0, fill20), (4, idxA), (5, fillAA),
                       (6, idxB), (7, fillBB), (8, idxB),
                       (20, t0), (21, t1), (22, t2), (23, t3), (24, idxD),
                       (25, fillAA) ] }
  let a : VReg := (advTblRun s0 (advTbl false true 2 (x 3) (x 31) (x 4))).fp.getV (x 3)
  let b : VReg := (advTblRun s0 (advTbl false false 1 (x 5) (x 31) (x 6))).fp.getV (x 5)
  let c : VReg := (advTblRun s0 (advTbl true false 1 (x 7) (x 31) (x 8))).fp.getV (x 7)
  let d : VReg := (advTblRun s0
    (advTbl false true 4 (x 0) (x 20) (x 24))).fp.getV (x 0)
  let e : VReg := (advTblRun s0
    (advTbl true true 4 (x 25) (x 20) (x 24))).fp.getV (x 25)
  decide (a.lo = 0x2011000020201F10) && decide (a.hi = 0x1716151413121110) &&
  decide (b.lo = 0x1413121100001F10) && decide (b.hi = 0x0000000000000000) &&
  decide (c.lo = 0x14131211BBBB1F10) && decide (c.hi = 0x0000000000000000) &&
  decide (d.lo = 0x7F706F605F504F40) && decide (d.hi = 0x4100776757470000) &&
  decide (e.lo = 0x7F706F605F504F40) && decide (e.hi = 0x41AA77675747AAAA)

theorem adv_tbl_execution : advTblCheck = true := by
  native_decide

theorem adv_tbl_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vTbl false true 2 (x 3) (x 4) (x 6))) = true ∧
    miscNeedsFa64 (.smeZtOp (.vTbl true false 1 (x 5) (x 31) (x 6))) = true ∧
    instrNeedsFa64 (advTbl false true 2 (x 3) (x 4) (x 6)) = true := by
  native_decide
