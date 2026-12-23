-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD saturating doubling multiply high / rounding multiply-accumulate
    instructions SQDMULH, SQRDMULH, SQRDMLAH and SQRDMLSH for 4H/8H/2S/4S:
    encode/decode and signed saturating execution semantics. -/

def advSq (kind : VSqdmulhKind) (bits : UInt32) (q : Bool)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSqdmulh kind bits q vd vn vm)))

def sqdmulhEncodingSamples : List (Instr × UInt32) :=
  [ (advSq .sqdmulh 16 false (x 0) (x 1) (x 2), 0x0E62B420)
  , (advSq .sqdmulh 16 true (x 0) (x 1) (x 2), 0x4E62B420)
  , (advSq .sqdmulh 32 false (x 0) (x 1) (x 2), 0x0EA2B420)
  , (advSq .sqdmulh 32 true (x 0) (x 1) (x 2), 0x4EA2B420)
  , (advSq .sqrdmulh 16 false (x 0) (x 1) (x 2), 0x2E62B420)
  , (advSq .sqrdmulh 16 true (x 0) (x 1) (x 2), 0x6E62B420)
  , (advSq .sqrdmulh 32 false (x 0) (x 1) (x 2), 0x2EA2B420)
  , (advSq .sqrdmulh 32 true (x 0) (x 1) (x 2), 0x6EA2B420)
  , (advSq .sqrdmlah 16 false (x 0) (x 1) (x 2), 0x2E428420)
  , (advSq .sqrdmlah 16 true (x 0) (x 1) (x 2), 0x6E428420)
  , (advSq .sqrdmlah 32 false (x 0) (x 1) (x 2), 0x2E828420)
  , (advSq .sqrdmlah 32 true (x 0) (x 1) (x 2), 0x6E828420)
  , (advSq .sqrdmlsh 16 false (x 0) (x 1) (x 2), 0x2E428C20)
  , (advSq .sqrdmlsh 16 true (x 0) (x 1) (x 2), 0x6E428C20)
  , (advSq .sqrdmlsh 32 false (x 0) (x 1) (x 2), 0x2E828C20)
  , (advSq .sqrdmlsh 32 true (x 0) (x 1) (x 2), 0x6E828C20)
  ]

theorem adv_sqdmulh_encodings :
    sqdmulhEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advSq .sqdmulh 8 false (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def sqdFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def sqdRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x5000, fp := sqdFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def sqdWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def sqdmulhExecCheck : Bool :=
  let ha : VReg := { lo := 0xC000400080007FFF, hi := 0x0001FFFF80007FFF }
  let hb : VReg := { lo := 0x4000400080007FFF, hi := 0x00010002FFFF0001 }
  let hd : VReg := { lo := 0x1234000080007FFF, hi := 0xFFFE00017FFF8000 }
  let sa : VReg := { lo := 0x800000007FFFFFFF, hi := 0xC000000040000000 }
  let sb : VReg := { lo := 0x800000007FFFFFFF, hi := 0x4000000040000000 }
  let sd : VReg := { lo := 0x800000007FFFFFFF, hi := 0xFFFFFFF000000010 }
  let z : VReg := {}
  let hRunMulh (kind : VSqdmulhKind) (q : Bool) : List UInt64 :=
    sqdWords (sqdRun z ha hb (advSq kind 16 q (x 0) (x 1) (x 2)))
  let sRunMulh (kind : VSqdmulhKind) (q : Bool) : List UInt64 :=
    sqdWords (sqdRun z sa sb (advSq kind 32 q (x 0) (x 1) (x 2)))
  let hRunAcc (kind : VSqdmulhKind) (q : Bool) : List UInt64 :=
    sqdWords (sqdRun hd ha hb (advSq kind 16 q (x 0) (x 1) (x 2)))
  let sRunAcc (kind : VSqdmulhKind) (q : Bool) : List UInt64 :=
    sqdWords (sqdRun sd sa sb (advSq kind 32 q (x 0) (x 1) (x 2)))
  hRunMulh .sqdmulh false == [0x7FFF7FFE, 0xE0002000, 0, 0] &&
  hRunMulh .sqdmulh true == [0x7FFF7FFE, 0xE0002000, 0x00010000, 0x0000FFFF] &&
  sRunMulh .sqdmulh false == [0x7FFFFFFE, 0x7FFFFFFF, 0, 0] &&
  sRunMulh .sqdmulh true == [0x7FFFFFFE, 0x7FFFFFFF, 0x20000000, 0xE0000000] &&
  hRunMulh .sqrdmulh false == [0x7FFF7FFE, 0xE0002000, 0, 0] &&
  hRunMulh .sqrdmulh true == [0x7FFF7FFE, 0xE0002000, 0x00010001, 0] &&
  sRunMulh .sqrdmulh false == [0x7FFFFFFE, 0x7FFFFFFF, 0, 0] &&
  sRunMulh .sqrdmulh true == [0x7FFFFFFE, 0x7FFFFFFF, 0x20000000, 0xE0000000] &&
  hRunAcc .sqrdmlah false == [0x00007FFF, 0xF2342000, 0, 0] &&
  hRunAcc .sqrdmlah true == [0x00007FFF, 0xF2342000, 0x7FFF8001, 0xFFFE0001] &&
  sRunAcc .sqrdmlah false == [0x7FFFFFFF, 0, 0, 0] &&
  sRunAcc .sqrdmlah true == [0x7FFFFFFF, 0, 0x20000010, 0xDFFFFFF0] &&
  hRunAcc .sqrdmlsh false == [0x80000001, 0x3234E000, 0, 0] &&
  hRunAcc .sqrdmlsh true == [0x80000001, 0x3234E000, 0x7FFE8000, 0xFFFE0001] &&
  sRunAcc .sqrdmlsh false == [0x00000001, 0x80000000, 0, 0] &&
  sRunAcc .sqrdmlsh true == [0x00000001, 0x80000000, 0xE0000010, 0x1FFFFFF0]

theorem adv_sqdmulh_execution : sqdmulhExecCheck = true := by
  native_decide

theorem adv_sqdmulh_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vSqdmulh .sqrdmulh 16 true (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advSq .sqrdmlah 32 true (x 0) (x 1) (x 2)) = true := by
  native_decide
