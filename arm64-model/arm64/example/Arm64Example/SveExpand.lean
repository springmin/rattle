-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2p2 EXPAND: encodings, decode/encode round trips and compacting
    source elements into active destination predicate positions with
    inactive lanes zeroed for B/H element sizes. -/

def expInstr (bits : UInt32) (pg : UInt32) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveExpand bits pg zd zn))))

def expEncodingSamples : List (Instr × UInt32) :=
  [ (expInstr 8 1 (x 3) (x 2), 0x05318443)
  , (expInstr 16 1 (x 3) (x 2), 0x05718443)
  , (expInstr 32 1 (x 3) (x 2), 0x05B18443)
  , (expInstr 64 1 (x 3) (x 2), 0x05F18443)
  , (expInstr 8 7 (x 31) (x 31), 0x05319FFF)
  ]

theorem sve_expand_encodings :
    expEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  decide +kernel

def expZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def expLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def expP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def expRun (vl : Nat) (pred : PReg) (zn : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s := ({ vl := vl } : SveState)
    let s := s.setP 1 pred
    let s := s.setZ (x 2) zn
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_expand_semantics :
    let bZn := expZVec 8 [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
                          0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 0x1F]
    let b := expRun 128 (expP [0, 2, 3, 7, 15]) bZn
      (expInstr 8 1 (x 0) (x 2))
    let hZn := expZVec 16 [0x1000, 0x2000, 0x3000, 0x4000,
                           0x5000, 0x6000, 0x7000, 0x8000]
    let h := expRun 128 (expP [0, 4, 6, 14]) hZn
      (expInstr 16 1 (x 0) (x 2))
    let none := expRun 128 PReg.zero bZn
      (expInstr 8 1 (x 0) (x 2))
    b.pc = 0x2004 ∧
    expLanes 8 (b.sve.getZ (x 0)) 16 =
      [0x10, 0, 0x11, 0x12, 0, 0, 0, 0x13,
       0, 0, 0, 0, 0, 0, 0, 0x14] ∧
    expLanes 16 (h.sve.getZ (x 0)) 8 =
      [0x1000, 0, 0x2000, 0x3000, 0, 0, 0, 0x4000] ∧
    expLanes 8 (none.sve.getZ (x 0)) 16 =
      List.replicate 16 0 := by
  native_decide
