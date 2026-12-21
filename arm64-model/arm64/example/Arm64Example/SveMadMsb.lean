-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE MAD/MSB multiply-add/subtract to multiplicand. -/

def zLanesFrom (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => zLanesFrom bits (i + 1) vs (acc.setLane bits i v)

def zLanes (bits : Nat) (vals : List UInt64) : ZReg :=
  zLanesFrom bits 0 vals ZReg.zero

theorem sve_mad_encodes :
    encode (.vFp (.misc (.sveMad false 8 0 (x 0) (x 0) (x 1)))) = 0x0400C020 ∧
    encode (.vFp (.misc (.sveMad false 16 0 (x 0) (x 0) (x 1)))) = 0x0440C020 ∧
    encode (.vFp (.misc (.sveMad false 32 0 (x 0) (x 0) (x 1)))) = 0x0480C020 ∧
    encode (.vFp (.misc (.sveMad false 64 0 (x 0) (x 0) (x 1)))) = 0x04C0C020 ∧
    encode (.vFp (.misc (.sveMad true 8 0 (x 0) (x 0) (x 1)))) = 0x0400E020 ∧
    encode (.vFp (.misc (.sveMad true 16 3 (x 5) (x 7) (x 9)))) = 0x0447ED25 ∧
    encode (.vFp (.misc (.sveMad false 64 7 (x 31) (x 30) (x 29)))) = 0x04DEDFBF ∧
    encode (.vFp (.misc (.sveMad true 32 0 (x 5) (x 7) (x 9)))) = 0x0487E125 := by
  decide +kernel

theorem sve_mad_roundtrip :
    decode? (encode (.vFp (.misc (.sveMad false 8 0 (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.sveMad false 8 0 (x 0) (x 0) (x 1)))) ∧
    decode? (encode (.vFp (.misc (.sveMad true 16 3 (x 5) (x 7) (x 9))))) =
      some (.vFp (.misc (.sveMad true 16 3 (x 5) (x 7) (x 9)))) ∧
    decode? (encode (.vFp (.misc (.sveMad false 64 7 (x 31) (x 30) (x 29))))) =
      some (.vFp (.misc (.sveMad false 64 7 (x 31) (x 30) (x 29)))) ∧
    decode? (encode (.vFp (.misc (.sveMad true 32 0 (x 5) (x 7) (x 9))))) =
      some (.vFp (.misc (.sveMad true 32 0 (x 5) (x 7) (x 9)))) := by
  decide +kernel

def madZdnB : ZReg := zLanes 8 [0xFF, 0x80, 0x12, 0x7F]
def madZmB : ZReg := zLanes 8 [0x02, 0x04, 0x10, 0x03]
def madZaB : ZReg := zLanes 8 [0x01, 0x7F, 0x00, 0x80]

def madZdnH : ZReg := zLanes 16 [0xFFFF, 0x8000, 0x1234, 0x7FFF]
def madZmH : ZReg := zLanes 16 [0x0002, 0x0004, 0x0100, 0x0003]
def madZaH : ZReg := zLanes 16 [0x0001, 0x7FFF, 0x8000, 0xFFFF]

def madZdnS : ZReg := zLanes 32 [0xFFFFFFFF, 0x80000000, 0x12345678, 0x00000002]
def madZmS : ZReg := zLanes 32 [0xFFFFFFFF, 0x00000002, 0x00000003, 0x80000000]
def madZaS : ZReg := zLanes 32 [0x00000000, 0x00000001, 0x80000000, 0x00000005]

def madZdnD : ZReg :=
  zLanes 64 [0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x123456789ABCDEF0, 0x2]
def madZmD : ZReg :=
  zLanes 64 [0xFFFFFFFFFFFFFFFF, 0x2, 0x3, 0x8000000000000000]
def madZaD : ZReg :=
  zLanes 64 [0x0, 0x1, 0x8000000000000000, 0x5]

theorem sve_mad_msb_all_widths :
    let fullB := svePtrueMask 31 8 256
    let fullH := svePtrueMask 31 16 256
    let fullS := svePtrueMask 31 32 256
    let fullD := svePtrueMask 31 64 256
    let rB := sveMadZ false 8 256 fullB madZdnB madZmB madZaB
    let sB := sveMadZ true 8 256 fullB madZdnB madZmB madZaB
    let rH := sveMadZ false 16 256 fullH madZdnH madZmH madZaH
    let sH := sveMadZ true 16 256 fullH madZdnH madZmH madZaH
    let rS := sveMadZ false 32 256 fullS madZdnS madZmS madZaS
    let sS := sveMadZ true 32 256 fullS madZdnS madZmS madZaS
    let rD := sveMadZ false 64 256 fullD madZdnD madZmD madZaD
    let sD := sveMadZ true 64 256 fullD madZdnD madZmD madZaD
    rB.getLane 8 0 = 0xFF ∧ rB.getLane 8 1 = 0x7F ∧
    rB.getLane 8 2 = 0x20 ∧ rB.getLane 8 3 = 0xFD ∧
    sB.getLane 8 0 = 0x03 ∧ sB.getLane 8 1 = 0x7F ∧
    sB.getLane 8 2 = 0xE0 ∧ sB.getLane 8 3 = 0x03 ∧
    rH.getLane 16 0 = 0xFFFF ∧ rH.getLane 16 1 = 0x7FFF ∧
    rH.getLane 16 2 = 0xB400 ∧ rH.getLane 16 3 = 0x7FFC ∧
    sH.getLane 16 0 = 0x0003 ∧ sH.getLane 16 1 = 0x7FFF ∧
    sH.getLane 16 2 = 0x4C00 ∧ sH.getLane 16 3 = 0x8002 ∧
    rS.getLane 32 0 = 0x00000001 ∧ rS.getLane 32 1 = 0x00000001 ∧
    rS.getLane 32 2 = 0xB69D0368 ∧ rS.getLane 32 3 = 0x00000005 ∧
    sS.getLane 32 0 = 0xFFFFFFFF ∧ sS.getLane 32 1 = 0x00000001 ∧
    sS.getLane 32 2 = 0x4962FC98 ∧ sS.getLane 32 3 = 0x00000005 ∧
    rD.getLane 64 0 = 0x0000000000000001 ∧ rD.getLane 64 1 = 0x0000000000000001 ∧
    rD.getLane 64 2 = 0xB69D0369D0369CD0 ∧ rD.getLane 64 3 = 0x0000000000000005 ∧
    sD.getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧ sD.getLane 64 1 = 0x0000000000000001 ∧
    sD.getLane 64 2 = 0x4962FC962FC96330 ∧ sD.getLane 64 3 = 0x0000000000000005 := by
  native_decide

theorem sve_mad_msb_predicate_merge :
    let p2 := svePtrueMask 2 32 128
    let m := sveMadZ false 32 128 p2 madZdnS madZmS madZaS
    let s := sveMadZ true 32 128 p2 madZdnS madZmS madZaS
    m.getLane 32 0 = 0x00000001 ∧ m.getLane 32 1 = 0x00000001 ∧
    m.getLane 32 2 = 0x12345678 ∧ m.getLane 32 3 = 0x00000002 ∧
    s.getLane 32 0 = 0xFFFFFFFF ∧ s.getLane 32 1 = 0x00000001 ∧
    s.getLane 32 2 = 0x12345678 ∧ s.getLane 32 3 = 0x00000002 := by
  native_decide

def madExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun j => if j.val = 0 then svePtrueMask 2 32 128 else PReg.zero,
             z := fun j =>
               if j = (x 0) then madZdnS
               else if j = (x 1) then madZmS
               else if j = (x 2) then madZaS
               else ZReg.zero } }

theorem sve_msb_exec_step :
    let s := match exec madExecState (.vFp (.misc (.sveMad true 32 0 (x 0) (x 1) (x 2)))) with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0xFFFFFFFF ∧
    (s.sve.getZ (x 0)).getLane 32 1 = 0x00000001 ∧
    (s.sve.getZ (x 0)).getLane 32 2 = 0x12345678 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0x00000002 := by
  native_decide
