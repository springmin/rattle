-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! LDFF1/LDNF1 real fault suppression and FFR clearing semantics. -/

def flBaseMem : Memory :=
  (Memory.zero.write32 0x1000 0xA1B2C3D4).write32 0x1004 0x11223344

def flStateWith (pred : PReg) (base : UInt64) (ranges : List AddrRange) : State :=
  let s0 : State :=
    { pc := 0x2000
      mem := flBaseMem
      sve := { vl := 128,
               p := fun j => if j.val = 0 then pred else PReg.zero,
               ffr := svePtrueMask 31 8 128 }
      readRanges := ranges }
  s0.setReg (x 1) base

def flFullPred : PReg := svePtrueMask 31 8 128
def flRange4 : List AddrRange := [{ start := 0x1000, size := 4 }]
def flRange16 : List AddrRange := [{ start := 0x1000, size := 16 }]

def flLdffB : Instr :=
  .vFp (.misc (.sveFaultLoad false false 8 8 0 (x 0) (x 1) false (x 0) 0))
def flLdnfB : Instr :=
  .vFp (.misc (.sveFaultLoad true false 8 8 0 (x 0) (x 1) false (x 0) 0))
def flLdffH : Instr :=
  .vFp (.misc (.sveFaultLoad false false 16 16 0 (x 0) (x 1) false (x 0) 0))
def flLdnfH : Instr :=
  .vFp (.misc (.sveFaultLoad true false 16 16 0 (x 0) (x 1) false (x 0) 0))

theorem ldf1_suppresses_later_fault_and_clears_ffr :
    let s := match exec (flStateWith flFullPred 0x1000 flRange4) flLdffB with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 8 0 = 0xD4 ∧
    (s.sve.getZ (x 0)).getLane 8 1 = 0xC3 ∧
    (s.sve.getZ (x 0)).getLane 8 2 = 0xB2 ∧
    (s.sve.getZ (x 0)).getLane 8 3 = 0xA1 ∧
    (s.sve.getZ (x 0)).getLane 8 4 = 0x00 ∧
    (s.sve.getZ (x 0)).getLane 8 15 = 0x00 ∧
    s.sve.ffr.getBit 0 = true ∧ s.sve.ffr.getBit 3 = true ∧
    s.sve.ffr.getBit 4 = false ∧ s.sve.ffr.getBit 15 = false := by
  native_decide

theorem ldnf1_suppresses_all_faults :
    let s := match exec (flStateWith flFullPred 0x2000 flRange4) flLdnfB with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 8 0 = 0x00 ∧
    (s.sve.getZ (x 0)).getLane 8 15 = 0x00 ∧
    s.sve.ffr.getBit 0 = false ∧ s.sve.ffr.getBit 15 = false := by
  native_decide

def outcomeIsFault : Outcome → Bool
  | .fault _ => true
  | _ => false

theorem ldf1_first_active_fault_raises :
    outcomeIsFault (exec (flStateWith flFullPred 0x2000 flRange4) flLdffB) = true := by
  native_decide

theorem ldf1_ldnf1_16bit_clear_whole_element :
    let a := match exec (flStateWith flFullPred 0x1000 flRange4) flLdffH with
      | .running s => s
      | _ => {}
    let b := match exec (flStateWith flFullPred 0x1000 flRange4) flLdnfH with
      | .running s => s
      | _ => {}
    (a.sve.getZ (x 0)).getLane 16 0 = 0xC3D4 ∧
    (a.sve.getZ (x 0)).getLane 16 1 = 0xA1B2 ∧
    (a.sve.getZ (x 0)).getLane 16 2 = 0x0000 ∧
    a.sve.ffr.getBit 0 = true ∧ a.sve.ffr.getBit 3 = true ∧
    a.sve.ffr.getBit 4 = false ∧ a.sve.ffr.getBit 5 = false ∧
    a.sve.ffr.getBit 15 = false ∧
    (b.sve.getZ (x 0)).getLane 16 0 = 0xC3D4 ∧
    (b.sve.getZ (x 0)).getLane 16 1 = 0xA1B2 ∧
    (b.sve.getZ (x 0)).getLane 16 2 = 0x0000 ∧
    b.sve.ffr.getBit 3 = true ∧ b.sve.ffr.getBit 4 = false ∧
    b.sve.ffr.getBit 5 = false := by
  native_decide

theorem ldf1_inactive_lanes_do_not_fault :
    let p2 := svePtrueMask 2 8 128
    let s := match exec (flStateWith p2 0x1000 flRange4) flLdffB with
      | .running s => s
      | _ => {}
    s.pc = 0x2004 ∧
    (s.sve.getZ (x 0)).getLane 8 0 = 0xD4 ∧
    (s.sve.getZ (x 0)).getLane 8 1 = 0xC3 ∧
    (s.sve.getZ (x 0)).getLane 8 2 = 0x00 ∧
    s.sve.ffr.getBit 0 = true ∧ s.sve.ffr.getBit 15 = true := by
  native_decide

theorem ldf1_no_fault_preserves_ffr :
    let s := match exec (flStateWith flFullPred 0x1000 flRange16) flLdffB with
      | .running s => s
      | _ => {}
    (s.sve.getZ (x 0)).getLane 8 0 = 0xD4 ∧
    (s.sve.getZ (x 0)).getLane 8 4 = 0x44 ∧
    s.sve.ffr.getBit 0 = true ∧ s.sve.ffr.getBit 15 = true := by
  native_decide
