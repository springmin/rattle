-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LRCPC3 LDIAPP and STILP ordered load/store pair instructions:
    W/X forms, no-writeback and post-index/pre-index forms, encoding/decoding
    and paired memory semantics. -/

def ldiappInstr (is64 postindex : Bool) (rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.ldiapp is64 postindex rt rt2 rn)))

def stilpInstr (is64 preindex : Bool) (rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.stilp is64 preindex rt rt2 rn)))

def ldiappPair (lo hi : UInt64) (addr : UInt64) (m : Memory) : Memory :=
  (m.write64 addr lo).write64 (addr + 8) hi

def runPairInstr (i : Instr) (regs : List (Reg × UInt64))
    (m : Memory) : State :=
  let rf := regs.foldl (fun r p => r.set p.1 p.2) RegFile.zero
  let s0 : State :=
    { pc := 0x2000, regs := rf,
      mem := m.write32 0x2000 (encode i) }
  match step s0 with
  | .running s => s
  | _ => {}

theorem ldiapp_stilp_encodings :
    encode (ldiappInstr true false (x 1) (x 2) (x 3)) = 0xD9421861 ∧
    encode (ldiappInstr true true (x 1) (x 2) (x 3)) = 0xD9420861 ∧
    encode (ldiappInstr false false (x 1) (x 2) (x 3)) = 0x99421861 ∧
    encode (ldiappInstr false true (x 1) (x 2) (x 3)) = 0x99420861 ∧
    encode (ldiappInstr true false (x 0) (x 1) (x 2)) = 0xD9411840 ∧
    encode (stilpInstr true false (x 1) (x 2) (x 3)) = 0xD9021861 ∧
    encode (stilpInstr true true (x 1) (x 2) (x 3)) = 0xD9020861 ∧
    encode (stilpInstr false false (x 1) (x 2) (x 3)) = 0x99021861 ∧
    encode (stilpInstr false true (x 1) (x 2) (x 3)) = 0x99020861 ∧
    encode (stilpInstr true false (x 0) (x 1) (x 2)) = 0xD9011840 ∧
    decode? 0xD9421861 = some (ldiappInstr true false (x 1) (x 2) (x 3)) ∧
    decode? 0xD9420861 = some (ldiappInstr true true (x 1) (x 2) (x 3)) ∧
    decode? 0x99421861 = some (ldiappInstr false false (x 1) (x 2) (x 3)) ∧
    decode? 0x99420861 = some (ldiappInstr false true (x 1) (x 2) (x 3)) ∧
    decode? 0xD9021861 = some (stilpInstr true false (x 1) (x 2) (x 3)) ∧
    decode? 0xD9020861 = some (stilpInstr true true (x 1) (x 2) (x 3)) ∧
    decode? 0x99021861 = some (stilpInstr false false (x 1) (x 2) (x 3)) ∧
    decode? 0x99020861 = some (stilpInstr false true (x 1) (x 2) (x 3)) ∧
    decode? 0xD9411840 = some (ldiappInstr true false (x 0) (x 1) (x 2)) ∧
    decode? 0xD9011840 = some (stilpInstr true false (x 0) (x 1) (x 2)) := by
  native_decide

theorem ldiapp_execution :
    let m64 : Memory :=
      ldiappPair 0x1111222233334444 0x5555666677778888 0x10000 Memory.zero
    let rNoWb := runPairInstr
      (ldiappInstr true false (x 1) (x 2) (x 3))
      [(x 3, 0x10000)] m64
    let rPost := runPairInstr
      (ldiappInstr true true (x 1) (x 2) (x 3))
      [(x 3, 0x10000)] m64
    let m32 : Memory :=
      (Memory.write32 Memory.zero 0x10000 0xAABBCCDD).write32 0x10004 0xEEFF0011
    let rW := runPairInstr
      (ldiappInstr false true (x 1) (x 2) (x 3))
      [(x 3, 0x10000)] m32
    rNoWb.getReg (x 1) = 0x1111222233334444 ∧
    rNoWb.getReg (x 2) = 0x5555666677778888 ∧
    rNoWb.getReg (x 3) = 0x10000 ∧
    rNoWb.pc = 0x2004 ∧
    rPost.getReg (x 1) = 0x1111222233334444 ∧
    rPost.getReg (x 2) = 0x5555666677778888 ∧
    rPost.getReg (x 3) = 0x10010 ∧
    rW.getReg (x 1) = 0xAABBCCDD ∧
    rW.getReg (x 2) = 0xEEFF0011 ∧
    rW.getReg (x 3) = 0x10008 := by
  native_decide

theorem stilp_execution :
    let rNoWb := runPairInstr
      (stilpInstr true false (x 1) (x 2) (x 3))
      [(x 1, 0xAAAABBBBCCCCDDDD), (x 2, 0x123456789ABCDEF0),
       (x 3, 0x20000)] Memory.zero
    let rPre := runPairInstr
      (stilpInstr true true (x 1) (x 2) (x 3))
      [(x 1, 0xAAAABBBBCCCCDDDD), (x 2, 0x123456789ABCDEF0),
       (x 3, 0x20010)] Memory.zero
    let rW := runPairInstr
      (stilpInstr false true (x 1) (x 2) (x 3))
      [(x 1, 0x11111111AABBCCDD), (x 2, 0x22222222EEFF0011),
       (x 3, 0x30008)] Memory.zero
    rNoWb.getReg (x 3) = 0x20000 ∧
    rNoWb.pc = 0x2004 ∧
    rNoWb.mem.read64 0x20000 = 0xAAAABBBBCCCCDDDD ∧
    rNoWb.mem.read64 0x20008 = 0x123456789ABCDEF0 ∧
    rPre.getReg (x 3) = 0x20000 ∧
    rPre.pc = 0x2004 ∧
    rPre.mem.read64 0x20000 = 0xAAAABBBBCCCCDDDD ∧
    rPre.mem.read64 0x20008 = 0x123456789ABCDEF0 ∧
    rW.getReg (x 3) = 0x30000 ∧
    rW.pc = 0x2004 ∧
    rW.mem.read32 0x30000 = 0xAABBCCDD ∧
    rW.mem.read32 0x30004 = 0xEEFF0011 := by
  native_decide
