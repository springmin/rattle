-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LOR limited-ordering LDLAR/STLLR byte/halfword/word/doubleword
    load and store encodings and sequential execution semantics. -/

abbrev ldlarInstr (bits : UInt32) (rt rn : Reg) : Instr :=
  .vFp (.misc (.atomicLoad bits true rt rn))

abbrev stllrInstr (bits : UInt32) (rt rn : Reg) : Instr :=
  .vFp (.misc (.atomicStore bits true rt rn))

theorem lor_encodings :
    encode (ldlarInstr 8 (x 0) (x 1)) = 0x08DF7C20 ∧
    encode (ldlarInstr 16 (x 0) (x 1)) = 0x48DF7C20 ∧
    encode (ldlarInstr 32 (x 0) (x 1)) = 0x88DF7C20 ∧
    encode (ldlarInstr 64 (x 0) (x 1)) = 0xC8DF7C20 ∧
    encode (stllrInstr 8 (x 0) (x 1)) = 0x089F7C20 ∧
    encode (stllrInstr 16 (x 0) (x 1)) = 0x489F7C20 ∧
    encode (stllrInstr 32 (x 0) (x 1)) = 0x889F7C20 ∧
    encode (stllrInstr 64 (x 0) (x 1)) = 0xC89F7C20 ∧
    decode? 0x08DF7C20 = some (ldlarInstr 8 (x 0) (x 1)) ∧
    decode? 0x48DF7C20 = some (ldlarInstr 16 (x 0) (x 1)) ∧
    decode? 0x88DF7C20 = some (ldlarInstr 32 (x 0) (x 1)) ∧
    decode? 0xC8DF7C20 = some (ldlarInstr 64 (x 0) (x 1)) ∧
    decode? 0x089F7C20 = some (stllrInstr 8 (x 0) (x 1)) ∧
    decode? 0x489F7C20 = some (stllrInstr 16 (x 0) (x 1)) ∧
    decode? 0x889F7C20 = some (stllrInstr 32 (x 0) (x 1)) ∧
    decode? 0xC89F7C20 = some (stllrInstr 64 (x 0) (x 1)) := by
  decide +kernel

def lorExec (i : Instr) (mem : Memory) (rnVal : UInt64 := 0x4000)
    (rtVal : UInt64 := 0) : State :=
  let s : State :=
    { pc := 0x1000
      mem := mem.write32 0x1000 (encode i)
      regs := (RegFile.zero.set (x 1) rnVal).set (x 2) rtVal }
  match step s with
  | .running s' => s'
  | _ => {}

def lorMem : Memory :=
  let m := Memory.zero.write64 0x4000 0x1122334455667788
  m.write32 0x4008 0xAABBCCDD

def lorLoadChecks : Bool :=
  let d := lorExec (ldlarInstr 64 (x 2) (x 1)) lorMem
  let w := lorExec (ldlarInstr 32 (x 2) (x 1)) lorMem
  let h := lorExec (ldlarInstr 16 (x 2) (x 1)) lorMem
  let b := lorExec (ldlarInstr 8 (x 2) (x 1)) lorMem
  d.getReg (x 2) == 0x1122334455667788 && d.getReg (x 1) == 0x4000 &&
  w.getReg (x 2) == 0x55667788 && h.getReg (x 2) == 0x7788 &&
  b.getReg (x 2) == 0x88

def lorStoreChecks : Bool :=
  let d := lorExec (stllrInstr 64 (x 2) (x 1)) Memory.zero 0x4000
    0x0123456789ABCDEF
  let w := lorExec (stllrInstr 32 (x 2) (x 1)) Memory.zero 0x4000
    0xFFFFFFFFFFFFFFFF
  let h := lorExec (stllrInstr 16 (x 2) (x 1)) Memory.zero 0x4000 0x1234
  let b := lorExec (stllrInstr 8 (x 2) (x 1)) Memory.zero 0x4000 0xAB
  d.mem.read64 0x4000 == 0x0123456789ABCDEF && d.getReg (x 1) == 0x4000 &&
  w.mem.read32 0x4000 == 0xFFFFFFFF && w.mem.read64 0x4000 == 0xFFFFFFFF &&
  (h.mem.read32 0x4000 &&& 0xFFFF) == 0x1234 && h.mem.read64 0x4000 == 0x1234 &&
  b.mem.read8 0x4000 == 0xAB && b.mem.read64 0x4000 == 0xAB

theorem lor_atomics_execution :
    lorLoadChecks = true ∧ lorStoreChecks = true := by
  native_decide
