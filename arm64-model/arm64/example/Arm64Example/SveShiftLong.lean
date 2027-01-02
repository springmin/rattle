-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 SSHLLB/SSHLLT/USHLLB/USHLLT shift-left-long by immediate:
    encodings, decode/encode round trips, bottom/top source element
    selection, signed/unsigned widening and immediate shift amount. -/

def sveShiftLongInstr (unsigned top : Bool) (bits : UInt32) (zd zn : Reg)
    (amount : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveShiftLong unsigned top bits zd zn amount)))

theorem sve_shift_long_encodings :
    encode (sveShiftLongInstr false false 8 (x 0) (x 1) 0) = 0x4508A020 ∧
    decode? 0x4508A020 = some (sveShiftLongInstr false false 8 (x 0) (x 1) 0) ∧
    encode (sveShiftLongInstr false false 8 (x 0) (x 1) 3) = 0x450BA020 ∧
    decode? 0x450BA020 = some (sveShiftLongInstr false false 8 (x 0) (x 1) 3) ∧
    encode (sveShiftLongInstr false true 16 (x 0) (x 1) 5) = 0x4515A420 ∧
    decode? 0x4515A420 = some (sveShiftLongInstr false true 16 (x 0) (x 1) 5) ∧
    encode (sveShiftLongInstr true false 32 (x 0) (x 1) 7) = 0x4547A820 ∧
    decode? 0x4547A820 = some (sveShiftLongInstr true false 32 (x 0) (x 1) 7) ∧
    encode (sveShiftLongInstr true true 32 (x 0) (x 1) 7) = 0x4547AC20 ∧
    decode? 0x4547AC20 = some (sveShiftLongInstr true true 32 (x 0) (x 1) 7) ∧
    encode (sveShiftLongInstr true true 8 (x 31) (x 30) 7) = 0x450FAFDF ∧
    decode? 0x450FAFDF = some (sveShiftLongInstr true true 8 (x 31) (x 30) 7) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def shiftLongRun (zd zn : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zn
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanesOf (bits : Nat) (z : ZReg) : List UInt64 :=
  (List.range (128 / bits)).map fun i => z.getLane bits i

theorem sve_sshll_semantics :
    let znb := zOf 8 [1, 0x11, 0xFF, 0x11, 0x80, 0x11, 0xFE, 0x11,
      0x7F, 0x11, 0x80, 0x11, 42, 0x11, 0xF9, 0x11]
    let bottom := shiftLongRun ZReg.zero znb
      (sveShiftLongInstr false false 8 (x 3) (x 4) 3)
    let znt := zOf 8 [0, 0xFF, 0, 0x80, 0, 0x7F, 0, 0xFE,
      0, 0x10, 0, 0xF0, 0, 0x00, 0, 0xAA]
    let top := shiftLongRun ZReg.zero znt
      (sveShiftLongInstr false true 8 (x 3) (x 4) 2)
    lanesOf 16 (bottom.sve.getZ (x 3)) =
      [0x0008, 0xFFF8, 0xFC00, 0xFFF0, 0x03F8, 0xFC00, 0x0150, 0xFFC8] ∧
    lanesOf 16 (top.sve.getZ (x 3)) =
      [0xFFFC, 0xFE00, 0x01FC, 0xFFF8, 0x0040, 0xFFC0, 0x0000, 0xFEA8] ∧
    bottom.pc = 0x2004 := by
  native_decide

theorem sve_ushll_semantics :
    let b := shiftLongRun ZReg.zero (zOf 32 [0x80000001, 0, 0xFFFFFFFF, 0])
      (sveShiftLongInstr true false 32 (x 3) (x 4) 7)
    let t := shiftLongRun ZReg.zero (zOf 32 [0, 0x00000001, 0, 0x80000000])
      (sveShiftLongInstr true true 32 (x 3) (x 4) 1)
    let s := shiftLongRun ZReg.zero (zOf 32 [0, 0xFFFFFFFF, 0, 0x80000000])
      (sveShiftLongInstr false true 32 (x 3) (x 4) 1)
    lanesOf 64 (b.sve.getZ (x 3)) = [0x0000004000000080, 0x0000007FFFFFFF80] ∧
    lanesOf 64 (t.sve.getZ (x 3)) = [0x0000000000000002, 0x0000000100000000] ∧
    lanesOf 64 (s.sve.getZ (x 3)) =
      [0xFFFFFFFFFFFFFFFE, 0xFFFFFFFF00000000] ∧
    b.pc = 0x2004 := by
  native_decide
