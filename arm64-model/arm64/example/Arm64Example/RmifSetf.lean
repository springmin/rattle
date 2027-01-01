-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FlagM RMIF, SETF8 and SETF16 instructions: encodings and decoding,
    rotate-right/flag-mask insertion, and 8/16-bit NZV flag evaluation with
    preserved C. -/

def rmifInstr (shift mask : UInt32) (rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.rmif shift mask rn)))

def setfInstr (is16 : Bool) (rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.setf is16 rn)))

def runFlagInstrRegs (i : Instr) (regs : List (Reg × UInt64))
    (f : Flags) : State :=
  let rf := regs.foldl (fun r p => r.set p.1 p.2) RegFile.zero
  match exec ({ pc := 0x4000, flags := f, regs := rf } : State) i with
  | .running s => s
  | _ => {}

def mkFlags (n z c v : Bool) : Flags := { n, z, c, v }

theorem rmif_setf_encodings :
    encode (rmifInstr 0 0 (x 0)) = 0xBA000400 ∧
    encode (rmifInstr 1 0 (x 0)) = 0xBA008400 ∧
    encode (rmifInstr 0 1 (x 0)) = 0xBA000401 ∧
    encode (rmifInstr 0 0 (x 1)) = 0xBA000420 ∧
    encode (rmifInstr 63 15 (x 0)) = 0xBA1F840F ∧
    encode (rmifInstr 5 10 (x 17)) = 0xBA02862A ∧
    encode (setfInstr false (x 0)) = 0x3A00080D ∧
    encode (setfInstr true (x 0)) = 0x3A00480D ∧
    encode (setfInstr false (x 31)) = 0x3A000BED ∧
    encode (setfInstr true (x 15)) = 0x3A0049ED ∧
    decode? 0xBA000400 = some (rmifInstr 0 0 (x 0)) ∧
    decode? 0xBA1F840F = some (rmifInstr 63 15 (x 0)) ∧
    decode? 0xBA02862A = some (rmifInstr 5 10 (x 17)) ∧
    decode? 0x3A00080D = some (setfInstr false (x 0)) ∧
    decode? 0x3A00480D = some (setfInstr true (x 0)) ∧
    decode? 0x3A0049ED = some (setfInstr true (x 15)) ∧
    decode? 0xBB000400 = none := by
  native_decide

theorem rmif_execution :
    let fZero := mkFlags false false false false
    let fOld := mkFlags true true true true
    let rAll := runFlagInstrRegs (rmifInstr 0 0xF (x 1))
      [(x 1, 0x8000000000000008)] fZero
    let rSel := runFlagInstrRegs (rmifInstr 0 0x5 (x 1))
      [(x 1, 0xA)] fOld
    let rWrap := runFlagInstrRegs (rmifInstr 60 0xF (x 1))
      [(x 1, 0x8000000000000001)] fZero
    let rRot := runFlagInstrRegs (rmifInstr 4 0xF (x 1))
      [(x 1, 0x11)] fZero
    rAll.flags = mkFlags true false false false ∧
    rAll.pc = 0x4004 ∧
    rSel.flags = mkFlags true false true false ∧
    rWrap.flags = mkFlags true false false false ∧
    rRot.flags = mkFlags false false false true := by
  native_decide

theorem setf_execution :
    let fC1Z0 := mkFlags false false true false
    let fC1Z1 := mkFlags true false true true
    let s8_7F := runFlagInstrRegs (setfInstr false (x 1))
      [(x 1, 0x7F)] fC1Z0
    let s8_80 := runFlagInstrRegs (setfInstr false (x 1))
      [(x 1, 0x80)] fC1Z0
    let s8_100 := runFlagInstrRegs (setfInstr false (x 1))
      [(x 1, 0x100)] fC1Z0
    let s8_0 := runFlagInstrRegs (setfInstr false (x 1))
      [(x 1, 0)] fC1Z0
    let s8_FF00 := runFlagInstrRegs (setfInstr false (x 1))
      [(x 1, 0xFFFFFF00)] fC1Z0
    let s16_7FFF := runFlagInstrRegs (setfInstr true (x 1))
      [(x 1, 0x7FFF)] fC1Z0
    let s16_8000 := runFlagInstrRegs (setfInstr true (x 1))
      [(x 1, 0x8000)] fC1Z0
    let s16_10000 := runFlagInstrRegs (setfInstr true (x 1))
      [(x 1, 0x10000)] fC1Z0
    let s16_0 := runFlagInstrRegs (setfInstr true (x 1))
      [(x 1, 0)] fC1Z1
    let s16_FFFF := runFlagInstrRegs (setfInstr true (x 1))
      [(x 1, 0xFFFF)] fC1Z0
    s8_7F.flags = mkFlags false false true false ∧
    s8_7F.pc = 0x4004 ∧
    s8_80.flags = mkFlags true false true true ∧
    s8_100.flags = mkFlags false true true true ∧
    s8_0.flags = mkFlags false true true false ∧
    s8_FF00.flags = mkFlags false true true true ∧
    s16_7FFF.flags = mkFlags false false true false ∧
    s16_8000.flags = mkFlags true false true true ∧
    s16_10000.flags = mkFlags false true true true ∧
    s16_0.flags = mkFlags false true true false ∧
    s16_FFFF.flags = mkFlags true false true true := by
  native_decide
