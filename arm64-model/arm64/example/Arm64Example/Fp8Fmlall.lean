-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FP8FMA AdvSIMD FMLALLBB/BT/TB/TT vector and by-element forms:
    encodings, decode/encode round trips, element selection from each 32-bit
    container, indexed Vm byte selection, FP8 E5M2 multiply-add into FP32
    destination lanes, and invalid by-element register rejection. -/

abbrev fmlallInstr (sel : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFp8Fmlall false sel 0 vd vn vm)))

abbrev fmlallElemInstr (sel index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFp8Fmlall true sel index vd vn vm)))

theorem fmlall_fp8_encodings :
    encode (fmlallInstr 0 (x 0) (x 1) (x 2)) = 0x0E02C420 ∧
    decode? 0x0E02C420 = some (fmlallInstr 0 (x 0) (x 1) (x 2)) ∧
    encode (fmlallInstr 1 (x 0) (x 1) (x 2)) = 0x0E42C420 ∧
    decode? 0x0E42C420 = some (fmlallInstr 1 (x 0) (x 1) (x 2)) ∧
    encode (fmlallInstr 2 (x 0) (x 1) (x 2)) = 0x4E02C420 ∧
    decode? 0x4E02C420 = some (fmlallInstr 2 (x 0) (x 1) (x 2)) ∧
    encode (fmlallInstr 3 (x 0) (x 1) (x 2)) = 0x4E42C420 ∧
    decode? 0x4E42C420 = some (fmlallInstr 3 (x 0) (x 1) (x 2)) ∧
    encode (fmlallElemInstr 0 0 (x 3) (x 4) (x 5)) = 0x2F058083 ∧
    decode? 0x2F058083 = some (fmlallElemInstr 0 0 (x 3) (x 4) (x 5)) ∧
    encode (fmlallElemInstr 1 0 (x 3) (x 4) (x 5)) = 0x2F458083 ∧
    decode? 0x2F458083 = some (fmlallElemInstr 1 0 (x 3) (x 4) (x 5)) ∧
    encode (fmlallElemInstr 2 0 (x 3) (x 4) (x 5)) = 0x6F058083 ∧
    decode? 0x6F058083 = some (fmlallElemInstr 2 0 (x 3) (x 4) (x 5)) ∧
    encode (fmlallElemInstr 3 0 (x 3) (x 4) (x 5)) = 0x6F458083 ∧
    decode? 0x6F458083 = some (fmlallElemInstr 3 0 (x 3) (x 4) (x 5)) ∧
    encode (fmlallElemInstr 0 15 (x 3) (x 4) (x 5)) = 0x2F3D8883 ∧
    decode? 0x2F3D8883 = some (fmlallElemInstr 0 15 (x 3) (x 4) (x 5)) ∧
    encode (fmlallElemInstr 0 0 (x 3) (x 4) (x 8)) = 0 ∧
    encode (fmlallInstr 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (fmlallElemInstr 0 16 (x 3) (x 4) (x 5)) = 0 := by
  decide +kernel

def fmlallRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def fmlallState : State :=
  let vn : VReg := { lo := 0x4442403C4442403C, hi := 0x4442403C4442403C }
  let vm : VReg := { lo := 0x3C3C3C3C3C3C3C3C, hi := 0x3C3C3C3C3C3C3C3C }
  let vd : VReg := vFromWords32 0 0x3F800000 0x40000000 0x40400000
  { pc := 0x2000,
    fp := (({} : FpState).setV (x 0) vd).setV (x 1) vn |>.setV (x 2) vm }

theorem fmlall_fp8_vector_semantics :
    let bb := fmlallRun fmlallState (fmlallInstr 0 (x 0) (x 1) (x 2))
    let bt := fmlallRun fmlallState (fmlallInstr 1 (x 0) (x 1) (x 2))
    let tb := fmlallRun fmlallState (fmlallInstr 2 (x 0) (x 1) (x 2))
    let tt := fmlallRun fmlallState (fmlallInstr 3 (x 0) (x 1) (x 2))
    bb.pc = 0x2004 ∧
    [vWord32 (bb.fp.getV (x 0)) 0, vWord32 (bb.fp.getV (x 0)) 1,
     vWord32 (bb.fp.getV (x 0)) 2, vWord32 (bb.fp.getV (x 0)) 3] =
      [0x3F800000, 0x40000000, 0x40400000, 0x40800000] ∧
    [vWord32 (bt.fp.getV (x 0)) 0, vWord32 (bt.fp.getV (x 0)) 1,
     vWord32 (bt.fp.getV (x 0)) 2, vWord32 (bt.fp.getV (x 0)) 3] =
      [0x40000000, 0x40400000, 0x40800000, 0x40A00000] ∧
    [vWord32 (tb.fp.getV (x 0)) 0, vWord32 (tb.fp.getV (x 0)) 1,
     vWord32 (tb.fp.getV (x 0)) 2, vWord32 (tb.fp.getV (x 0)) 3] =
      [0x40400000, 0x40800000, 0x40A00000, 0x40C00000] ∧
    [vWord32 (tt.fp.getV (x 0)) 0, vWord32 (tt.fp.getV (x 0)) 1,
     vWord32 (tt.fp.getV (x 0)) 2, vWord32 (tt.fp.getV (x 0)) 3] =
      [0x40800000, 0x40A00000, 0x40C00000, 0x40E00000] := by
  native_decide

theorem fmlall_fp8_elem_semantics :
    let vm : VReg := { lo := 0x3C3C403C3C3C3C3C, hi := 0x3C3C3C3C3C3C3C3C }
    let s := { fmlallState with fp := fmlallState.fp.setV (x 2) vm }
    let bb := fmlallRun s (fmlallElemInstr 0 5 (x 0) (x 1) (x 2))
    let tt := fmlallRun s (fmlallElemInstr 3 5 (x 0) (x 1) (x 2))
    [vWord32 (bb.fp.getV (x 0)) 0, vWord32 (bb.fp.getV (x 0)) 1,
     vWord32 (bb.fp.getV (x 0)) 2, vWord32 (bb.fp.getV (x 0)) 3] =
      [0x40000000, 0x40400000, 0x40800000, 0x40A00000] ∧
    [vWord32 (tt.fp.getV (x 0)) 0, vWord32 (tt.fp.getV (x 0)) 1,
     vWord32 (tt.fp.getV (x 0)) 2, vWord32 (tt.fp.getV (x 0)) 3] =
      [0x41000000, 0x41100000, 0x41200000, 0x41300000] := by
  native_decide
