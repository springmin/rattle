-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD URECPE/URSQRTE unsigned integer reciprocal and reciprocal
    square-root estimates: encodings, decode/encode round trips, table
    lookup, saturation, 2S/4S vector results and Q=0 upper-half clearing. -/

abbrev uestInstr (isSqrt q : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vUnsignedEstimate isSqrt q vd vn)))

theorem unsigned_estimate_encodings :
    encode (uestInstr false false (x 0) (x 1)) = 0x0EA1C820 ∧
    decode? 0x0EA1C820 = some (uestInstr false false (x 0) (x 1)) ∧
    encode (uestInstr false true (x 0) (x 1)) = 0x4EA1C820 ∧
    decode? 0x4EA1C820 = some (uestInstr false true (x 0) (x 1)) ∧
    encode (uestInstr false false (x 2) (x 3)) = 0x0EA1C862 ∧
    decode? 0x0EA1C862 = some (uestInstr false false (x 2) (x 3)) ∧
    encode (uestInstr true false (x 2) (x 3)) = 0x2EA1C862 ∧
    decode? 0x2EA1C862 = some (uestInstr true false (x 2) (x 3)) ∧
    encode (uestInstr true true (x 2) (x 3)) = 0x6EA1C862 ∧
    decode? 0x6EA1C862 = some (uestInstr true true (x 2) (x 3)) ∧
    decode? 0x0EE1C820 = none := by
  decide +kernel

def uestRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem unsigned_estimate_semantics :
    let fp : FpState :=
      let f : FpState := {}
      let x1 := vFromWords32 0 1 0x80000000 0xFFFFFFFF
      let x2 := vFromWords32 0x80800000 0x81000000 0 0
      let x3 := vFromWords32 0x40000000 0x7FFFFFFF 0x80000000 0xFFFFFFFF
      let x4 := vFromWords32 0x40800000 0x80000000 0 0
      let f := f.setV (x 1) x1
      let f := f.setV (x 2) { x2 with hi := 0xDEADBEEFDEADBEEF }
      let f := f.setV (x 3) x3
      let f := f.setV (x 4) { x4 with hi := 0xDEADBEEFDEADBEEF }
      f
    let s0 : State := { pc := 0x2000, fp := fp }
    let rec4 := uestRun s0 (uestInstr false true (x 0) (x 1))
    let rec2 := uestRun s0 (uestInstr false false (x 0) (x 2))
    let rsq4 := uestRun s0 (uestInstr true true (x 5) (x 3))
    let rsq2 := uestRun s0 (uestInstr true false (x 5) (x 4))
    [vWord32 (rec4.fp.getV (x 0)) 0, vWord32 (rec4.fp.getV (x 0)) 1,
     vWord32 (rec4.fp.getV (x 0)) 2, vWord32 (rec4.fp.getV (x 0)) 3] =
      [0xFFFFFFFF, 0xFFFFFFFF, 0xFF800000, 0x80000000] ∧
    rec2.fp.getV (x 0) =
      ({ lo := 0xFD800000FE800000, hi := 0 } : VReg) ∧
    [vWord32 (rsq4.fp.getV (x 5)) 0, vWord32 (rsq4.fp.getV (x 5)) 1,
     vWord32 (rsq4.fp.getV (x 5)) 2, vWord32 (rsq4.fp.getV (x 5)) 3] =
      [0xFF800000, 0xB5000000, 0xB4800000, 0x80000000] ∧
    rsq2.fp.getV (x 5) =
      ({ lo := 0xB4800000FE800000, hi := 0 } : VReg) ∧
    rec4.pc = 0x2004 := by
  native_decide
