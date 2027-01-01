-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar FNMUL H/S/D floating-point multiply-negate: encodings,
    decode/encode round trips, single-rounding product negation, signed-zero
    results, and destination upper-bit clearing. -/

abbrev fnmulInstr (bits : UInt32) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fnmul bits rd rn rm)))

theorem fnmul_encodings :
    encode (fnmulInstr 32 (x 0) (x 1) (x 2)) = 0x1E228820 ∧
    decode? 0x1E228820 = some (fnmulInstr 32 (x 0) (x 1) (x 2)) ∧
    encode (fnmulInstr 32 (x 3) (x 4) (x 5)) = 0x1E258883 ∧
    decode? 0x1E258883 = some (fnmulInstr 32 (x 3) (x 4) (x 5)) ∧
    encode (fnmulInstr 64 (x 0) (x 1) (x 2)) = 0x1E628820 ∧
    decode? 0x1E628820 = some (fnmulInstr 64 (x 0) (x 1) (x 2)) ∧
    encode (fnmulInstr 16 (x 0) (x 1) (x 2)) = 0x1EE28820 ∧
    decode? 0x1EE28820 = some (fnmulInstr 16 (x 0) (x 1) (x 2)) ∧
    encode (fnmulInstr 16 (x 3) (x 4) (x 5)) = 0x1EE58883 ∧
    decode? 0x1EE58883 = some (fnmulInstr 16 (x 3) (x 4) (x 5)) ∧
    encode (fnmulInstr 8 (x 0) (x 1) (x 2)) = 0 ∧
    encode (fnmulInstr 32 (x 0) (x 1) (x 2)) ≠ 0x1E248800 := by
  decide +kernel

def fnmulRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem fnmul_semantics :
    let fp : FpState :=
      let f : FpState := {}
      let f := f.setS (x 1) 0x40000000   -- 2.0f
      let f := f.setS (x 2) 0x40400000   -- 3.0f
      let f := f.setD (x 4) 0x4000000000000000 -- 2.0
      let f := f.setD (x 5) 0x4010000000000000 -- 4.0
      let f := f.setH (x 7) 0x4000        -- 2.0h
      let f := f.setH (x 8) 0x4400        -- 4.0h
      let f := f.setS (x 10) 0
      let f := f.setS (x 11) 0x40000000
      let f := f.setD (x 13) 0
      let f := f.setD (x 14) 0x3FF0000000000000
      f
    let s0 : State :=
      { pc := 0x2000, fp := fp,
        flags := { n := true, z := false, c := true, v := false } }
    let sf := fnmulRun s0 (fnmulInstr 32 (x 0) (x 1) (x 2))
    let df := fnmulRun s0 (fnmulInstr 64 (x 3) (x 4) (x 5))
    let hf := fnmulRun s0 (fnmulInstr 16 (x 6) (x 7) (x 8))
    let sz := fnmulRun s0 (fnmulInstr 32 (x 9) (x 10) (x 11))
    let dz := fnmulRun s0 (fnmulInstr 64 (x 12) (x 13) (x 14))
    sf.pc = 0x2004 ∧
    sf.fp.getS (x 0) = 0xC0C00000 ∧
    df.fp.getD (x 3) = 0xC020000000000000 ∧
    hf.fp.getV (x 6) = ({ lo := 0xC800, hi := 0 } : VReg) ∧
    sz.fp.getS (x 9) = 0x80000000 ∧
    dz.fp.getD (x 12) = 0x8000000000000000 ∧
    sf.flags = s0.flags := by
  native_decide

theorem fnmul_dest_upper_cleared :
    let f : FpState := (({} : FpState).setV (x 0) { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xDEADBEEF })
      |>.setS (x 1) 0x40000000
      |>.setS (x 2) 0x40400000
      |>.setH (x 7) 0x4000
      |>.setH (x 8) 0x4400
    let s0 : State := { pc := 0x2000, fp := f }
    let sf := fnmulRun s0 (fnmulInstr 32 (x 0) (x 1) (x 2))
    let hf := fnmulRun s0 (fnmulInstr 16 (x 6) (x 7) (x 8))
    sf.fp.getV (x 0) = ({ lo := 0xC0C00000, hi := 0 } : VReg) ∧
    hf.fp.getV (x 6) = ({ lo := 0xC800, hi := 0 } : VReg) := by
  native_decide
