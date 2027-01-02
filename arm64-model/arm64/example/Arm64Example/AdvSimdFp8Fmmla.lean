-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP8 widening FMMLA: FP8-to-FP16 (FEAT_F8F16MM) and
    FP8-to-FP32 (FEAT_F8F32MM) encodings, decode/encode round trips,
    two 64-bit matrix segments / single 128-bit matrix accumulation and
    FPMR format/scaling propagation. -/

def vfm8Instr (is16 : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vFp8Fmmla is16 vd vn vm))))

theorem advsimd_fp8_fmmla_encodings :
    encode (vfm8Instr false (x 0) (x 1) (x 2)) = 0x6E82EC20 ∧
    decode? 0x6E82EC20 = some (vfm8Instr false (x 0) (x 1) (x 2)) ∧
    encode (vfm8Instr true (x 3) (x 4) (x 5)) = 0x6E05EC83 ∧
    decode? 0x6E05EC83 = some (vfm8Instr true (x 3) (x 4) (x 5)) ∧
    decode? (encode (vfm8Instr false (x 31) (x 30) (x 29))) =
      some (vfm8Instr false (x 31) (x 30) (x 29)) ∧
    decode? (encode (vfm8Instr true (x 31) (x 30) (x 29))) =
      some (vfm8Instr true (x 31) (x 30) (x 29)) := by
  decide +kernel

def vfm8ZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def vfm8VR (bits : Nat) (vals : List UInt64) : VReg :=
  zregToVreg (vfm8ZVec bits vals)

def vfm8Lanes (bits : Nat) (v : VReg) (n : Nat) : List UInt64 :=
  let z := vregToZreg v
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def vfm8Run (fpmr : UInt64) (vd vn vm : VReg) (i : Instr) : State :=
  let fp : FpState :=
    let f := ({} : FpState)
    let f := f.setV (x 0) vd
    let f := f.setV (x 1) vn
    f.setV (x 2) vm
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, fpmr := fpmr, fp := fp, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem advsimd_fp8_fmmla_semantics :
    let r16 := vfm8Run 0
      (vfm8VR 16 [0x0000, 0x3C00, 0x4000, 0x4200, 0, 0, 0, 0])
      (vfm8VR 16 [0x3C3C, 0x3C3C, 0x3C3C, 0x3C3C,
                  0x4040, 0x4040, 0x4040, 0x4040])
      (vfm8VR 16 (List.replicate 8 0x3C3C))
      (vfm8Instr true (x 0) (x 1) (x 2))
    let r32 := vfm8Run 0
      (vfm8VR 32 [0, 0x3F800000, 0x40000000, 0x40400000])
      (vfm8VR 32 [0x3C3C3C3C, 0x3C3C3C3C,
                  0x40404040, 0x40404040])
      (vfm8VR 32 [0x3C3C3C3C, 0x3C3C3C3C,
                  0x42424242, 0x42424242])
      (vfm8Instr false (x 0) (x 1) (x 2))
    let scaled := vfm8Run ((1 : UInt64) <<< 16)
      (vfm8VR 32 (List.replicate 4 0))
      (vfm8VR 32 [0x3C3C3C3C, 0x3C3C3C3C,
                  0x40404040, 0x40404040])
      (vfm8VR 32 [0x3C3C3C3C, 0x3C3C3C3C,
                  0x42424242, 0x42424242])
      (vfm8Instr false (x 0) (x 1) (x 2))
    r16.pc = 0x2004 ∧
    vfm8Lanes 16 (r16.fp.getV (x 0)) 8 =
      [0x4400, 0x4500, 0x4600, 0x4700,
       0x4800, 0x4800, 0x4800, 0x4800] ∧
    vfm8Lanes 32 (r32.fp.getV (x 0)) 4 =
      [0x41000000, 0x41C80000, 0x41900000, 0x424C0000] ∧
    vfm8Lanes 32 (scaled.fp.getV (x 0)) 4 =
      [0x40800000, 0x41400000, 0x41000000, 0x41C00000] := by
  native_decide
