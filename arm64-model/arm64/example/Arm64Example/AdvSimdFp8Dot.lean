-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FEAT_FP8DOT2/FP8DOT4 FDOT: 2-way FP8-to-FP16 and 4-way
    FP8-to-FP32 vector and by-element forms, 64/128-bit Q forms,
    encoding/index bit split, FPMR controls and invalid field rejection. -/

def vdot8Instr (is16 isElem q : Bool) (index : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vFp8Dot is16 isElem q index vd vn vm))))

def vdot8EncodingSamples : List (Instr × UInt32) :=
  [ (vdot8Instr true false true 0 (x 0) (x 1) (x 2), 0x4E42FC20)
  , (vdot8Instr true false false 0 (x 3) (x 4) (x 5), 0x0E45FC83)
  , (vdot8Instr false false true 0 (x 6) (x 7) (x 8), 0x4E08FCE6)
  , (vdot8Instr false false false 0 (x 9) (x 10) (x 11), 0x0E0BFD49)
  , (vdot8Instr true true true 3 (x 0) (x 1) (x 2), 0x4F720020)
  , (vdot8Instr false true true 2 (x 6) (x 7) (x 9), 0x4F0908E6)
  ]

theorem advsimd_fp8_dot_encodings :
    vdot8EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (vdot8Instr true true true 7 (x 31) (x 30) (x 15))) =
      some (vdot8Instr true true true 7 (x 31) (x 30) (x 15)) ∧
    decode? (encode (vdot8Instr false true false 3 (x 31) (x 30) (x 31))) =
      some (vdot8Instr false true false 3 (x 31) (x 30) (x 31)) ∧
    encode (vdot8Instr true true true 8 (x 0) (x 1) (x 2)) = 0 ∧
    encode (vdot8Instr false true true 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (vdot8Instr true true true 0 (x 0) (x 1) (x 16)) = 0 := by
  decide +kernel

def vdot8ZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def vdot8VR (bits : Nat) (vals : List UInt64) : VReg :=
  zregToVreg (vdot8ZVec bits vals)

def vdot8Lanes (bits : Nat) (v : VReg) (n : Nat) : List UInt64 :=
  let z := vregToZreg v
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def vdot8Run (fpmr : UInt64) (vd vn vm : VReg) (i : Instr) : State :=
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

def vdot8Zn16 : ZReg :=
  vdot8ZVec 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
                0x3C40, 0x423C, 0x4444, 0x4040]

def vdot8Zm16One : ZReg := vdot8ZVec 16 (List.replicate 8 0x3C3C)

def vdot8Zda16 : ZReg :=
  vdot8ZVec 16 [0x0000, 0x3C00, 0x4000, 0x4200,
                0x4400, 0x4500, 0x4600, 0x4700]

theorem advsimd_fp8_dot_f16_semantics :
    let v := vdot8Run 0 (vdot8VR 16 [0x0000, 0x3C00, 0x4000, 0x4200,
                                     0x4400, 0x4500, 0x4600, 0x4700])
      (vdot8VR 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
                   0x3C40, 0x423C, 0x4444, 0x4040])
      (vdot8VR 16 (List.replicate 8 0x3C3C))
      (vdot8Instr true false true 0 (x 0) (x 1) (x 2))
    let el := vdot8Run 0 (vdot8VR 16 (List.replicate 8 0))
      (vdot8VR 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
                   0x3C40, 0x423C, 0x4444, 0x4040])
      (vdot8VR 16 [0x3C3C, 0x3C3C, 0x3C3C, 0x4040,
                   0x3C3C, 0x3C3C, 0x3C3C, 0x3C3C])
      (vdot8Instr true true true 3 (x 0) (x 1) (x 2))
    let q0 := vdot8Run 0 (vdot8VR 16 (List.replicate 8 0))
      (vdot8VR 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
                   0x3C40, 0x423C, 0x4444, 0x4040])
      (vdot8VR 16 (List.replicate 8 0x3C3C))
      (vdot8Instr true false false 0 (x 0) (x 1) (x 2))
    v.pc = 0x2004 ∧
    vdot8Lanes 16 (v.fp.getV (x 0)) 8 =
      [0x4200, 0x4800, 0x4400, 0x4700,
       0x4700, 0x4880, 0x4B00, 0x4980] ∧
    vdot8Lanes 16 (el.fp.getV (x 0)) 8 =
      [0x4600, 0x4B00, 0x4400, 0x4800,
       0x4600, 0x4800, 0x4C00, 0x4800] ∧
    vdot8Lanes 16 (q0.fp.getV (x 0)) 4 =
      [0x4200, 0x4700, 0x4000, 0x4400] ∧
    (q0.fp.getV (x 0)).hi = 0 := by
  native_decide

theorem advsimd_fp8_dot_f32_semantics :
    let v := vdot8Run 0
      (vdot8VR 32 [0, 0x3F800000, 0x40000000, 0x40400000])
      (vdot8VR 32 [0x4442403C, 0x3C3C3C3C,
                   0x40404040, 0x3C3C3C3C])
      (vdot8VR 32 (List.replicate 4 0x3C3C3C3C))
      (vdot8Instr false false true 0 (x 0) (x 1) (x 2))
    let el := vdot8Run 0 (vdot8VR 32 (List.replicate 4 0))
      (vdot8VR 32 [0x4442403C, 0x3C3C3C3C,
                   0x40404040, 0x3C3C3C3C])
      (vdot8VR 32 [0x3C3C3C3C, 0x40404040,
                   0x3C3C3C3C, 0x3C3C3C3C])
      (vdot8Instr false true true 1 (x 0) (x 1) (x 2))
    vdot8Lanes 32 (v.fp.getV (x 0)) 4 =
      [0x41200000, 0x40A00000, 0x41200000, 0x40E00000] ∧
    vdot8Lanes 32 (el.fp.getV (x 0)) 4 =
      [0x41A00000, 0x41000000, 0x41800000, 0x41000000] := by
  native_decide
