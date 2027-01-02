-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FP8 widening FMMLA: FP8-to-FP16 (FEAT_F8F16MM) and FP8-to-FP32
    (FEAT_F8F32MM): encodings, decode/encode round trips, 64/128-bit
    segment matrix accumulation and FPMR format/scaling propagation. -/

def sfm8Instr (kind : SveFmmlaKind) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.sveFmmla kind zda zn zm))

theorem sve_fmmla_fp8_encodings :
    encode (sfm8Instr .fp8ToFp32 (x 0) (x 1) (x 2)) = 0x6422E020 ∧
    decode? 0x6422E020 = some (sfm8Instr .fp8ToFp32 (x 0) (x 1) (x 2)) ∧
    encode (sfm8Instr .fp8ToFp16 (x 3) (x 4) (x 5)) = 0x6465E083 ∧
    decode? 0x6465E083 = some (sfm8Instr .fp8ToFp16 (x 3) (x 4) (x 5)) ∧
    decode? (encode (sfm8Instr .fp8ToFp32 (x 31) (x 30) (x 29))) =
      some (sfm8Instr .fp8ToFp32 (x 31) (x 30) (x 29)) ∧
    decode? (encode (sfm8Instr .fp8ToFp16 (x 31) (x 30) (x 29))) =
      some (sfm8Instr .fp8ToFp16 (x 31) (x 30) (x 29)) := by
  decide +kernel

def sfm8ZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sfm8Lanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def sfm8Run (vl : Nat) (fpmr : UInt64) (zda zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s := ({ vl := vl } : SveState)
    let s := s.setZ (x 0) zda
    let s := s.setZ (x 1) zn
    let s := s.setZ (x 2) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, fpmr := fpmr, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_fmmla_fp8_semantics :
    let z16da := sfm8ZVec 16 [0x0000, 0x3C00, 0x4000, 0x4200,
                               0, 0, 0, 0]
    let z16n := sfm8ZVec 16 [0x3C3C, 0x3C3C, 0x3C3C, 0x3C3C,
                             0x4040, 0x4040, 0x4040, 0x4040]
    let z16m := sfm8ZVec 16 (List.replicate 8 0x3C3C)
    let r16 := sfm8Run 128 0 z16da z16n z16m
      (sfm8Instr .fp8ToFp16 (x 0) (x 1) (x 2))
    let z32da := sfm8ZVec 32 [0, 0x3F800000, 0x40000000, 0x40400000]
    let z32n := sfm8ZVec 32 [0x3C3C3C3C, 0x3C3C3C3C,
                             0x40404040, 0x40404040]
    let z32m := sfm8ZVec 32 [0x3C3C3C3C, 0x3C3C3C3C,
                             0x42424242, 0x42424242]
    let r32 := sfm8Run 128 0 z32da z32n z32m
      (sfm8Instr .fp8ToFp32 (x 0) (x 1) (x 2))
    let scaled := sfm8Run 128 ((1 : UInt64) <<< 16)
      (sfm8ZVec 32 (List.replicate 4 0)) z32n z32m
      (sfm8Instr .fp8ToFp32 (x 0) (x 1) (x 2))
    r16.pc = 0x2004 ∧
    sfm8Lanes 16 (r16.sve.getZ (x 0)) 8 =
      [0x4400, 0x4500, 0x4600, 0x4700,
       0x4800, 0x4800, 0x4800, 0x4800] ∧
    sfm8Lanes 32 (r32.sve.getZ (x 0)) 4 =
      [0x41000000, 0x41C80000, 0x41900000, 0x424C0000] ∧
    sfm8Lanes 32 (scaled.sve.getZ (x 0)) 4 =
      [0x40800000, 0x41400000, 0x41000000, 0x41C00000] := by
  native_decide
