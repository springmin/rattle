-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FDOT: FP16 2-way to FP32, FP8 2-way to FP16 and FP8 4-way to
    FP32, in vector and indexed forms: encodings, decode/encode round
    trips, indexed element selection, FP8 segment indexing, FPMR controls
    and invalid index/register rejection. -/

def sfdInstr (kind : SveFdotKind) (indexed : Bool) (index : UInt32)
    (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveFdot kind indexed index zda zn zm))))

def sfdEncodingSamples : List (Instr × UInt32) :=
  [ (sfdInstr .f16 false 0 (x 0) (x 1) (x 2), 0x64228020)
  , (sfdInstr .f16 true 2 (x 3) (x 4) (x 5), 0x64354083)
  , (sfdInstr .fp8ToFp16 false 0 (x 6) (x 7) (x 8), 0x642884E6)
  , (sfdInstr .fp8ToFp16 true 5 (x 9) (x 10) (x 5), 0x64354D49)
  , (sfdInstr .fp8ToFp32 false 0 (x 12) (x 13) (x 14), 0x646E85AC)
  , (sfdInstr .fp8ToFp32 true 3 (x 15) (x 16) (x 5), 0x647D460F)
  ]

theorem sve_fdot_encodings :
    sfdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sfdInstr .f16 true 3 (x 31) (x 30) (x 7))) =
      some (sfdInstr .f16 true 3 (x 31) (x 30) (x 7)) ∧
    decode? (encode (sfdInstr .fp8ToFp16 true 7 (x 31) (x 30) (x 7))) =
      some (sfdInstr .fp8ToFp16 true 7 (x 31) (x 30) (x 7)) ∧
    decode? (encode (sfdInstr .fp8ToFp32 true 3 (x 31) (x 30) (x 7))) =
      some (sfdInstr .fp8ToFp32 true 3 (x 31) (x 30) (x 7)) ∧
    encode (sfdInstr .f16 true 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sfdInstr .fp8ToFp16 true 8 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sfdInstr .fp8ToFp32 true 4 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sfdInstr .fp8ToFp16 true 0 (x 0) (x 1) (x 8)) = 0 := by
  decide +kernel

def sfdZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sfdLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def sfdRun (vl : Nat) (fpmr : UInt64) (zda zn zm : ZReg) (i : Instr) : State :=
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

def sfdZn16 : ZReg :=
  sfdZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
              0x3C00, 0x3C00, 0x4000, 0x4000]

def sfdZm16 : ZReg :=
  sfdZVec 16 [0x4000, 0x3C00, 0x3C00, 0x3800,
              0x4000, 0x4000, 0x4200, 0x3C00]

def sfdZda32 : ZReg :=
  sfdZVec 32 [0, 0x3F800000, 0x40000000, 0x40400000]

theorem sve_fdot_f16_semantics :
    let v := sfdRun 128 0 sfdZda32 sfdZn16 sfdZm16
      (sfdInstr .f16 false 0 (x 0) (x 1) (x 2))
    let ix := sfdRun 128 0 sfdZda32 sfdZn16 sfdZm16
      (sfdInstr .f16 true 2 (x 0) (x 1) (x 2))
    v.pc = 0x2004 ∧
    sfdLanes 32 (v.sve.getZ (x 0)) 4 =
      [0x40800000, 0x40C00000, 0x40C00000, 0x41300000] ∧
    sfdLanes 32 (ix.sve.getZ (x 0)) 4 =
      [0x40C00000, 0x41700000, 0x40C00000, 0x41300000] := by
  native_decide

def sfdZn8H : ZReg :=
  sfdZVec 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
              0x3C40, 0x423C, 0x4444, 0x4040]

def sfdZm8 : ZReg :=
  sfdZVec 16 [0x3C3C, 0x3C3C, 0x3C3C, 0x3C3C,
              0x3C3C, 0x4040, 0x3C3C, 0x3C3C]

def sfdZda16 : ZReg :=
  sfdZVec 16 [0, 0x3C00, 0, 0, 0, 0, 0, 0]

theorem sve_fdot_fp8_fp16_semantics :
    let v := sfdRun 128 0 sfdZda16 sfdZn8H sfdZm8
      (sfdInstr .fp8ToFp16 false 0 (x 0) (x 1) (x 2))
    let ix := sfdRun 128 0 (sfdZVec 16 (List.replicate 8 0)) sfdZn8H sfdZm8
      (sfdInstr .fp8ToFp16 true 5 (x 0) (x 1) (x 2))
    let scaled := sfdRun 128 ((1 : UInt64) <<< 16)
      (sfdZVec 16 (List.replicate 8 0)) sfdZn8H sfdZm8
      (sfdInstr .fp8ToFp16 false 0 (x 0) (x 1) (x 2))
    sfdLanes 16 (v.sve.getZ (x 0)) 8 =
      [0x4200, 0x4800, 0x4000, 0x4400,
       0x4200, 0x4800, 0x4800, 0x4400] ∧
    sfdLanes 16 (ix.sve.getZ (x 0)) 8 =
      [0x4600, 0x4B00, 0x4400, 0x4800,
       0x4600, 0x4800, 0x4C00, 0x4800] ∧
    sfdLanes 16 (scaled.sve.getZ (x 0)) 8 =
      [0x3E00, 0x4300, 0x3C00, 0x4000,
       0x3E00, 0x4400, 0x4400, 0x4000] := by
  native_decide

def sfdZn32 : ZReg :=
  sfdZVec 32 [0x4442403C, 0x3C3C3C3C, 0x40404040, 0x3C3C3C3C]

def sfdZm32 : ZReg :=
  sfdZVec 32 [0x3C3C3C3C, 0x40404040, 0x40404040, 0x3C3C3C3C]

theorem sve_fdot_fp8_fp32_semantics :
    let v := sfdRun 128 0 sfdZda32 sfdZn32 sfdZm32
      (sfdInstr .fp8ToFp32 false 0 (x 0) (x 1) (x 2))
    let ix := sfdRun 128 0 sfdZda32 sfdZn32 sfdZm32
      (sfdInstr .fp8ToFp32 true 1 (x 0) (x 1) (x 2))
    sfdLanes 32 (v.sve.getZ (x 0)) 4 =
      [0x41200000, 0x41100000, 0x41900000, 0x40E00000] ∧
    sfdLanes 32 (ix.sve.getZ (x 0)) 4 =
      [0x41A00000, 0x41100000, 0x41900000, 0x41300000] := by
  native_decide
