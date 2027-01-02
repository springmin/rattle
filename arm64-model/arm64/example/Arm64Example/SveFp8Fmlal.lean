-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FEAT_FP8FMA FMLALB/FMLALT vector and indexed forms:
    encodings, decode/encode round trips, bottom/top byte selection from
    Zn and Zm, indexed byte selection per 128-bit segment, FPMR scaling
    propagation and invalid index/register rejection. -/

def sfmInstr (top indexed : Bool) (index : UInt32)
    (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveFp8Fmlal top indexed index zda zn zm))))

def sfmEncodingSamples : List (Instr × UInt32) :=
  [ (sfmInstr false false 0 (x 0) (x 1) (x 2), 0x64A28820)
  , (sfmInstr true false 0 (x 3) (x 4) (x 5), 0x64A59883)
  , (sfmInstr false true 10 (x 6) (x 7) (x 5), 0x643558E6)
  , (sfmInstr true true 15 (x 9) (x 10) (x 5), 0x64BD5D49)
  ]

theorem sve_fp8_fmlal_encodings :
    sfmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sfmInstr true false 0 (x 31) (x 30) (x 29))) =
      some (sfmInstr true false 0 (x 31) (x 30) (x 29)) ∧
    decode? (encode (sfmInstr true true 15 (x 31) (x 30) (x 7))) =
      some (sfmInstr true true 15 (x 31) (x 30) (x 7)) ∧
    encode (sfmInstr false true 16 (x 0) (x 1) (x 2)) = 0 ∧
    encode (sfmInstr false true 0 (x 0) (x 1) (x 8)) = 0 := by
  decide +kernel

def sfmZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sfmLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def sfmRun (vl : Nat) (fpmr : UInt64) (zda zn zm : ZReg) (i : Instr) : State :=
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

def sfmZn : ZReg :=
  sfmZVec 16 [0x403C, 0x4442, 0x3C3C, 0x4040,
              0x3C40, 0x423C, 0x4444, 0x4040]

def sfmZdaB : ZReg :=
  sfmZVec 16 [0, 0x3C00, 0, 0, 0, 0, 0, 0]

def sfmZero : ZReg := sfmZVec 16 (List.replicate 8 0)

theorem sve_fp8_fmlal_semantics :
    let vb := sfmRun 128 0 sfmZdaB sfmZn sfmZn
      (sfmInstr false false 0 (x 0) (x 1) (x 2))
    let vt := sfmRun 128 0 sfmZero sfmZn sfmZn
      (sfmInstr true false 0 (x 0) (x 1) (x 2))
    let ib := sfmRun 128 0 sfmZero sfmZn sfmZn
      (sfmInstr false true 10 (x 0) (x 1) (x 2))
    let it := sfmRun 128 0 sfmZero sfmZn sfmZn
      (sfmInstr true true 11 (x 0) (x 1) (x 2))
    let sc := sfmRun 128 ((1 : UInt64) <<< 16) sfmZero sfmZn sfmZn
      (sfmInstr false false 0 (x 0) (x 1) (x 2))
    vb.pc = 0x2004 ∧
    sfmLanes 16 (vb.sve.getZ (x 0)) 8 =
      [0x3C00, 0x4900, 0x3C00, 0x4400,
       0x4400, 0x3C00, 0x4C00, 0x4400] ∧
    sfmLanes 16 (vt.sve.getZ (x 0)) 8 =
      [0x4400, 0x4C00, 0x3C00, 0x4400,
       0x3C00, 0x4880, 0x4C00, 0x4400] ∧
    sfmLanes 16 (ib.sve.getZ (x 0)) 8 =
      [0x3C00, 0x4200, 0x3C00, 0x4000,
       0x4000, 0x3C00, 0x4400, 0x4000] ∧
    sfmLanes 16 (it.sve.getZ (x 0)) 8 =
      [0x4600, 0x4A00, 0x4200, 0x4600,
       0x4200, 0x4880, 0x4A00, 0x4600] ∧
    sfmLanes 16 (sc.sve.getZ (x 0)) 8 =
      [0x3800, 0x4480, 0x3800, 0x4000,
       0x4000, 0x3800, 0x4800, 0x4000] := by
  native_decide
