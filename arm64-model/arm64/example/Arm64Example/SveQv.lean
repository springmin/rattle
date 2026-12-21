-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1/SME2.1 quadword vector segment reductions:
    ADDQV/ANDQV/EORQV/ORQV, signed/unsigned SMAXQV/SMINQV/UMAXQV/UMINQV,
    and FADDQV/FMAXQV/FMINQV/FMAXNMQV/FMINNMQV. -/

def qvInstr (kind : SveQvKind) (bits pg : UInt32) (vd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveQv kind bits pg vd zn)))

def qvEncodingSamples : List (Instr × UInt32) :=
  [ (qvInstr .add 32 3 (x 5) (x 9), 0x04852D25)
  , (qvInstr .bitAnd 64 7 (x 1) (x 2), 0x04DE3C41)
  , (qvInstr .bitOr 16 0 (x 31) (x 30), 0x045C23DF)
  , (qvInstr .bitEor 8 5 (x 12) (x 13), 0x041D35AC)
  , (qvInstr .smax 32 2 (x 4) (x 8), 0x048C2904)
  , (qvInstr .umax 64 6 (x 20) (x 21), 0x04CD3AB4)
  , (qvInstr .smin 16 1 (x 19) (x 18), 0x044E2653)
  , (qvInstr .umin 8 4 (x 6) (x 7), 0x040F30E6)
  , (qvInstr .fadd 32 3 (x 5) (x 9), 0x6490AD25)
  , (qvInstr .fmaxnm 16 2 (x 10) (x 11), 0x6454A96A)
  , (qvInstr .fminnm 64 1 (x 14) (x 15), 0x64D5A5EE)
  , (qvInstr .fmax 32 7 (x 1) (x 2), 0x6496BC41)
  , (qvInstr .fmin 16 6 (x 31) (x 30), 0x6457BBDF)
  , (qvInstr .add 8 0 (x 0) (x 0), 0x04052000)
  , (qvInstr .add 16 0 (x 0) (x 0), 0x04452000)
  , (qvInstr .add 64 0 (x 0) (x 0), 0x04C52000)
  , (qvInstr .fadd 16 0 (x 0) (x 0), 0x6450A000)
  , (qvInstr .fadd 64 0 (x 0) (x 0), 0x64D0A000)
  ]

theorem sve_qv_encodings :
    qvEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    -- FP QV encodings require size != 00 and reject size 00 in both directions.
    decode? 0x6410A000 = none ∧
    decode? 0x6414A000 = none ∧
    decode? 0x6415A000 = none ∧
    decode? 0x6416A000 = none ∧
    decode? 0x6417A000 = none ∧
    encode (qvInstr .fadd 8 0 (x 0) (x 0)) = 0 ∧
    encode (qvInstr .fmax 8 0 (x 0) (x 0)) = 0 ∧
    encode (qvInstr .add 24 0 (x 0) (x 0)) = 0 ∧
    encode (qvInstr .add 32 8 (x 0) (x 0)) = 0 := by
  decide +kernel

def qvZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def qvPredBits (n : Nat) : PReg :=
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc => go fuel (i + 1) (acc.setBit i)
  go n 0 PReg.zero

def qvPredList (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def qvSve (vl : Nat) (z2 : ZReg) (p0 : PReg) : SveState :=
  { vl := vl
    z := fun i => if i.val == 2 then z2 else ZReg.zero
    p := fun i => if i.val == 0 then p0 else PReg.zero }

def qvRun (vl : Nat) (z2 : ZReg) (p0 : PReg)
    (kind : SveQvKind) (bits pg : UInt32) (vd zn : Reg) : State :=
  let s : State := { pc := 0x2000, sve := qvSve vl z2 p0 }
  match exec s (qvInstr kind bits pg vd zn) with
  | .running s' => s'
  | _ => {}

theorem sve_qv_add_exec_vl256 :
    let bytes : List UInt64 := (List.range 32).map (fun i => UInt64.ofNat (i + 1))
    let r := qvRun 256 (qvZ 8 bytes) (qvPredBits 32) .add 8 0 (x 3) (x 2)
    r.pc = 0x2004 ∧ r.sve.vl = 256 ∧
    (r.sve.getZ (x 3)).getLane 8 0 = 18 ∧
    (r.sve.getZ (x 3)).getLane 8 7 = 32 ∧
    (r.sve.getZ (x 3)).getLane 8 15 = 48 ∧
    (r.sve.getZ (x 3)).getLane 8 16 = 0 ∧
    r.fp.getV (x 3) =
      ({ lo := (r.sve.getZ (x 3)).getLane 64 0,
         hi := (r.sve.getZ (x 3)).getLane 64 1 } : VReg) := by
  native_decide

theorem sve_qv_add_predicate_segments :
    let bytes : List UInt64 := (List.range 32).map (fun i => UInt64.ofNat (i + 1))
    let p := qvPredList [0, 16, 1, 18]
    let r := qvRun 256 (qvZ 8 bytes) p .add 8 0 (x 3) (x 2)
    (r.sve.getZ (x 3)).getLane 8 0 = 18 ∧
    (r.sve.getZ (x 3)).getLane 8 1 = 2 ∧
    (r.sve.getZ (x 3)).getLane 8 2 = 19 ∧
    (r.sve.getZ (x 3)).getLane 8 3 = 0 := by
  native_decide

theorem sve_qv_identity_values_32 :
    let p := PReg.zero
    let rAdd := qvRun 128 ZReg.zero p .add 32 0 (x 3) (x 2)
    let rAnd := qvRun 128 ZReg.zero p .bitAnd 32 0 (x 3) (x 2)
    let rOr := qvRun 128 ZReg.zero p .bitOr 32 0 (x 3) (x 2)
    let rEor := qvRun 128 ZReg.zero p .bitEor 32 0 (x 3) (x 2)
    let rSmax := qvRun 128 ZReg.zero p .smax 32 0 (x 3) (x 2)
    let rSmin := qvRun 128 ZReg.zero p .smin 32 0 (x 3) (x 2)
    let rUmax := qvRun 128 ZReg.zero p .umax 32 0 (x 3) (x 2)
    let rUmin := qvRun 128 ZReg.zero p .umin 32 0 (x 3) (x 2)
    let rFadd := qvRun 128 ZReg.zero p .fadd 32 0 (x 3) (x 2)
    let rFmax := qvRun 128 ZReg.zero p .fmax 32 0 (x 3) (x 2)
    let rFmin := qvRun 128 ZReg.zero p .fmin 32 0 (x 3) (x 2)
    let rFmaxnm := qvRun 128 ZReg.zero p .fmaxnm 32 0 (x 3) (x 2)
    let rFminnm := qvRun 128 ZReg.zero p .fminnm 32 0 (x 3) (x 2)
    (rAdd.sve.getZ (x 3)).getLane 32 0 = 0 ∧
    (rAnd.sve.getZ (x 3)).getLane 32 0 = 0xFFFFFFFF ∧
    (rOr.sve.getZ (x 3)).getLane 32 0 = 0 ∧
    (rEor.sve.getZ (x 3)).getLane 32 0 = 0 ∧
    (rSmax.sve.getZ (x 3)).getLane 32 0 = 0x80000000 ∧
    (rSmin.sve.getZ (x 3)).getLane 32 0 = 0x7FFFFFFF ∧
    (rUmax.sve.getZ (x 3)).getLane 32 0 = 0 ∧
    (rUmin.sve.getZ (x 3)).getLane 32 0 = 0xFFFFFFFF ∧
    (rFadd.sve.getZ (x 3)).getLane 32 0 = 0 ∧
    (rFmax.sve.getZ (x 3)).getLane 32 0 = 0xFF800000 ∧
    (rFmin.sve.getZ (x 3)).getLane 32 0 = 0x7F800000 ∧
    (rFmaxnm.sve.getZ (x 3)).getLane 32 0 = 0x7FC00000 ∧
    (rFminnm.sve.getZ (x 3)).getLane 32 0 = 0x7FC00000 := by
  native_decide

theorem sve_qv_bitwise_vl256 :
    let vals : List UInt64 :=
      [0xF0F0F0F0, 0x0F0F0F0F, 0xFFFF0000, 0x12345678,
       0x0F0F0F0F, 0x00FF00FF, 0x0000FFFF, 0xFFFFFFFF]
    let z := qvZ 32 vals
    let p := qvPredBits 32
    let rAnd := qvRun 256 z p .bitAnd 32 0 (x 3) (x 2)
    let rOr := qvRun 256 z p .bitOr 32 0 (x 3) (x 2)
    let rEor := qvRun 256 z p .bitEor 32 0 (x 3) (x 2)
    (rAnd.sve.getZ (x 3)).getLane 32 0 = 0x00000000 ∧
    (rAnd.sve.getZ (x 3)).getLane 32 1 = 0x000F000F ∧
    (rAnd.sve.getZ (x 3)).getLane 32 2 = 0x00000000 ∧
    (rAnd.sve.getZ (x 3)).getLane 32 3 = 0x12345678 ∧
    (rOr.sve.getZ (x 3)).getLane 32 0 = 0xFFFFFFFF ∧
    (rOr.sve.getZ (x 3)).getLane 32 1 = 0x0FFF0FFF ∧
    (rOr.sve.getZ (x 3)).getLane 32 2 = 0xFFFFFFFF ∧
    (rOr.sve.getZ (x 3)).getLane 32 3 = 0xFFFFFFFF ∧
    (rEor.sve.getZ (x 3)).getLane 32 0 = 0xFFFFFFFF ∧
    (rEor.sve.getZ (x 3)).getLane 32 1 = 0x0FF00FF0 ∧
    (rEor.sve.getZ (x 3)).getLane 32 2 = 0xFFFFFFFF ∧
    (rEor.sve.getZ (x 3)).getLane 32 3 = 0xEDCBA987 := by
  native_decide

theorem sve_qv_minmax_vl256_8bit :
    let vals : List UInt64 :=
      [0x80, 0x7F, 0xFF, 0x00] ++ List.replicate 12 0 ++
      [0x01, 0xFE, 0xF0, 0x05] ++ List.replicate 12 0
    let z := qvZ 8 vals
    let p := qvPredList [0, 1, 2, 3, 16, 17, 18, 19]
    let rSmax := qvRun 256 z p .smax 8 0 (x 3) (x 2)
    let rSmin := qvRun 256 z p .smin 8 0 (x 3) (x 2)
    let rUmax := qvRun 256 z p .umax 8 0 (x 3) (x 2)
    let rUmin := qvRun 256 z p .umin 8 0 (x 3) (x 2)
    (rSmax.sve.getZ (x 3)).getLane 8 0 = 0x01 ∧
    (rSmax.sve.getZ (x 3)).getLane 8 1 = 0x7F ∧
    (rSmax.sve.getZ (x 3)).getLane 8 2 = 0xFF ∧
    (rSmax.sve.getZ (x 3)).getLane 8 3 = 0x05 ∧
    (rSmin.sve.getZ (x 3)).getLane 8 0 = 0x80 ∧
    (rSmin.sve.getZ (x 3)).getLane 8 1 = 0xFE ∧
    (rSmin.sve.getZ (x 3)).getLane 8 2 = 0xF0 ∧
    (rSmin.sve.getZ (x 3)).getLane 8 3 = 0x00 ∧
    (rUmax.sve.getZ (x 3)).getLane 8 0 = 0x80 ∧
    (rUmax.sve.getZ (x 3)).getLane 8 1 = 0xFE ∧
    (rUmax.sve.getZ (x 3)).getLane 8 2 = 0xFF ∧
    (rUmax.sve.getZ (x 3)).getLane 8 3 = 0x05 ∧
    (rUmin.sve.getZ (x 3)).getLane 8 0 = 0x01 ∧
    (rUmin.sve.getZ (x 3)).getLane 8 1 = 0x7F ∧
    (rUmin.sve.getZ (x 3)).getLane 8 2 = 0xF0 ∧
    (rUmin.sve.getZ (x 3)).getLane 8 3 = 0x00 := by
  native_decide

theorem sve_qv_minmax_vl256_16bit :
    let vals : List UInt64 :=
      [0x0001, 0x8000, 0, 0, 0, 0, 0, 0,
       0xFFFF, 0x7FFF, 0, 0, 0, 0, 0, 0]
    let z := qvZ 16 vals
    let p := qvPredList [0, 2, 16, 18]
    let rUmax := qvRun 256 z p .umax 16 0 (x 3) (x 2)
    (rUmax.sve.getZ (x 3)).getLane 16 0 = 0xFFFF ∧
    (rUmax.sve.getZ (x 3)).getLane 16 1 = 0x8000 := by
  native_decide

theorem sve_qv_minmax_vl512_64bit :
    let vals : List UInt64 :=
      [0xFFFFFFFFFFFFFFFE, 0x7FFFFFFFFFFFFFFF,
       0x8000000000000000, 0x0000000000000000,
       0xFFFFFFFFFFFFFFFF, 0x0000000000000005,
       0x0000000000000010, 0xFFFFFFFFFFFFFFF0]
    let z := qvZ 64 vals
    let p := qvPredBits 64
    let rSmax := qvRun 512 z p .smax 64 0 (x 3) (x 2)
    let rSmin := qvRun 512 z p .smin 64 0 (x 3) (x 2)
    let rUmax := qvRun 512 z p .umax 64 0 (x 3) (x 2)
    let rUmin := qvRun 512 z p .umin 64 0 (x 3) (x 2)
    (rSmax.sve.getZ (x 3)).getLane 64 0 = 0x0000000000000010 ∧
    (rSmax.sve.getZ (x 3)).getLane 64 1 = 0x7FFFFFFFFFFFFFFF ∧
    (rSmin.sve.getZ (x 3)).getLane 64 0 = 0x8000000000000000 ∧
    (rSmin.sve.getZ (x 3)).getLane 64 1 = 0xFFFFFFFFFFFFFFF0 ∧
    (rUmax.sve.getZ (x 3)).getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧
    (rUmax.sve.getZ (x 3)).getLane 64 1 = 0xFFFFFFFFFFFFFFF0 ∧
    (rUmin.sve.getZ (x 3)).getLane 64 0 = 0x0000000000000010 ∧
    (rUmin.sve.getZ (x 3)).getLane 64 1 = 0x0000000000000000 := by
  native_decide

theorem sve_qv_fadd_vl256_f32 :
    let vals : List UInt64 :=
      [0x3F800000, 0x40000000, 0x40400000, 0x40800000,
       0x41200000, 0x3F000000, 0xBF800000, 0x40000000]
    let r := qvRun 256 (qvZ 32 vals) (qvPredBits 32) .fadd 32 0 (x 3) (x 2)
    (r.sve.getZ (x 3)).getLane 32 0 = 0x41300000 ∧
    (r.sve.getZ (x 3)).getLane 32 1 = 0x40200000 ∧
    (r.sve.getZ (x 3)).getLane 32 2 = 0x40000000 ∧
    (r.sve.getZ (x 3)).getLane 32 3 = 0x40C00000 := by
  native_decide

theorem sve_qv_fadd_single_negative_zero_64 :
    let z := qvZ 64 [0x8000000000000000]
    let active := qvRun 128 z (qvPredBits 1) .fadd 64 0 (x 3) (x 2)
    let inactive := qvRun 128 z PReg.zero .fadd 64 0 (x 3) (x 2)
    (active.sve.getZ (x 3)).getLane 64 0 = 0x8000000000000000 ∧
    (inactive.sve.getZ (x 3)).getLane 64 0 = 0x0000000000000000 := by
  native_decide

theorem sve_qv_fp_minmax_nan_vl256 :
    let vals : List UInt64 :=
      [0x3F800000, 0x7FC00000, 0x40000000, 0xBF800000,
       0x7FC00000, 0x40000000, 0x40400000, 0x3F000000]
    let z := qvZ 32 vals
    let p := qvPredBits 32
    let rMax := qvRun 256 z p .fmax 32 0 (x 3) (x 2)
    let rMin := qvRun 256 z p .fmin 32 0 (x 3) (x 2)
    let rMaxnm := qvRun 256 z p .fmaxnm 32 0 (x 3) (x 2)
    let rMinnm := qvRun 256 z p .fminnm 32 0 (x 3) (x 2)
    (rMax.sve.getZ (x 3)).getLane 32 0 = 0x7FC00000 ∧
    (rMax.sve.getZ (x 3)).getLane 32 1 = 0x7FC00000 ∧
    (rMax.sve.getZ (x 3)).getLane 32 2 = 0x40400000 ∧
    (rMax.sve.getZ (x 3)).getLane 32 3 = 0x3F000000 ∧
    (rMin.sve.getZ (x 3)).getLane 32 0 = 0x7FC00000 ∧
    (rMin.sve.getZ (x 3)).getLane 32 1 = 0x7FC00000 ∧
    (rMin.sve.getZ (x 3)).getLane 32 2 = 0x40000000 ∧
    (rMin.sve.getZ (x 3)).getLane 32 3 = 0xBF800000 ∧
    (rMaxnm.sve.getZ (x 3)).getLane 32 0 = 0x3F800000 ∧
    (rMaxnm.sve.getZ (x 3)).getLane 32 1 = 0x40000000 ∧
    (rMaxnm.sve.getZ (x 3)).getLane 32 2 = 0x40400000 ∧
    (rMaxnm.sve.getZ (x 3)).getLane 32 3 = 0x3F000000 ∧
    (rMinnm.sve.getZ (x 3)).getLane 32 0 = 0x3F800000 ∧
    (rMinnm.sve.getZ (x 3)).getLane 32 1 = 0x40000000 ∧
    (rMinnm.sve.getZ (x 3)).getLane 32 2 = 0x40000000 ∧
    (rMinnm.sve.getZ (x 3)).getLane 32 3 = 0xBF800000 := by
  native_decide

theorem sve_qv_fminnm_vl256_f16 :
    let vals : List UInt64 :=
      [0x7E00, 0x3C00, 0x4000, 0x3800, 0xBC00, 0, 0, 0,
       0x3C00, 0x7E00, 0x4200, 0x3400, 0x4000, 0, 0, 0]
    let r := qvRun 256 (qvZ 16 vals) (qvPredBits 32) .fminnm 16 0 (x 3) (x 2)
    (r.sve.getZ (x 3)).getLane 16 0 = 0x3C00 ∧
    (r.sve.getZ (x 3)).getLane 16 1 = 0x3C00 ∧
    (r.sve.getZ (x 3)).getLane 16 2 = 0x4000 ∧
    (r.sve.getZ (x 3)).getLane 16 3 = 0x3400 ∧
    (r.sve.getZ (x 3)).getLane 16 4 = 0xBC00 := by
  native_decide

theorem sve_qv_fmin_vl128_f64 :
    let z := qvZ 64 [0x4000000000000000, 0x3FF0000000000000]
    let p := qvPredList [0, 8]
    let r := qvRun 128 z p .fmin 64 0 (x 3) (x 2)
    (r.sve.getZ (x 3)).getLane 64 0 = 0x4000000000000000 ∧
    (r.sve.getZ (x 3)).getLane 64 1 = 0x3FF0000000000000 := by
  native_decide

def qvSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_qv_access_checks :
    let op := .smeZtOp (.sveQv .add 8 0 (x 0) (x 2))
    accessTrapOfMisc? (qvSystemState false 0x03330000) op = none ∧
    accessTrapOfMisc? (qvSystemState true 0x03330000) op = none ∧
    accessTrapOfMisc? (qvSystemState false 0) op =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (qvSystemState true 0) op =
      some { kind := .sme .accessTrap, target := .el1 } := by
  native_decide
