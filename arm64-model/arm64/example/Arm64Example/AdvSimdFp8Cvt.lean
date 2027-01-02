-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FEAT_FP8 conversions: F1CVTL/F1CVTL2/F2CVTL/F2CVTL2 and
    BF1CVTL/BF1CVTL2/BF2CVTL/BF2CVTL2 widening FP8 to FP16/BF16, plus
    FCVTN/FCVTN2 FP16-to-FP8 and FP32-to-FP8 narrowing with Q half
    selection, FPMR format/scale controls and upper-half preservation. -/

def vcwInstr (bf16 src2 upper : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vFp8CvtW bf16 src2 upper vd vn))))

def vcn16Instr (q : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vFp8Narrow16 q vd vn vm))))

def vcn32Instr (q : Bool) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vFp8Narrow32 q vd vn vm))))

def vcEncodingSamples : List (Instr × UInt32) :=
  [ (vcwInstr false false false (x 0) (x 1), 0x2E217820)
  , (vcwInstr false false true (x 2) (x 3), 0x6E217862)
  , (vcwInstr false true false (x 4) (x 5), 0x2E6178A4)
  , (vcwInstr false true true (x 6) (x 7), 0x6E6178E6)
  , (vcwInstr true false false (x 8) (x 9), 0x2EA17928)
  , (vcwInstr true true false (x 12) (x 13), 0x2EE179AC)
  , (vcwInstr true true true (x 10) (x 11), 0x6EE1796A)
  , (vcn16Instr false (x 12) (x 13) (x 14), 0x0E4EF5AC)
  , (vcn16Instr true (x 15) (x 16) (x 17), 0x4E51F60F)
  , (vcn32Instr false (x 18) (x 19) (x 20), 0x0E14F672)
  , (vcn32Instr true (x 21) (x 22) (x 23), 0x4E17F6D5)
  ]

theorem advsimd_fp8_cvt_encodings :
    vcEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (vcwInstr true true true (x 31) (x 30))) =
      some (vcwInstr true true true (x 31) (x 30)) ∧
    decode? (encode (vcn16Instr true (x 31) (x 30) (x 29))) =
      some (vcn16Instr true (x 31) (x 30) (x 29)) ∧
    decode? (encode (vcn32Instr true (x 31) (x 30) (x 29))) =
      some (vcn32Instr true (x 31) (x 30) (x 29)) := by
  decide +kernel

def vcZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def vcVR (bits : Nat) (vals : List UInt64) : VReg :=
  zregToVreg (vcZVec bits vals)

def vcLanes (bits : Nat) (v : VReg) (n : Nat) : List UInt64 :=
  let z := vregToZreg v
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def vcRun (fpmr : UInt64) (vd vn vm : VReg) (i : Instr) : State :=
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

def vcLoBytes : List UInt64 :=
  [0x3C, 0x40, 0x42, 0x44, 0x3C, 0x3C, 0x40, 0x40]

def vcHiBytes : List UInt64 :=
  [0x44, 0x42, 0x40, 0x3C, 0x44, 0x42, 0x40, 0x3C]

def vcVnBytes : VReg := vcVR 8 (vcLoBytes ++ vcHiBytes)

def vcZeroV : VReg := vcVR 8 (List.replicate 16 0)

theorem advsimd_fp8_cvt_widen_semantics :
    let f1 := vcRun 0 vcZeroV vcVnBytes vcZeroV
      (vcwInstr false false false (x 0) (x 1))
    let f1up := vcRun 0 vcZeroV vcVnBytes vcZeroV
      (vcwInstr false false true (x 0) (x 1))
    let f1s := vcRun ((1 : UInt64) <<< 16) vcZeroV vcVnBytes vcZeroV
      (vcwInstr false false false (x 0) (x 1))
    let v38 := vcVR 8 (List.replicate 16 0x38)
    let f2 := vcRun 8 vcZeroV v38 vcZeroV
      (vcwInstr false true false (x 0) (x 1))
    let f1e5 := vcRun 8 vcZeroV v38 vcZeroV
      (vcwInstr false false false (x 0) (x 1))
    let bf1 := vcRun 0 vcZeroV vcVnBytes vcZeroV
      (vcwInstr true false false (x 0) (x 1))
    f1.pc = 0x2004 ∧
    vcLanes 16 (f1.fp.getV (x 0)) 8 =
      [0x3C00, 0x4000, 0x4200, 0x4400,
       0x3C00, 0x3C00, 0x4000, 0x4000] ∧
    vcLanes 16 (f1up.fp.getV (x 0)) 8 =
      [0x4400, 0x4200, 0x4000, 0x3C00,
       0x4400, 0x4200, 0x4000, 0x3C00] ∧
    vcLanes 16 (f1s.fp.getV (x 0)) 8 =
      [0x3800, 0x3C00, 0x3E00, 0x4000,
       0x3800, 0x3800, 0x3C00, 0x3C00] ∧
    vcLanes 16 (f2.fp.getV (x 0)) 8 = List.replicate 8 0x3C00 ∧
    vcLanes 16 (f1e5.fp.getV (x 0)) 8 = List.replicate 8 0x3800 ∧
    vcLanes 16 (bf1.fp.getV (x 0)) 8 =
      [0x3F80, 0x4000, 0x4040, 0x4080,
       0x3F80, 0x3F80, 0x4000, 0x4000] := by
  native_decide

theorem advsimd_fp8_cvt_narrow_semantics :
    let vnH := vcVR 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                        0x4500, 0x4600, 0x4700, 0x4800]
    let vmH := vcVR 16 [0x3800, 0x3C00, 0x3E00, 0x4000,
                        0x3C00, 0x4000, 0x4200, 0x4400]
    let oldV := { lo := 0x1122334455667788, hi := 0xDEADBEEFCAFEBABE }
    let n0 := vcRun 0 oldV vnH vmH (vcn16Instr false (x 0) (x 1) (x 2))
    let n1 := vcRun 0 oldV vnH vmH (vcn16Instr true (x 0) (x 1) (x 2))
    let vnS := vcVR 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]
    let vmS := vcVR 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]
    let s0 := vcRun 0 oldV vnS vmS (vcn32Instr false (x 0) (x 1) (x 2))
    let s1 := vcRun 0 oldV vnS vmS (vcn32Instr true (x 0) (x 1) (x 2))
    vcLanes 8 (n0.fp.getV (x 0)) 8 =
      [0x3C, 0x40, 0x42, 0x44, 0x38, 0x3C, 0x3E, 0x40] ∧
    (n0.fp.getV (x 0)).hi = 0 ∧
    vcLanes 8 (n1.fp.getV (x 0)) 16 =
      [0x3C, 0x40, 0x42, 0x44, 0x45, 0x46, 0x47, 0x48,
       0x38, 0x3C, 0x3E, 0x40, 0x3C, 0x40, 0x42, 0x44] ∧
    (s0.fp.getV (x 0)).lo = 0x4442403C4442403C ∧
    (s0.fp.getV (x 0)).hi = 0 ∧
    (s1.fp.getV (x 0)).lo = 0x1122334455667788 ∧
    (s1.fp.getV (x 0)).hi = 0x4442403C4442403C := by
  native_decide
