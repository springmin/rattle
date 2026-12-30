-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FCMPE/FCCMP/FCCMPE scalar floating-point compares and conditional
    compares, including zero-compare forms, S/D encodings, condition-true
    vs condition-false flag selection, and FPSR.IOC on signaling NaNs. -/

theorem fcmp_fccmp_encodings :
    encode (.vFp (.fcmpE false false (x 1) (x 2))) = 0x1E222030 ∧
    encode (.vFp (.fcmpE false true (x 1) (x 0))) = 0x1E202038 ∧
    encode (.vFp (.fcmpE true false (x 1) (x 2))) = 0x1E622030 ∧
    encode (.vFp (.fcmpE true true (x 1) (x 0))) = 0x1E602038 ∧
    encode (.fcmpS (x 1) (x 2)) = 0x1E222020 ∧
    encode (.vFp (.fccmp true false (x 1) (x 2) 10 .eq)) = 0x1E62042A ∧
    encode (.vFp (.fccmp false true (x 1) (x 2) 5 .hi)) = 0x1E228435 ∧
    decode? 0x1E222030 = some (.vFp (.fcmpE false false (x 1) (x 2))) ∧
    decode? 0x1E202038 = some (.vFp (.fcmpE false true (x 1) (x 0))) ∧
    decode? 0x1E622030 = some (.vFp (.fcmpE true false (x 1) (x 2))) ∧
    decode? 0x1E602038 = some (.vFp (.fcmpE true true (x 1) (x 0))) ∧
    decode? 0x1E222020 = some (.fcmpS (x 1) (x 2)) ∧
    decode? 0x1E622020 = some (.fcmp (x 1) (x 2)) ∧
    decode? 0x1E62042A = some (.vFp (.fccmp true false (x 1) (x 2) 10 .eq)) ∧
    decode? 0x1E228435 = some (.vFp (.fccmp false true (x 1) (x 2) 5 .hi)) := by
  decide +kernel

def fpCmpState (i : Instr) (v1 v2 : UInt64) (flags : Flags := {})
    (fpsr : UInt32 := 0) : State :=
  let v0 : FpState := {}
  let v := (v0.setD (x 1) v1).setD (x 2) v2
  { pc := 0x1000
    mem := (Memory.zero.write32 0x1000 (encode i))
    flags := flags
    fp := { v with fpsr := fpsr } }

def runFpCmp (i : Instr) (v1 v2 : UInt64) (flags : Flags := {})
    (fpsr : UInt32 := 0) : State :=
  let st := fpCmpState i v1 v2 flags fpsr
  match step st with
  | .running s' => s'
  | _ => {}

def oneD : UInt64 := 0x3FF0000000000000
def twoD : UInt64 := 0x4000000000000000
def qnanD : UInt64 := 0x7FF8000000000000
def oneS : UInt32 := 0x3F800000
def twoS : UInt32 := 0x40000000
def qnanS : UInt32 := 0x7FC00000

theorem fcmpe_compare_flags_and_fpsr :
    let leD := runFpCmp (.vFp (.fcmpE true false (x 1) (x 2))) oneD twoD
    let eqS := runFpCmp (.vFp (.fcmpE false false (x 1) (x 2)))
      oneS.toUInt64 oneS.toUInt64
    let zeroS := runFpCmp (.vFp (.fcmpE false true (x 1) (x 0)))
      oneS.toUInt64 twoS.toUInt64
    let nanD := runFpCmp (.vFp (.fcmpE true false (x 1) (x 2))) qnanD twoD
    let nanS := runFpCmp (.vFp (.fcmpE false false (x 1) (x 2)))
      qnanS.toUInt64 twoS.toUInt64
    let fcmpNan := runFpCmp (.fcmp (x 1) (x 2)) qnanD twoD
    leD.flags.n = true ∧ leD.flags.z = false ∧
    leD.flags.c = false ∧ leD.flags.v = false ∧ leD.fp.fpsr = 0 ∧
    eqS.flags.n = false ∧ eqS.flags.z = true ∧
    eqS.flags.c = true ∧ eqS.flags.v = false ∧
    zeroS.flags.n = false ∧ zeroS.flags.z = false ∧
    zeroS.flags.c = true ∧ zeroS.flags.v = false ∧
    nanD.flags.n = false ∧ nanD.flags.z = false ∧
    nanD.flags.c = true ∧ nanD.flags.v = true ∧
    nanD.fp.fpsr = 1 ∧
    nanS.flags.c = true ∧ nanS.flags.v = true ∧ nanS.fp.fpsr = 1 ∧
    fcmpNan.flags.c = true ∧ fcmpNan.flags.v = true := by
  native_decide

theorem fccmp_conditional_compare :
    let zTrue : Flags := { z := true }
    let zFalse : Flags := { z := false }
    let condTrue := runFpCmp
      (.vFp (.fccmp true false (x 1) (x 2) 0xA .eq))
      oneD twoD (flags := zTrue)
    let condFalse := runFpCmp
      (.vFp (.fccmp true false (x 1) (x 2) 0xA .eq))
      oneD twoD (flags := zFalse)
    let sigNan := runFpCmp
      (.vFp (.fccmp true true (x 1) (x 2) 0 .eq))
      qnanD twoD (flags := zTrue)
    let nonSigNan := runFpCmp
      (.vFp (.fccmp true false (x 1) (x 2) 0 .eq))
      qnanD twoD (flags := zTrue)
    condTrue.flags.n = true ∧ condTrue.flags.z = false ∧
    condTrue.flags.c = false ∧ condTrue.flags.v = false ∧
    condTrue.fp.fpsr = 0 ∧
    condFalse.flags.n = true ∧ condFalse.flags.z = false ∧
    condFalse.flags.c = true ∧ condFalse.flags.v = false ∧
    sigNan.flags.v = true ∧ sigNan.fp.fpsr = 1 ∧
    nonSigNan.flags.v = true ∧ nonSigNan.fp.fpsr = 0 := by
  native_decide
