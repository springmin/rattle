-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FEAT_FAMINMAX FAMAX/FAMIN absolute max/min instructions for H/S/D
    vector lanes, NaN canonicalization and encode/decode round trips. -/

theorem famax_famin_encodings :
    encode (.vFp (.famaxMin true .h8 (x 0) (x 1) (x 2))) = 0x4EC21C20 ∧
    encode (.vFp (.famaxMin false .h4 (x 0) (x 1) (x 2))) = 0x2EC21C20 ∧
    encode (.vFp (.famaxMin true .s4 (x 0) (x 1) (x 2))) = 0x4EA2DC20 ∧
    encode (.vFp (.famaxMin false .s2 (x 0) (x 1) (x 2))) = 0x2EA2DC20 ∧
    encode (.vFp (.famaxMin true .d2 (x 0) (x 1) (x 2))) = 0x4EE2DC20 ∧
    encode (.vFp (.famaxMin false .d2 (x 0) (x 1) (x 2))) = 0x6EE2DC20 ∧
    decode? 0x4EC21C20 = some (.vFp (.famaxMin true .h8 (x 0) (x 1) (x 2))) ∧
    decode? 0x2EC21C20 = some (.vFp (.famaxMin false .h4 (x 0) (x 1) (x 2))) ∧
    decode? 0x4EA2DC20 = some (.vFp (.famaxMin true .s4 (x 0) (x 1) (x 2))) ∧
    decode? 0x2EA2DC20 = some (.vFp (.famaxMin false .s2 (x 0) (x 1) (x 2))) ∧
    decode? 0x4EE2DC20 = some (.vFp (.famaxMin true .d2 (x 0) (x 1) (x 2))) ∧
    decode? 0x6EE2DC20 = some (.vFp (.famaxMin false .d2 (x 0) (x 1) (x 2))) := by
  decide +kernel

def vfpRun (instr : Instr) (v1 v2 : VReg) : VReg :=
  let fp0 : FpState :=
    ((({} : FpState).setV (x 1) v1).setV (x 2) v2)
  let s : State :=
    { pc := 0x2000
      mem := Memory.zero.write32 0x2000 (encode instr)
      fp := fp0 }
  match step s with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def famaxS1 : VReg := { lo := 0xC04000003F800000, hi := 0x3F8000003F800000 }
def famaxS2 : VReg := { lo := 0x40800000C0000000, hi := 0x3F8000003F800000 }
def famaxD1 : VReg := { lo := 0x3FF0000000000000, hi := 0xBFF0000000000000 }
def famaxD2 : VReg := { lo := 0xC000000000000000, hi := 0x4000000000000000 }
def famaxH1 : VReg := { lo := 0x0000C20000003C00, hi := 0 }
def famaxH2 : VReg := { lo := 0x000044000000C000, hi := 0 }

theorem famax_famin_vector_execution :
    let sMax := vfpRun (.vFp (.famaxMin true .s4 (x 0) (x 1) (x 2))) famaxS1 famaxS2
    let sMin := vfpRun (.vFp (.famaxMin false .s4 (x 0) (x 1) (x 2))) famaxS1 famaxS2
    let dMax := vfpRun (.vFp (.famaxMin true .d2 (x 0) (x 1) (x 2))) famaxD1 famaxD2
    let dMin := vfpRun (.vFp (.famaxMin false .d2 (x 0) (x 1) (x 2))) famaxD1 famaxD2
    let hMax := vfpRun (.vFp (.famaxMin true .h8 (x 0) (x 1) (x 2))) famaxH1 famaxH2
    let hMin := vfpRun (.vFp (.famaxMin false .h8 (x 0) (x 1) (x 2))) famaxH1 famaxH2
    sMax.lo = 0x4080000040000000 ∧ sMax.hi = 0x3F8000003F800000 ∧
    sMin.lo = 0x404000003F800000 ∧ sMin.hi = 0x3F8000003F800000 ∧
    dMax.lo = 0x4000000000000000 ∧ dMax.hi = 0x4000000000000000 ∧
    dMin.lo = 0x3FF0000000000000 ∧ dMin.hi = 0x3FF0000000000000 ∧
    hMax.lo = 0x0000440000004000 ∧
    hMin.lo = 0x0000420000003C00 := by
  native_decide

theorem famax_famin_nan_canonical :
    vecFamaxMinLane .s4 true 0x7F800001 0x3F800000 = 0x7FC00000 ∧
    vecFamaxMinLane .s4 false 0x3F800000 0x7FC00001 = 0x7FC00000 ∧
    vecFamaxMinLane .h8 true 0x7C01 0x3C00 = 0x7E00 ∧
    vecFamaxMinLane .d2 true 0x7FF0000000000001 0x3FF0000000000000 =
      0x7FF8000000000000 := by
  decide +kernel
