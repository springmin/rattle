-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Strict single-rounding fused FMA across scalar, AdvSIMD and widening paths. -/

def fmaDState : State :=
  let fp := ((({} : FpState).setD (x 1) 0x3FF0000000000001).setD (x 2) 0x3FEFFFFFFFFFFFFE)
  let fp := fp.setD (x 3) 0xBFF0000000000000
  let fp := fp.setD (x 4) 0x3FF0000000000000
  { fp := fp }

def fmaSState : State :=
  let fp := ((({} : FpState).setS (x 1) 0x3F800001).setS (x 2) 0x3F7FFFFE)
  let fp := fp.setS (x 3) 0xBF800000
  let fp := fp.setS (x 4) 0x3F800000
  { fp := fp }

def vRep32 (w : UInt32) : VReg :=
  let x := w.toUInt64
  let p := x ||| (x <<< 32)
  { lo := p, hi := p }

def vRep64 (d : UInt64) : VReg := { lo := d, hi := d }

def fmaVecState : State :=
  let fp := ({} : FpState).setV (x 0) (vRep32 0xBF800000)
  let fp := fp.setV (x 1) (vRep32 0x3F800001)
  let fp := fp.setV (x 2) (vRep32 0x3F7FFFFE)
  let fp := fp.setV (x 3) (vRep32 0x3F800000)
  let fp := fp.setV (x 4) (vRep64 0xBFF0000000000000)
  let fp := fp.setV (x 5) (vRep64 0x3FF0000000000001)
  let fp := fp.setV (x 6) (vRep64 0x3FEFFFFFFFFFFFFE)
  let fp := fp.setV (x 7) (vRep64 0x3FF0000000000000)
  { fp := fp }

theorem scalar_double_fma_variants_fused :
    let a := match exec fmaDState (.fmadd (x 0) (x 1) (x 2) (x 3)) with
      | .running s => s | _ => {}
    let b := match exec fmaDState (.fmsub (x 0) (x 1) (x 2) (x 4)) with
      | .running s => s | _ => {}
    let c := match exec fmaDState (.fnmadd (x 0) (x 1) (x 2) (x 3)) with
      | .running s => s | _ => {}
    let d := match exec fmaDState (.fnmsub (x 0) (x 1) (x 2) (x 4)) with
      | .running s => s | _ => {}
    a.fp.getD (x 0) = 0xB970000000000000 ∧
    b.fp.getD (x 0) = 0x3970000000000000 ∧
    c.fp.getD (x 0) = 0x3970000000000000 ∧
    d.fp.getD (x 0) = 0xB970000000000000 := by
  native_decide

theorem scalar_single_fma_variants_fused :
    let a := match exec fmaSState (.fmaddS (x 0) (x 1) (x 2) (x 3)) with
      | .running s => s | _ => {}
    let b := match exec fmaSState (.fmsubS (x 0) (x 1) (x 2) (x 4)) with
      | .running s => s | _ => {}
    let c := match exec fmaSState (.fnmaddS (x 0) (x 1) (x 2) (x 3)) with
      | .running s => s | _ => {}
    let d := match exec fmaSState (.fnmsubS (x 0) (x 1) (x 2) (x 4)) with
      | .running s => s | _ => {}
    a.fp.getS (x 0) = 0xA8800000 ∧
    b.fp.getS (x 0) = 0x28800000 ∧
    c.fp.getS (x 0) = 0x28800000 ∧
    d.fp.getS (x 0) = 0xA8800000 := by
  native_decide

theorem neon_vector_fma_fused :
    let a := match exec fmaVecState (.vFp (.mla .s4 false (x 0) (x 1) (x 2))) with
      | .running s => s | _ => {}
    let b := match exec fmaVecState (.vFp (.mla .s4 true (x 3) (x 1) (x 2))) with
      | .running s => s | _ => {}
    let c := match exec fmaVecState (.vFp (.mla .d2 false (x 4) (x 5) (x 6))) with
      | .running s => s | _ => {}
    let d := match exec fmaVecState (.vFp (.mla .d2 true (x 7) (x 5) (x 6))) with
      | .running s => s | _ => {}
    (a.fp.getV (x 0)).lo = 0xA8800000A8800000 ∧
    (a.fp.getV (x 0)).hi = 0xA8800000A8800000 ∧
    (b.fp.getV (x 3)).lo = 0x2880000028800000 ∧
    (b.fp.getV (x 3)).hi = 0x2880000028800000 ∧
    (c.fp.getV (x 4)).lo = 0xB970000000000000 ∧
    (c.fp.getV (x 4)).hi = 0xB970000000000000 ∧
    (d.fp.getV (x 7)).lo = 0x3970000000000000 ∧
    (d.fp.getV (x 7)).hi = 0x3970000000000000 := by
  native_decide

def f16PlusZ : ZReg := ⟨fun i => if i.val = 0 || i.val = 1 then 0x3C013C013C013C01 else 0⟩
def f16MinusZ : ZReg := ⟨fun i => if i.val = 0 || i.val = 1 then 0x3BFE3BFE3BFE3BFE else 0⟩
def bfPlusZ : ZReg := ⟨fun i => if i.val = 0 || i.val = 1 then 0x3F813F813F813F81 else 0⟩
def bfMinusZ : ZReg := ⟨fun i => if i.val = 0 || i.val = 1 then 0x3F7E3F7E3F7E3F7E else 0⟩
def acc32NegOneZ : ZReg :=
  ⟨fun i => if i.val = 0 || i.val = 1 then 0xBF800000BF800000 else 0⟩
def acc32OneZ : ZReg :=
  ⟨fun i => if i.val = 0 || i.val = 1 then 0x3F8000003F800000 else 0⟩

theorem widening_fma_fms_fused :
    let a := sveFpWideningFmaZ false false 128 acc32NegOneZ f16PlusZ f16MinusZ
    let b := sveFpWideningFmsZ false false 128 acc32OneZ f16PlusZ f16MinusZ
    let c := sveFpWideningFmaZ true false 128 acc32NegOneZ bfPlusZ bfMinusZ
    let d := sveFpWideningFmsZ true false 128 acc32OneZ bfPlusZ bfMinusZ
    a.getLane 32 0 = 0xB5800000 ∧ a.getLane 32 3 = 0xB5800000 ∧
    b.getLane 32 0 = 0x35800000 ∧ b.getLane 32 3 = 0x35800000 ∧
    c.getLane 32 0 = 0xB8800000 ∧ c.getLane 32 3 = 0xB8800000 ∧
    d.getLane 32 0 = 0x38800000 ∧ d.getLane 32 3 = 0x38800000 := by
  native_decide
