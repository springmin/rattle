-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE unpredicated FRECPE/FRSQRTE for H/S/D vectors, encoding/decoding,
    FEAT_AFP/FPCR.AH and FEAT_RPRES behavior, variable VL and execution. -/

def sveFrecpInstr (kind : SveFrecpKind) (size : VecSize) (zd zn : Reg) : Instr :=
  .vFp (.misc (.sveFrecpx kind size 0 zd zn))

theorem sve_frecp_encodings :
    encode (sveFrecpInstr .frecpe .h8 (x 0) (x 1)) = 0x654E3020 ∧
    encode (sveFrecpInstr .frecpe .s4 (x 0) (x 1)) = 0x658E3020 ∧
    encode (sveFrecpInstr .frecpe .d2 (x 0) (x 1)) = 0x65CE3020 ∧
    encode (sveFrecpInstr .frsqrte .h8 (x 0) (x 1)) = 0x654F3020 ∧
    encode (sveFrecpInstr .frsqrte .s4 (x 0) (x 1)) = 0x658F3020 ∧
    encode (sveFrecpInstr .frsqrte .d2 (x 0) (x 1)) = 0x65CF3020 ∧
    encode (sveFrecpInstr .frecpe .d2 (x 5) (x 7)) = 0x65CE30E5 ∧
    encode (sveFrecpInstr .frsqrte .h8 (x 31) (x 30)) = 0x654F33DF ∧
    decode? 0x654E3020 = some (sveFrecpInstr .frecpe .h8 (x 0) (x 1)) ∧
    decode? 0x658E3020 = some (sveFrecpInstr .frecpe .s4 (x 0) (x 1)) ∧
    decode? 0x65CE3020 = some (sveFrecpInstr .frecpe .d2 (x 0) (x 1)) ∧
    decode? 0x654F3020 = some (sveFrecpInstr .frsqrte .h8 (x 0) (x 1)) ∧
    decode? 0x658F3020 = some (sveFrecpInstr .frsqrte .s4 (x 0) (x 1)) ∧
    decode? 0x65CF3020 = some (sveFrecpInstr .frsqrte .d2 (x 0) (x 1)) := by
  decide +kernel

theorem sve_frecp_invalid_size :
    decode? 0x650E3000 = none ∧
    decode? 0x650F3000 = none := by
  decide +kernel

def zFromLanes (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go (i : Nat) (xs : List UInt64) (acc : ZReg) : ZReg :=
    match xs with
    | [] => acc
    | v :: vs => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sveFrecpHCheck : Bool :=
  let srcRec := zFromLanes 16
    [0x3C00, 0x4000, 0x3800, 0x0400, 0x7C00, 0xFC00, 0x0000, 0x8000]
  let rRec := sveFrecpZ false 16 128 false true srcRec
  let srcRsqrt := zFromLanes 16
    [0x3C00, 0x4000, 0x3400, 0x7C00, 0xFC00, 0x0000, 0x8000, 0x3C00]
  let rRsqrt := sveFrecpZ true 16 128 false true srcRsqrt
  rRec.getLane 16 0 == 0x3BFC && rRec.getLane 16 1 == 0x37FC &&
  rRec.getLane 16 2 == 0x3FFC && rRec.getLane 16 3 == 0x73FC &&
  rRec.getLane 16 4 == 0 && rRec.getLane 16 5 == 0x8000 &&
  rRec.getLane 16 6 == 0x7C00 && rRec.getLane 16 7 == 0xFC00 &&
  rRsqrt.getLane 16 0 == 0x3BFC && rRsqrt.getLane 16 1 == 0x39A4 &&
  rRsqrt.getLane 16 2 == 0x3FFC && rRsqrt.getLane 16 3 == 0 &&
  rRsqrt.getLane 16 4 == 0x7E00 && rRsqrt.getLane 16 5 == 0x7C00 &&
  rRsqrt.getLane 16 6 == 0xFC00 && rRsqrt.getLane 16 7 == 0x3BFC

def sveFrecpSCheck : Bool :=
  let src := zFromLanes 32 [0x3F800000, 0x40000000, 0x40400000, 0xBF800000]
  let sRec := sveFrecpZ false 32 128 false true src
  let sRsqrt := sveFrecpZ true 32 128 false true src
  let aRec := sveFrecpZ false 32 128 true true src
  let aRsqrt := sveFrecpZ true 32 128 true true src
  let den := zFromLanes 32 [0x00000001, 0x807FFFFF, 0x00000000, 0x80000000]
  let dRec := sveFrecpZ false 32 128 true true den
  let dRsqrt := sveFrecpZ true 32 128 true true den
  -- Standard 8-bit estimates with FPCR.AH=0.
  sRec.getLane 32 0 == 0x3F7F8000 && sRec.getLane 32 1 == 0x3EFF8000 &&
  sRec.getLane 32 2 == 0x3EAA8000 && sRec.getLane 32 3 == 0xBF7F8000 &&
  sRsqrt.getLane 32 0 == 0x3F7F8000 &&
  sRsqrt.getLane 32 1 == 0x3F348000 &&
  sRsqrt.getLane 32 2 == 0x3F138000 &&
  sRsqrt.getLane 32 3 == 0x7FC00000 &&
  -- FPCR.AH=1 with FEAT_RPRES: 12-bit estimates.
  aRec.getLane 32 0 == 0x3F7FF000 && aRec.getLane 32 1 == 0x3EFFF000 &&
  aRec.getLane 32 2 == 0x3EAAA000 && aRec.getLane 32 3 == 0xBF7FF000 &&
  aRsqrt.getLane 32 0 == 0x3F7FF000 &&
  aRsqrt.getLane 32 1 == 0x3F34F800 &&
  aRsqrt.getLane 32 2 == 0x3F13C800 &&
  aRsqrt.getLane 32 3 == 0x7FC00000 &&
  -- AFP flushes denormals and negative zero paths.
  dRec.getLane 32 0 == 0x7F800000 && dRec.getLane 32 1 == 0xFF800000 &&
  dRec.getLane 32 2 == 0x7F800000 && dRec.getLane 32 3 == 0xFF800000 &&
  dRsqrt.getLane 32 0 == 0x7F800000 && dRsqrt.getLane 32 1 == 0xFF800000 &&
  dRsqrt.getLane 32 2 == 0x7F800000 && dRsqrt.getLane 32 3 == 0xFF800000

def sveFrecpDCheck : Bool :=
  let src := zFromLanes 64
    [0x3FF0000000000000, 0x0000000000000001]
  let aRec := sveFrecpZ false 64 128 true true src
  let aRsqrt := sveFrecpZ true 64 128 true true src
  aRec.getLane 64 0 == 0x3FEFF00000000000 &&
  aRec.getLane 64 1 == 0x7FF0000000000000 &&
  aRsqrt.getLane 64 0 == 0x3FEFF00000000000 &&
  aRsqrt.getLane 64 1 == 0x7FF0000000000000

def sveFrecpVl256Check : Bool :=
  let src := zFromLanes 32
    [0x3F800000, 0x40000000, 0x40400000, 0xBF800000,
     0x3F800000, 0x40000000, 0x40400000, 0xBF800000]
  let r := sveFrecpZ false 32 256 true true src
  let q := sveFrecpZ true 32 256 true true src
  r.getLane 32 4 == 0x3F7FF000 && r.getLane 32 7 == 0xBF7FF000 &&
  q.getLane 32 5 == 0x3F34F800 && q.getLane 32 7 == 0x7FC00000

theorem sve_frecp_semantics :
    sveFrecpHCheck = true ∧ sveFrecpSCheck = true ∧
    sveFrecpDCheck = true ∧ sveFrecpVl256Check = true := by
  native_decide

def sveFrecpExecSource : ZReg :=
  zFromLanes 32 [0x3F800000, 0x40000000, 0x40400000, 0xBF800000]

def sveFrecpExecRun (instr : Instr) (fpcr : UInt64 := fpcrAhBit)
    (featAfp featRpres : Bool := true) : ZReg :=
  let s0 : State :=
    { pc := 0x2000
      fp := { fpcr := fpcr }
      sve := { vl := 128, z := fun i =>
        if i = 1 then sveFrecpExecSource else ZReg.zero }
      featAfp := featAfp
      featRpres := featRpres }
  match exec s0 instr with
  | .running s' => s'.sve.getZ (x 4)
  | _ => ZReg.zero

def sveFrecpExecLane (instr : Instr) (lane : Nat) (fpcr : UInt64 := fpcrAhBit)
    (featAfp featRpres : Bool := true) : UInt64 :=
  (sveFrecpExecRun instr fpcr featAfp featRpres).getLane 32 lane

theorem sve_frecp_exec_and_gating :
    sveFrecpExecLane (sveFrecpInstr .frecpe .s4 (x 4) (x 1)) 0 = 0x3F7FF000 ∧
    sveFrecpExecLane (sveFrecpInstr .frsqrte .s4 (x 4) (x 1)) 1 = 0x3F34F800 ∧
    sveFrecpExecLane (sveFrecpInstr .frecpe .s4 (x 4) (x 1)) 0 0 =
      0x3F7F8000 ∧
    sveFrecpExecLane (sveFrecpInstr .frecpe .s4 (x 4) (x 1)) 0
      fpcrAhBit false true = 0x3F7F8000 ∧
    sveFrecpExecLane (sveFrecpInstr .frecpe .s4 (x 4) (x 1)) 0
      fpcrAhBit true false = 0x3F7F8000 := by
  native_decide
