-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! User-mode / pure State SMCR_EL1.LEN and FA64 semantics: streaming VL
    selection in exec/step, FA64 gating of full-A64/NEON instructions in
    streaming mode, scalar instructions remaining allowed, and runner VL
    initialization. -/

def usmState (sm fa : Bool) (len : UInt64) (baseVl : Nat) : State :=
  { pc := 0
    sve := { vl := baseVl }
    sme := { sm := sm, zaActive := false }
    smcrEl1 := smcrEzt0Bit ||| (if fa then smcrFa64Bit else 0) ||| (len &&& 0xF) }

def usmRunExec (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def usmFaults (o : Outcome) : Bool :=
  match o with
  | .fault _ => true
  | _ => false

theorem user_smcr_defaults_and_runner_init :
    smcrLenMask = 0xF ∧
    smcrEzt0Bit = 0x40000000 ∧
    smcrFa64Bit = 0x80000000 ∧
    ({} : State).smcrEl1 = 0xC000000F ∧
    ({} : State).isFullA64Enabled = true ∧
    (usmState false true 0 512).smcrEl1 = 0xC0000000 ∧
    userSmcrEl1ForVl 128 = 0xC0000000 ∧
    userSmcrEl1ForVl 256 = 0xC0000001 ∧
    userSmcrEl1ForVl 512 = 0xC0000003 ∧
    userSmcrEl1ForVl 2048 = 0xC000000F ∧
    userSmcrEl1ForVl 64 = 0xC0000000 ∧
    (({} : State).writeSvcr 3).smcrEl1 = 0xC000000F := by
  decide +kernel

theorem state_effective_streaming_vl_matrix :
    (usmState true true 0 512).effectiveStreamingVl = 128 ∧
    (usmState true true 1 512).effectiveStreamingVl = 256 ∧
    (usmState true true 3 512).effectiveStreamingVl = 512 ∧
    (usmState true true 0xF 512).effectiveStreamingVl = 512 ∧
    (usmState true true 3 256).effectiveStreamingVl = 256 ∧
    (usmState true true 0 128).effectiveStreamingVl = 128 ∧
    (usmState true true 0x3 512).effectiveStreamingVl = 512 := by
  decide +kernel

theorem exec_streaming_vl_and_fa64_matrix :
    let len0 := usmRunExec (usmState true false 0 512)
      (.vFp (.misc (.sveRdvl (x 5) 1)))
    let len1 := usmRunExec (usmState true false 1 512)
      (.vFp (.misc (.sveRdvl (x 5) 1)))
    let len3 := usmRunExec (usmState true false 3 512)
      (.vFp (.misc (.sveRdvl (x 5) 1)))
    let ns := usmRunExec (usmState false false 0 512)
      (.vFp (.misc (.sveRdvl (x 5) 1)))
    let faultsOff := usmFaults (exec (usmState true false 0 128)
      (.vadd16b (x 0) (x 1) (x 2)))
    let okOn := usmRunExec (usmState true true 0 128)
      (.vadd16b (x 0) (x 1) (x 2))
    let okNs := usmRunExec (usmState false false 0 128)
      (.vadd16b (x 0) (x 1) (x 2))
    let scalar := usmRunExec (usmState true false 0 512) (.movz (x 3) 5 0)
    len0.getReg (x 5) = 16 ∧ len0.sve.vl = 512 ∧ len0.pc = 4 ∧
    len1.getReg (x 5) = 32 ∧ len1.sve.vl = 512 ∧
    len3.getReg (x 5) = 64 ∧ len3.sve.vl = 512 ∧
    ns.getReg (x 5) = 64 ∧ ns.sve.vl = 512 ∧
    faultsOff = true ∧
    okOn.pc = 4 ∧ okNs.pc = 4 ∧
    scalar.getReg (x 3) = 5 ∧ scalar.pc = 4 ∧ scalar.sve.vl = 512 := by
  native_decide

theorem step_streaming_vl_and_fa64_fault :
    let rdvlMem := Memory.zero.write32 0
      (encode (.vFp (.misc (.sveRdvl (x 5) 1))))
    let vaddMem := Memory.zero.write32 0
      (encode (.vadd16b (x 0) (x 1) (x 2)))
    let stepRdvl := match step { (usmState true false 0 512) with mem := rdvlMem } with
      | .running s => s
      | _ => {}
    let stepVaddOff := step { (usmState true false 0 128) with mem := vaddMem }
    let stepVaddOn := match step { (usmState true true 0 128) with mem := vaddMem } with
      | .running s => s
      | _ => {}
    stepRdvl.getReg (x 5) = 16 ∧ stepRdvl.sve.vl = 512 ∧ stepRdvl.pc = 4 ∧
    usmFaults stepVaddOff = true ∧
    stepVaddOn.pc = 4 := by
  native_decide
