-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LSFE atomic floating-point instructions LDFADD/LDFMAX/LDFMAXNM/
    LDFMIN/LDFMINNM, STFADD/STFMAX/STFMAXNM/STFMIN/STFMINNM and the BF16
    LDBF*/STBF* variants: encodings, decode/encode round trips, load-return
    and store-only behavior, H/S/D/BF16 arithmetic and min/max/minmax
    semantics, and invalid field rejection. -/

def afpInstr (isStore : Bool) (op : FpAtomicOp) (bits : UInt32)
    (acquire release : Bool) (rs rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.atomicFp isStore op bits acquire release
    rs rt rn))))

def afpEncodingSamples : List (Instr × UInt32) :=
  [ (afpInstr false .fadd 16 false false (x 1) (x 0) (x 2), 0x7C210040)
  , (afpInstr false .fadd 32 false false (x 4) (x 3) (x 5), 0xBC2400A3)
  , (afpInstr false .fadd 64 true true (x 7) (x 6) (x 8), 0xFCE70106)
  , (afpInstr false .fmax 16 false true (x 1) (x 0) (x 2), 0x7C614040)
  , (afpInstr false .fmaxnm 32 true false (x 4) (x 3) (x 5), 0xBCA460A3)
  , (afpInstr false .fmin 16 false false (x 1) (x 0) (x 2), 0x7C215040)
  , (afpInstr false .fminnm 64 true true (x 7) (x 6) (x 8), 0xFCE77106)
  , (afpInstr true .fadd 16 false false (x 0) (x 31) (x 2), 0x7C20805F)
  , (afpInstr true .fadd 32 false true (x 3) (x 31) (x 5), 0xBC6380BF)
  , (afpInstr true .fmax 16 false false (x 1) (x 31) (x 2), 0x7C21C05F)
  , (afpInstr true .fmaxnm 32 false true (x 3) (x 31) (x 5), 0xBC63E0BF)
  , (afpInstr true .fmin 16 false false (x 1) (x 31) (x 2), 0x7C21D05F)
  , (afpInstr true .fminnm 64 false false (x 2) (x 31) (x 6), 0xFC22F0DF)
  , (afpInstr false .bfadd 16 false false (x 1) (x 0) (x 2), 0x3C210040)
  , (afpInstr false .bfadd 16 true true (x 1) (x 0) (x 2), 0x3CE10040)
  , (afpInstr false .bfmax 16 false false (x 1) (x 0) (x 2), 0x3C214040)
  , (afpInstr false .bfmaxnm 16 false false (x 1) (x 0) (x 2), 0x3C216040)
  , (afpInstr false .bfmin 16 false false (x 1) (x 0) (x 2), 0x3C215040)
  , (afpInstr false .bfminnm 16 false false (x 1) (x 0) (x 2), 0x3C217040)
  , (afpInstr true .bfadd 16 false false (x 1) (x 31) (x 2), 0x3C21805F)
  , (afpInstr true .bfmax 16 false false (x 1) (x 31) (x 2), 0x3C21C05F)
  , (afpInstr true .bfmaxnm 16 false true (x 1) (x 31) (x 2), 0x3C61E05F)
  , (afpInstr true .bfmin 16 false false (x 1) (x 31) (x 2), 0x3C21D05F)
  , (afpInstr true .bfminnm 16 false false (x 1) (x 31) (x 2), 0x3C21F05F)
  ]

theorem fp_atomic_encodings :
    afpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (afpInstr false .fadd 16 true false (x 31) (x 30) (x 29))) =
      some (afpInstr false .fadd 16 true false (x 31) (x 30) (x 29)) ∧
    decode? (encode (afpInstr false .bfminnm 16 false true (x 31) (x 30) (x 29))) =
      some (afpInstr false .bfminnm 16 false true (x 31) (x 30) (x 29)) ∧
    encode (afpInstr true .fadd 16 true false (x 0) (x 31) (x 2)) = 0 ∧
    encode (afpInstr true .fadd 16 false false (x 0) (x 0) (x 2)) = 0 ∧
    encode (afpInstr false .bfadd 32 false false (x 1) (x 0) (x 2)) = 0 ∧
    encode (afpInstr false .fadd 8 false false (x 1) (x 0) (x 2)) = 0 := by
  decide +kernel

def afpRun (mem : Memory) (fp : FpState) (i : Instr) : State :=
  let mem0 := Memory.write32 mem 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, mem := mem0, fp := fp }
  let s0 := s0.setReg (x 2) 0x4000
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem fp_atomic_fp_semantics :
    let lh := afpRun (Memory.zero.write32 0x4000 0x3C00)
      (({} : FpState).setH (x 1) 0x4000)
      (afpInstr false .fadd 16 false false (x 1) (x 0) (x 2))
    let st := afpRun (Memory.zero.write32 0x4000 0x3F800000)
      (({} : FpState).setS (x 1) 0x40000000)
      (afpInstr true .fadd 32 false false (x 1) (x 31) (x 2))
    let md := afpRun (Memory.zero.write64 0x4000 0x3FF0000000000000)
      (({} : FpState).setD (x 1) 0x4000000000000000)
      (afpInstr false .fmax 64 false false (x 1) (x 0) (x 2))
    let nm := afpRun (Memory.zero.write32 0x4000 0x00007E00)
      (({} : FpState).setH (x 1) 0x4000)
      (afpInstr false .fmaxnm 16 false false (x 1) (x 0) (x 2))
    lh.pc = 0x2004 ∧
    lh.fp.getH (x 0) = 0x3C00 ∧
    ((lh.mem.read32 0x4000) &&& 0xFFFF) = 0x4200 ∧
    ((st.mem.read32 0x4000) &&& 0xFFFFFFFF) = 0x40400000 ∧
    st.fp.getS (x 31) = 0 ∧
    md.fp.getD (x 0) = 0x3FF0000000000000 ∧
    md.mem.read64 0x4000 = 0x4000000000000000 ∧
    nm.fp.getH (x 0) = 0x7E00 ∧
    ((nm.mem.read32 0x4000) &&& 0xFFFF) = 0x4000 := by
  native_decide

theorem fp_atomic_bf16_semantics :
    let add := afpRun (Memory.zero.write32 0x4000 0x3F80)
      (({} : FpState).setH (x 1) 0x4000)
      (afpInstr false .bfadd 16 false false (x 1) (x 0) (x 2))
    let mx := afpRun (Memory.zero.write32 0x4000 0x3F80)
      (({} : FpState).setH (x 1) 0x4000)
      (afpInstr false .bfmax 16 false false (x 1) (x 0) (x 2))
    let mn := afpRun (Memory.zero.write32 0x4000 0x3F80)
      (({} : FpState).setH (x 1) 0x4000)
      (afpInstr false .bfmin 16 false false (x 1) (x 0) (x 2))
    let nm := afpRun (Memory.zero.write32 0x4000 0x7FC0)
      (({} : FpState).setH (x 1) 0x3F80)
      (afpInstr false .bfmaxnm 16 false false (x 1) (x 0) (x 2))
    let st := afpRun (Memory.zero.write32 0x4000 0x4000)
      (({} : FpState).setH (x 1) 0xBF80)
      (afpInstr true .bfadd 16 false true (x 1) (x 31) (x 2))
    add.fp.getH (x 0) = 0x3F80 ∧
    ((add.mem.read32 0x4000) &&& 0xFFFF) = 0x4040 ∧
    mx.fp.getH (x 0) = 0x3F80 ∧
    ((mx.mem.read32 0x4000) &&& 0xFFFF) = 0x4000 ∧
    mn.fp.getH (x 0) = 0x3F80 ∧
    ((mn.mem.read32 0x4000) &&& 0xFFFF) = 0x3F80 ∧
    nm.fp.getH (x 0) = 0x7FC0 ∧
    ((nm.mem.read32 0x4000) &&& 0xFFFF) = 0x3F80 ∧
    ((st.mem.read32 0x4000) &&& 0xFFFF) = 0x3F80 := by
  native_decide
