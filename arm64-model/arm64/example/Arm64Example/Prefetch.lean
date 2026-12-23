-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar A64 prefetch instructions: PRFM immediate, PRFUM unscaled,
    PRFM register offset (UXTW/LSL/SXTW/SXTX with optional shift), and
    PRFM literal. Prefetch is a hint and executes as a no-op. -/

def peImm (prfop : UInt32) (rn : Reg) (imm12 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.prefetchImm prfop rn imm12)))

def peUnscaled (prfop : UInt32) (rn : Reg) (imm9 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.prefetchUnscaled prfop rn imm9)))

def peReg (prfop : UInt32) (rn rm : Reg) (option : UInt32)
    (scaled : Bool) : Instr :=
  .vFp (.misc (.smeZtOp (.prefetchReg prfop rn rm option scaled)))

def peLiteral (prfop : UInt32) (imm19 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.prefetchLiteral prfop imm19)))

def prefetchEncodingSamples : List (Instr × UInt32) :=
  [ (peImm 0 (x 0) 0, 0xF9800000)
  , (peImm 0 (x 0) 0xFFF, 0xF9BFFC00)
  , (peImm 31 (x 5) 0xFFF, 0xF9BFFCBF)
  , (peImm 7 (x 4) 2, 0xF9800887)
  , (peUnscaled 0 (x 1) 8, 0xF8808020)
  , (peUnscaled 31 (x 5) 0x100, 0xF89000BF)
  , (peReg 0 (x 2) (x 3) 3 false, 0xF8A36840)
  , (peReg 3 (x 5) (x 6) 3 true, 0xF8A678A3)
  , (peReg 3 (x 5) (x 6) 6 true, 0xF8A6D8A3)
  , (peReg 3 (x 5) (x 6) 2 false, 0xF8A648A3)
  , (peLiteral 7 0x48D0, 0xD8091A07)
  , (peLiteral 0 0, 0xD8000000)
  ]

theorem prefetch_encodings :
    prefetchEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def prefetchExecCheck : Bool :=
  let s0 : State :=
    { pc := 0x1000, sp := 0x7FFF_F000
      flags := { n := true, z := false, c := true, v := false }
      mem := (Memory.zero.write64 0x4000 0x0123456789ABCDEF)
      regs := ((RegFile.zero.set (x 1) 0x1111222233334444).set (x 2) 0x5555666677778888)
      fp := { regs := { v := fun _ => { lo := 0xDEADBEEFCAFEBABE, hi := 0xF00DCAFEBABE1234 } } } }
  let checkOne (i : Instr) : Bool :=
    match exec s0 i with
    | .running s' =>
        decide (s'.pc = 0x1004) &&
        decide (s'.flags = s0.flags) &&
        decide (s'.sp = s0.sp) &&
        decide (s'.getReg (x 1) = 0x1111222233334444) &&
        decide (s'.getReg (x 2) = 0x5555666677778888) &&
        decide (s'.mem.read64 0x4000 = 0x0123456789ABCDEF) &&
        decide (s'.fp.getV (x 0) = s0.fp.getV (x 0)) &&
        decide (s'.fp.getV (x 31) = s0.fp.getV (x 31))
    | _ => false
  checkOne (peImm 0 (x 0) 0) &&
  checkOne (peImm 31 (x 5) 0xFFF) &&
  checkOne (peUnscaled 31 (x 5) 0x100) &&
  checkOne (peReg 3 (x 5) (x 6) 3 true) &&
  checkOne (peReg 3 (x 5) (x 6) 6 true) &&
  checkOne (peLiteral 7 0x48D0)

theorem prefetch_execution_noop : prefetchExecCheck = true := by
  native_decide

theorem prefetch_not_fa64_gated :
    miscNeedsFa64 (.smeZtOp (.prefetchImm 0 (x 0) 0)) = false ∧
    instrNeedsFa64 (peReg 3 (x 5) (x 6) 3 true) = false ∧
    instrUsesStreamingVl (peUnscaled 0 (x 1) 8) = false ∧
    accessTrapOfMisc? ({} : MachineState) (.smeZtOp (.prefetchLiteral 7 0x48D0)) = none := by
  native_decide
