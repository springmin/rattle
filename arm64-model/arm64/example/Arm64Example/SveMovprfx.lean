-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE unpredicated MOVPRFX whole-register copy. -/

theorem sve_movprfx_unpred_encodes :
    encode (.vFp (.misc (.sveMovprfxUnpred (x 0) (x 1)))) = 0x0420BC20 ∧
    encode (.vFp (.misc (.sveMovprfxUnpred (x 5) (x 7)))) = 0x0420BCE5 ∧
    encode (.vFp (.misc (.sveMovprfxUnpred (x 31) (x 30)))) = 0x0420BFDF ∧
    encode (.vFp (.misc (.sveMovprfxUnpred (x 31) (x 31)))) = 0x0420BFFF ∧
    encode (.vFp (.misc (.sveMovprfxUnpred (x 0) (x 0)))) = 0x0420BC00 := by
  decide +kernel

theorem sve_movprfx_unpred_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovprfxUnpred (x 5) (x 7))))) =
      some (.vFp (.misc (.sveMovprfxUnpred (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveMovprfxUnpred (x 31) (x 30))))) =
      some (.vFp (.misc (.sveMovprfxUnpred (x 31) (x 30)))) ∧
    decode? (encode (.vFp (.misc (.sveMovprfxUnpred (x 0) (x 0))))) =
      some (.vFp (.misc (.sveMovprfxUnpred (x 0) (x 0)))) := by
  decide +kernel

def sveMovprfxTestSrc : ZReg :=
  (((ZReg.zero.setLane 32 0 0x11223344).setLane 32 3 0xDEADBEEF)
    |>.setWord 31 0x0123456789ABCDEF)

def sveMovprfxState (insn : Instr) : State :=
  let mem := (Memory.zero.write32 0x2000 (encode insn)).write32 0x2004 (encode .nop)
  { pc := 0x2000
    sp := 0x9000
    mem := mem
    regs := (RegFile.zero.set (x 0) 0x1234).set (x 5) 0x5678
    sve := { vl := 128,
             z := fun j =>
               if j = (x 1) then sveMovprfxTestSrc
               else if j = (x 0) then
                 (ZReg.zero.setLane 32 0 0xAAAAAAAA).setWord 31 0x5555555555555555
               else ZReg.zero } }

def movprfxStepOk (o : Outcome) : State :=
  match o with
  | .running s => s
  | _ => {}

theorem sve_movprfx_unpred_step_semantics :
    let s := movprfxStepOk (step (sveMovprfxState (.vFp (.misc (.sveMovprfxUnpred (x 0) (x 1))))))
    s.pc = 0x2004 ∧
    s.getReg (x 0) = 0x1234 ∧
    s.getReg (x 5) = 0x5678 ∧
    s.sp = 0x9000 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x11223344 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xDEADBEEF ∧
    (s.sve.getZ (x 0)).getWord 31 = 0x0123456789ABCDEF ∧
    (s.sve.getZ (x 1)).getLane 32 0 = 0x11223344 ∧
    (s.sve.getZ (x 1)).getWord 31 = 0x0123456789ABCDEF := by
  native_decide
