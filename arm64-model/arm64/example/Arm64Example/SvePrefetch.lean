-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE prefetch hint instructions PRFB/PRFH/PRFW/PRFD (immediate and register forms). -/

theorem sve_prefetch_imm_encodes :
    encode (.vFp (.misc (.svePrefetch false 0 0 0 (x 0) (x 0) 0))) = 0x85C00000 ∧
    encode (.vFp (.misc (.svePrefetch false 1 0 0 (x 0) (x 0) 0))) = 0x85C00001 ∧
    encode (.vFp (.misc (.svePrefetch false 0 1 0 (x 0) (x 0) 0))) = 0x85C02000 ∧
    encode (.vFp (.misc (.svePrefetch false 0 2 0 (x 0) (x 0) 0))) = 0x85C04000 ∧
    encode (.vFp (.misc (.svePrefetch false 0 3 0 (x 0) (x 0) 0))) = 0x85C06000 ∧
    encode (.vFp (.misc (.svePrefetch false 0 0 0 (x 0) (x 0) 1))) = 0x85C10000 ∧
    encode (.vFp (.misc (.svePrefetch false 0 0 0 (x 0) (x 0) 0x3F))) = 0x85FF0000 ∧
    encode (.vFp (.misc (.svePrefetch false 0 0 3 (x 5) (x 0) 2))) = 0x85C20CA0 ∧
    encode (.vFp (.misc (.svePrefetch false 0 2 7 (x 30) (x 0) 0x3C))) = 0x85FC5FC0 ∧
    encode (.vFp (.misc (.svePrefetch false 0 3 0 (x 31) (x 0) 0))) = 0x85C063E0 := by
  decide +kernel

theorem sve_prefetch_reg_encodes :
    encode (.vFp (.misc (.svePrefetch true 0 0 0 (x 0) (x 1) 0))) = 0x8401C000 ∧
    encode (.vFp (.misc (.svePrefetch true 2 1 2 (x 3) (x 4) 0))) = 0x8484C862 ∧
    encode (.vFp (.misc (.svePrefetch true 5 2 4 (x 9) (x 10) 0))) = 0x850AD125 ∧
    encode (.vFp (.misc (.svePrefetch true 0 3 0 (x 0) (x 1) 0))) = 0x8581C000 := by
  decide +kernel

theorem sve_prefetch_roundtrip :
    decode? (encode (.vFp (.misc (.svePrefetch false 1 2 3 (x 5) (x 0) 7)))) =
      some (.vFp (.misc (.svePrefetch false 1 2 3 (x 5) (x 0) 7))) ∧
    decode? (encode (.vFp (.misc (.svePrefetch false 0 3 0 (x 31) (x 0) 0x30)))) =
      some (.vFp (.misc (.svePrefetch false 0 3 0 (x 31) (x 0) 0x30))) ∧
    decode? (encode (.vFp (.misc (.svePrefetch true 5 2 4 (x 9) (x 10) 0)))) =
      some (.vFp (.misc (.svePrefetch true 5 2 4 (x 9) (x 10) 0))) ∧
    decode? (encode (.vFp (.misc (.svePrefetch true 0 3 0 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.svePrefetch true 0 3 0 (x 0) (x 1) 0))) := by
  decide +kernel

def svePrefetchProgram (insn : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode insn)
  let m := m.write64 0x8000 0x1122334455667788
  m.write32 0x2004 (encode .nop)

def svePrefetchState (insn : Instr) : State :=
  { pc := 0x2000
    sp := 0x9000
    mem := svePrefetchProgram insn
    regs := (((RegFile.zero.set (x 1) 0x1234).set (x 5) 0x8000).set (x 6) 0x40)
    sve := { vl := 128,
             z := fun j => if j = (x 0) then
               (ZReg.zero.setLane 32 0 0x3F800000).setLane 32 3 0xDEADBEEF
               else ZReg.zero,
             p := fun j => if j.val = 3 then svePtrueMask 31 8 128 else PReg.zero } }

def prefetchStepOk (o : Outcome) : State :=
  match o with
  | .running s => s
  | _ => {}

def prefetchStepRunning (o : Outcome) : Bool :=
  match o with
  | .running _ => true
  | _ => false

theorem sve_prefetch_imm_step_is_noop :
    prefetchStepRunning (step (svePrefetchState (.vFp (.misc (.svePrefetch false 1 2 3 (x 5) (x 0) 7))))) = true ∧
    let s := prefetchStepOk (step (svePrefetchState (.vFp (.misc (.svePrefetch false 1 2 3 (x 5) (x 0) 7)))))
    s.pc = 0x2004 ∧
    s.getReg (x 1) = 0x1234 ∧
    s.getReg (x 5) = 0x8000 ∧
    s.getReg (x 6) = 0x40 ∧
    s.sp = 0x9000 ∧
    s.mem.read64 0x8000 = 0x1122334455667788 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x3F800000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xDEADBEEF := by
  native_decide

theorem sve_prefetch_reg_step_is_noop :
    prefetchStepRunning (step (svePrefetchState (.vFp (.misc (.svePrefetch true 5 2 3 (x 5) (x 6) 0))))) = true ∧
    let s := prefetchStepOk (step (svePrefetchState (.vFp (.misc (.svePrefetch true 5 2 3 (x 5) (x 6) 0)))))
    s.pc = 0x2004 ∧
    s.getReg (x 1) = 0x1234 ∧
    s.getReg (x 5) = 0x8000 ∧
    s.getReg (x 6) = 0x40 ∧
    s.sp = 0x9000 ∧
    s.mem.read64 0x8000 = 0x1122334455667788 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x3F800000 ∧
    (s.sve.getZ (x 0)).getLane 32 3 = 0xDEADBEEF := by
  native_decide
