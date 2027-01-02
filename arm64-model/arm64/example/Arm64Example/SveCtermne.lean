-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE CTERMNE compare-and-terminate loop instruction: encodings,
    decode/encode round trips, 32/64-bit compare, N/V flag update and
    preservation of Z/C flags. -/

def ctnInstr (bits : UInt32) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveCtermne bits rn rm))))

theorem sve_ctermne_encodings :
    encode (ctnInstr 64 (x 4) (x 5)) = 0x25E52090 ∧
    decode? 0x25E52090 = some (ctnInstr 64 (x 4) (x 5)) ∧
    encode (ctnInstr 32 (x 6) (x 7)) = 0x25A720D0 ∧
    decode? 0x25A720D0 = some (ctnInstr 32 (x 6) (x 7)) ∧
    encode (ctnInstr 64 (x 31) (x 31)) = 0x25FF23F0 ∧
    decode? 0x25FF23F0 = some (ctnInstr 64 (x 31) (x 31)) := by
  decide +kernel

def ctnRun (f : Flags) (a b : UInt64) (i : Instr) : State :=
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let regs := (RegFile.zero.set (x 0) a).set (x 1) b
  let s0 : State := { pc := 0x2000, flags := f, regs := regs, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_ctermne_semantics :
    let eqC := ctnRun { n := false, z := true, c := true, v := true }
      5 5 (ctnInstr 64 (x 0) (x 1))
    let eqNotC := ctnRun { n := true, z := true, c := false, v := true }
      5 5 (ctnInstr 64 (x 0) (x 1))
    let ne := ctnRun { n := false, z := true, c := true, v := false }
      5 6 (ctnInstr 64 (x 0) (x 1))
    let wEq := ctnRun { n := false, z := true, c := true, v := false }
      0x1111111100000005 0x2222222200000005
      (ctnInstr 32 (x 0) (x 1))
    eqC.pc = 0x2004 ∧
    eqC.flags.n = false ∧ eqC.flags.v = false ∧
    eqC.flags.z = true ∧ eqC.flags.c = true ∧
    eqNotC.flags.n = false ∧ eqNotC.flags.v = true ∧
    ne.flags.n = true ∧ ne.flags.v = false ∧
    ne.flags.z = true ∧ ne.flags.c = true ∧
    wEq.flags.n = false ∧ wEq.flags.v = false ∧
    wEq.flags.z = true ∧ wEq.flags.c = true := by
  native_decide
