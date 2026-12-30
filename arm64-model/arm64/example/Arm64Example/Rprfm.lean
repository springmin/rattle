-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_RPRFM range-prefetch instruction: encoding/decoding in the
    unallocated PRFM register-offset hint space (low five bits 11xxx),
    no-op execution and ID_AA64ISAR2_EL1.RPRFM reporting. -/

abbrev rprfmInstr (prfop : UInt32) (xn xm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.rprfm prfop xn xm)))

theorem rprfm_encodings :
    encode (rprfmInstr 0 (x 0) (x 0)) = 0xF8A04818 ∧
    encode (rprfmInstr 1 (x 1) (x 2)) = 0xF8A14859 ∧
    encode (rprfmInstr 31 (x 1) (x 2)) = 0xF8A1785F ∧
    encode (rprfmInstr 16 (x 3) (x 4)) = 0xF8A36898 ∧
    encode (rprfmInstr 8 (x 5) (x 6)) = 0xF8A558D8 ∧
    decode? 0xF8A04818 = some (rprfmInstr 0 (x 0) (x 0)) ∧
    decode? 0xF8A14859 = some (rprfmInstr 1 (x 1) (x 2)) ∧
    decode? 0xF8A1785F = some (rprfmInstr 31 (x 1) (x 2)) ∧
    decode? 0xF8A36898 = some (rprfmInstr 16 (x 3) (x 4)) ∧
    decode? 0xF8A558D8 = some (rprfmInstr 8 (x 5) (x 6)) ∧
    -- Ordinary PRFM register-offset encodings remain distinct.
    decode? (encode (.vFp (.misc (.smeZtOp
      (.prefetchReg 0 (x 1) (x 2) 2 false))))) =
      some (.vFp (.misc (.smeZtOp
        (.prefetchReg 0 (x 1) (x 2) 2 false)))) ∧
    ((Chip.neoverseN2.idExtRegs.idAa64Isar2El1 >>> 48) &&& 0xF) == 1 := by
  decide +kernel

def rprfmState (w : UInt32) : State :=
  { pc := 0x2000
    flags := { n := true, c := true }
    regs := ((RegFile.zero.set (x 0) 0x55).set (x 1) 0x66).set (x 2) 0x77
    mem := Memory.zero.write32 0x2000 w }

theorem rprfm_execution_noop :
    let r0 := match step (rprfmState (encode (rprfmInstr 0 (x 0) (x 0)))) with
      | .running s' => s'
      | _ => {}
    let r31 := match step (rprfmState (encode (rprfmInstr 31 (x 1) (x 2)))) with
      | .running s' => s'
      | _ => {}
    r0.pc = 0x2004 ∧
    r0.getReg (x 0) = 0x55 ∧
    r0.getReg (x 1) = 0x66 ∧
    r0.getReg (x 2) = 0x77 ∧
    r0.flags.n = true ∧ r0.flags.c = true ∧ r0.flags.z = false ∧
    r31.pc = 0x2004 ∧
    r31.getReg (x 0) = 0x55 ∧
    r31.getReg (x 1) = 0x66 ∧
    r31.getReg (x 2) = 0x77 := by
  native_decide
