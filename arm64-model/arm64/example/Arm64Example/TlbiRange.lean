-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TLBIRANGE range-based TLBI instructions: RVAE1/RVAAE1/RVALE1/RVAALE1
    and IS/OS variants encodings, range decoding, TLB entry filtering,
    HCR_EL2.TTLB/HFGITR_EL2 traps and EL0 trapping. -/

abbrev tlbiRangeInstr (code : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.tlbiOp code true rt))

theorem tlbi_range_encodings :
    encode (tlbiRangeInstr 0x101 (x 0)) = 0xD5088220 ∧
    encode (tlbiRangeInstr 0x107 (x 0)) = 0xD50882E0 ∧
    encode (tlbiRangeInstr 0x111 (x 0)) = 0xD5088520 ∧
    encode (tlbiRangeInstr 0x121 (x 0)) = 0xD5088620 ∧
    encode (tlbiRangeInstr 0x127 (x 0)) = 0xD50886E0 ∧
    decode? 0xD5088220 = some (tlbiRangeInstr 0x101 (x 0)) ∧
    decode? 0xD50882E0 = some (tlbiRangeInstr 0x107 (x 0)) ∧
    decode? 0xD5088520 = some (.vFp (.misc (.tlbiOp 0x111 false (x 0)))) ∧
    decode? 0xD5088620 = some (.vFp (.misc (.tlbiOp 0x121 false (x 0)))) ∧
    decode? 0xD50886E0 = some (.vFp (.misc (.tlbiOp 0x127 false (x 0)))) ∧
    decode? (encode (tlbiRangeInstr 0x101 (x 5))) =
      some (tlbiRangeInstr 0x101 (x 5)) ∧
    encode (tlbiRangeInstr 0x201 (x 0)) = 0xD50C8220 ∧
    encode (tlbiRangeInstr 0x205 (x 0)) = 0xD50C82A0 ∧
    encode (tlbiRangeInstr 0x211 (x 0)) = 0xD50C8520 ∧
    encode (tlbiRangeInstr 0x221 (x 0)) = 0xD50C8620 ∧
    encode (tlbiRangeInstr 0x302 (x 0)) = 0xD50C8040 ∧
    encode (tlbiRangeInstr 0x306 (x 0)) = 0xD50C80C0 ∧
    encode (tlbiRangeInstr 0x342 (x 0)) = 0xD50C8440 ∧
    encode (tlbiRangeInstr 0x343 (x 0)) = 0xD50C8460 ∧
    encode (tlbiRangeInstr 0x347 (x 0)) = 0xD50C84E0 ∧
    decode? 0xD50C8220 = some (.vFp (.misc (.tlbiOp 0x201 true (x 0)))) ∧
    decode? 0xD50C8520 = some (.vFp (.misc (.tlbiOp 0x211 false (x 0)))) ∧
    decode? 0xD50C8620 = some (.vFp (.misc (.tlbiOp 0x221 false (x 0)))) ∧
    decode? 0xD50C8040 = some (.vFp (.misc (.tlbiOp 0x302 true (x 0)))) ∧
    decode? 0xD50C8440 = some (.vFp (.misc (.tlbiOp 0x342 false (x 0)))) ∧
    decode? (encode (.vFp (.misc (.tlbiOp 0x342 false (x 5))))) =
      some (.vFp (.misc (.tlbiOp 0x342 false (x 5)))) := by
  decide +kernel

def tlbiRangeState (el : ExceptionLevel) (instr : Instr) (value : UInt64)
    (tlb : TlbState := {}) (hcr scr hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 0) value
             mem := Memory.zero.write32 0x2000 (encode instr) }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, scrEl3 := scr, hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbiRangeRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def tlbiRangeTlb : TlbState :=
  { entries :=
      [ { vaPage := 0x1000, paPage := 0xA000 }
      , { vaPage := 0x2000, paPage := 0xB000 }
      , { vaPage := 0x3000, paPage := 0xC000 }
      , { vaPage := 0x4000, paPage := 0xD000 } ] }

-- TG=4K (1<<46), SCALE=0, NUM=0, base page 0x1000 => length 2 pages.
def tlbiRangeVal2Pages : UInt64 := (1 : UInt64) <<< 46 ||| 1
-- TG=4K, SCALE=0, NUM=1, base page 0x1000 => length 4 pages.
def tlbiRangeVal4Pages : UInt64 := (1 : UInt64) <<< 46 ||| ((1 : UInt64) <<< 39) ||| 1

theorem tlbi_range_invalidation :
    let two := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x121 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb)
    let four := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x121 (x 0))
      tlbiRangeVal4Pages tlbiRangeTlb)
    let badTg := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x121 (x 0))
      1 tlbiRangeTlb)
    let direct : TlbState :=
      { entries :=
          [ { vaPage := 0x1000, paPage := 0xA000 }
          , { vaPage := 0x3000, paPage := 0xB000 } ] }
    two.tlb.entries.map (fun e => e.vaPage) = [0x3000, 0x4000] ∧
    four.tlb.entries.map (fun e => e.vaPage) = [] ∧
    badTg.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x2000, 0x3000, 0x4000] ∧
    two.cpu.pc = 0x2004 ∧
    (direct.invalidateRange 0x1000 0x2000).entries.map (fun e => e.vaPage) = [0x3000] := by
  native_decide

theorem tlbi_range_traps :
    let el0 := tlbiRangeRun (tlbiRangeState .el0 (tlbiRangeInstr 0x101 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb)
    let ttlb := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x121 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb (hcr := hcrTtlbBit))
    let fgt := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x101 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb (scr := scrFgtenBit)
      (hfgitr := (1 : UInt64) <<< 34))
    el0.sys.currentEl = .el1 ∧
    el0.cpu.pc = 0x400400 ∧
    el0.sys.esrEl1 = esrForTlbiOpTrap 0x101 true (x 0) ∧
    ttlb.sys.currentEl = .el2 ∧
    ttlb.cpu.pc = 0x800400 ∧
    ttlb.sys.esrEl2 = esrForTlbiOpTrap 0x121 true (x 0) ∧
    fgt.sys.currentEl = .el2 ∧
    fgt.cpu.pc = 0x800400 ∧
    fgt.sys.esrEl2 = esrForTlbiOpTrap 0x101 true (x 0) := by
  native_decide

theorem tlbi_range_el2_and_ripas2 :
    let rvae2 := tlbiRangeRun (tlbiRangeState .el2 (tlbiRangeInstr 0x221 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb)
    let ripas2 := tlbiRangeRun (tlbiRangeState .el2 (tlbiRangeInstr 0x342 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb)
    let el1Denied := tlbiRangeRun (tlbiRangeState .el1 (tlbiRangeInstr 0x221 (x 0))
      tlbiRangeVal2Pages tlbiRangeTlb)
    rvae2.tlb.entries.map (fun e => e.vaPage) = [0x3000, 0x4000] ∧
    ripas2.tlb.entries.map (fun e => e.vaPage) = [0x3000, 0x4000] ∧
    el1Denied.sys.currentEl = .el1 ∧
    el1Denied.cpu.pc = 0x400000 ∧
    el1Denied.sys.esrEl1 = esrForUndefinedInstruction ∧
    el1Denied.tlb.entries.length = 4 := by
  native_decide
