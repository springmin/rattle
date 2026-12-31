-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TLBIOS outer-shareable TLBI variants: VMALLE1OS, VAE1OS, ASIDE1OS,
    VAAE1OS, VALE1OS, VAALE1OS encodings, TLB invalidation semantics,
    EL0/HCR_EL2.TTLB/HFGITR_EL2 traps. -/

abbrev tlbiOsInstr (code : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.tlbiOp code false rt))

theorem tlbi_os_encodings :
    encode (tlbiOsInstr 0x400 (x 31)) = 0xD508811F ∧
    encode (tlbiOsInstr 0x401 (x 0)) = 0xD5088120 ∧
    encode (tlbiOsInstr 0x402 (x 0)) = 0xD5088140 ∧
    encode (tlbiOsInstr 0x403 (x 0)) = 0xD5088160 ∧
    encode (tlbiOsInstr 0x405 (x 0)) = 0xD50881A0 ∧
    encode (tlbiOsInstr 0x407 (x 0)) = 0xD50881E0 ∧
    decode? 0xD508811F = some (tlbiOsInstr 0x400 (x 31)) ∧
    decode? 0xD5088120 = some (tlbiOsInstr 0x401 (x 0)) ∧
    decode? 0xD5088140 = some (tlbiOsInstr 0x402 (x 0)) ∧
    decode? 0xD5088160 = some (tlbiOsInstr 0x403 (x 0)) ∧
    decode? 0xD50881A0 = some (tlbiOsInstr 0x405 (x 0)) ∧
    decode? 0xD50881E0 = some (tlbiOsInstr 0x407 (x 0)) := by
  decide +kernel

def tlbiOsState (el : ExceptionLevel) (instr : Instr) (x0 : UInt64)
    (tlb : TlbState := {}) (hcr scr hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 0) x0
             mem := Memory.zero.write32 0x2000 (encode instr) }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, scrEl3 := scr, hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbiOsRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def tlbiOsTlb : TlbState :=
  { entries :=
      [ { vaPage := 0x1000, paPage := 0xA000, asid := 1 }
      , { vaPage := 0x2000, paPage := 0xB000, asid := 2 }
      , { vaPage := 0x3000, paPage := 0xC000, asid := 3 } ] }

theorem tlbi_os_invalidation :
    let all := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x400 (x 31))
      0 tlbiOsTlb)
    let page := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb)
    let asid := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x402 (x 0))
      ((2 : UInt64) <<< 48) tlbiOsTlb)
    let vaae := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x403 (x 0))
      0x3000 tlbiOsTlb)
    let vale := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x405 (x 0))
      0x1000 tlbiOsTlb)
    let vaale := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x407 (x 0))
      0x2000 tlbiOsTlb)
    all.tlb.entries.length = 0 ∧
    page.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x3000] ∧
    asid.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x3000] ∧
    vaae.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x2000] ∧
    vale.tlb.entries.map (fun e => e.vaPage) = [0x2000, 0x3000] ∧
    vaale.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x3000] ∧
    page.cpu.pc = 0x2004 := by
  native_decide

theorem tlbi_os_traps :
    let el0 := tlbiOsRun (tlbiOsState .el0 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb)
    let ttlb := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb (hcr := hcrTtlbBit))
    let fgt := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb (scr := scrFgtenBit)
      (hfgitr := (1 : UInt64) <<< 19))
    let fgtAll := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x400 (x 31))
      0 tlbiOsTlb (scr := scrFgtenBit)
      (hfgitr := (1 : UInt64) <<< 18))
    el0.sys.currentEl = .el1 ∧
    el0.cpu.pc = 0x400400 ∧
    el0.sys.esrEl1 = esrForTlbiOpTrap 0x401 false (x 0) ∧
    ttlb.sys.currentEl = .el2 ∧
    ttlb.cpu.pc = 0x800400 ∧
    ttlb.sys.esrEl2 = esrForTlbiOpTrap 0x401 false (x 0) ∧
    fgt.sys.currentEl = .el2 ∧
    fgt.cpu.pc = 0x800400 ∧
    fgt.sys.esrEl2 = esrForTlbiOpTrap 0x401 false (x 0) ∧
    fgtAll.sys.currentEl = .el2 ∧
    fgtAll.cpu.pc = 0x800400 ∧
    fgtAll.sys.esrEl2 = esrForTlbiOpTrap 0x400 false (x 31) := by
  native_decide

theorem tlbi_os_ttlbos_ttlbis_traps :
    hcrTtlbbosBit = 0x80000000000000 ∧
    hcrTtlbisBit = 0x40000000000000 ∧
    let bos := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb (hcr := hcrTtlbbosBit))
    let bosAll := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x400 (x 31))
      0 tlbiOsTlb (hcr := hcrTtlbbosBit))
    let bisOnOs := tlbiOsRun (tlbiOsState .el1 (tlbiOsInstr 0x401 (x 0))
      0x2000 tlbiOsTlb (hcr := hcrTtlbisBit))
    let basicIs := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbi true true (x 0)))) 0x2000 tlbiOsTlb
      (hcr := hcrTtlbisBit))
    let basicIsBos := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbi true true (x 0)))) 0x2000 tlbiOsTlb
      (hcr := hcrTtlbbosBit))
    let asideIs := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbiOp 2 true (x 0)))) ((2 : UInt64) <<< 48)
      tlbiOsTlb (hcr := hcrTtlbisBit))
    let innerRange := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbiOp 0x101 true (x 0))))
      (((1 : UInt64) <<< 46) ||| 1) tlbiOsTlb (hcr := hcrTtlbisBit))
    let outerRange := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbiOp 0x111 false (x 0))))
      (((1 : UInt64) <<< 46) ||| 1) tlbiOsTlb (hcr := hcrTtlbbosBit))
    let outerRangeBis := tlbiOsRun (tlbiOsState .el1
      (.vFp (.misc (.tlbiOp 0x111 false (x 0))))
      (((1 : UInt64) <<< 46) ||| 1) tlbiOsTlb (hcr := hcrTtlbisBit))
    bos.sys.currentEl = .el2 ∧ bos.cpu.pc = 0x800400 ∧
    bos.sys.esrEl2 = esrForTlbiOpTrap 0x401 false (x 0) ∧
    bosAll.sys.currentEl = .el2 ∧
    bosAll.sys.esrEl2 = esrForTlbiOpTrap 0x400 false (x 31) ∧
    bisOnOs.sys.currentEl = .el1 ∧ bisOnOs.cpu.pc = 0x2004 ∧
    bisOnOs.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x3000] ∧
    basicIs.sys.currentEl = .el2 ∧ basicIs.cpu.pc = 0x800400 ∧
    basicIs.sys.esrEl2 = esrForTlbiTrap true true (x 0) ∧
    basicIsBos.sys.currentEl = .el1 ∧ basicIsBos.cpu.pc = 0x2004 ∧
    basicIsBos.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x3000] ∧
    asideIs.sys.currentEl = .el2 ∧
    asideIs.sys.esrEl2 = esrForTlbiOpTrap 2 true (x 0) ∧
    innerRange.sys.currentEl = .el2 ∧
    innerRange.sys.esrEl2 = esrForTlbiOpTrap 0x101 true (x 0) ∧
    outerRange.sys.currentEl = .el2 ∧
    outerRange.sys.esrEl2 = esrForTlbiOpTrap 0x111 false (x 0) ∧
    outerRangeBis.sys.currentEl = .el1 ∧
    outerRangeBis.cpu.pc = 0x2004 ∧
    outerRangeBis.tlb.entries.map (fun e => e.vaPage) = [0x3000] := by
  native_decide
