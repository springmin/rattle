-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HFGITR2_EL2 instruction fine-grained traps: TSB CSYNC (TSBCSYNC,
    active-high bit 0) and DC CIVAPS (nDCCIVAPS, active-low bit 1), including
    encoding/decoding and FGTEn2/host-EL0 gating. -/

def fhBit (n : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat n

def fhMachine (el : ExceptionLevel) (w : UInt32)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hfgitr2 : UInt64 := 0) (sctlr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             scrEl3 := scr, hcrEl2 := hcr, hfgitr2El2 := hfgitr2,
             sctlrEl1 := sctlr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fhRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hfgitr2_tsb_civaps_encodings :
    encode (.vFp (.misc (.dcSetWay 12 (x 31)))) = 0xD503225F ∧
    decode? 0xD503225F = some (.vFp (.misc (.dcSetWay 12 (x 31)))) ∧
    encode (.vFp (.misc (.dcSetWay 13 (x 5)))) = 0xD5087F25 ∧
    decode? 0xD5087F25 = some (.vFp (.misc (.dcSetWay 13 (x 5)))) ∧
    encode (.vFp (.misc (.dcSetWay 13 (x 31)))) = 0xD5087F3F ∧
    decode? 0xD5087F3F = some (.vFp (.misc (.dcSetWay 13 (x 31)))) ∧
    esrForOtherInstrTrap 4 = 0x2A000004 ∧
    dcCacheTrapFields 13 = (0, 15, 1) ∧
    hfgitr2TsbcsyncBit = 0 ∧ hfgitr2NdccivapsBit = 1 := by
  decide +kernel

theorem hfgitr2_tsb_traps :
    let tsb := encode (.vFp (.misc (.dcSetWay 12 (x 31))))
    let rEl1 := fhRun (fhMachine .el1 tsb
      (scr := scrFgten2Bit) (hfgitr2 := fhBit 0))
    let rEl1Off := fhRun (fhMachine .el1 tsb
      (scr := scrFgten2Bit) (hfgitr2 := 0))
    let rNoEn2 := fhRun (fhMachine .el1 tsb
      (scr := scrFgtenBit) (hfgitr2 := fhBit 0))
    let rEl0 := fhRun (fhMachine .el0 tsb
      (scr := scrFgten2Bit) (hfgitr2 := fhBit 0))
    let rHost := fhRun (fhMachine .el0 tsb
      (scr := scrFgten2Bit) (hcr := hcrE2hBit ||| hcrTgeBit)
      (hfgitr2 := fhBit 0))
    let rEl2 := fhRun (fhMachine .el2 tsb
      (scr := scrFgten2Bit) (hfgitr2 := fhBit 0))
    rEl1.sys.currentEl = .el2 ∧
    rEl1.cpu.pc = 0x800400 ∧
    rEl1.sys.elrEl2 = 0x2004 ∧
    rEl1.sys.esrEl2 = 0x2A000004 ∧
    rEl1.sys.spsrEl2.el = .el1 ∧
    rEl1.sys.pstate.i = true ∧
    rEl1Off.sys.currentEl = .el1 ∧ rEl1Off.cpu.pc = 0x2004 ∧
    rNoEn2.sys.currentEl = .el1 ∧ rNoEn2.cpu.pc = 0x2004 ∧
    rEl0.sys.currentEl = .el2 ∧ rEl0.cpu.pc = 0x800400 ∧
    rEl0.sys.elrEl2 = 0x2004 ∧
    rEl0.sys.esrEl2 = 0x2A000004 ∧
    rEl0.sys.spsrEl2.el = .el0 ∧
    rHost.sys.currentEl = .el0 ∧ rHost.cpu.pc = 0x2004 ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x2004 := by
  native_decide

theorem hfgitr2_dc_civaps_traps :
    let civaps := encode (.vFp (.misc (.dcSetWay 13 (x 5))))
    let rEl1 := fhRun (fhMachine .el1 civaps
      (scr := scrFgten2Bit) (hfgitr2 := 0))
    let rEl1Off := fhRun (fhMachine .el1 civaps
      (scr := scrFgten2Bit) (hfgitr2 := fhBit 1))
    let rNoEn2 := fhRun (fhMachine .el1 civaps
      (scr := scrFgtenBit) (hfgitr2 := 0))
    let rEl0NoUci := fhRun (fhMachine .el0 civaps
      (scr := scrFgten2Bit) (hfgitr2 := 0))
    let rEl0Uci := fhRun (fhMachine .el0 civaps
      (scr := scrFgten2Bit) (hfgitr2 := 0) (sctlr := sctlrUciBit))
    let rHost := fhRun (fhMachine .el0 civaps
      (scr := scrFgten2Bit) (hcr := hcrE2hBit ||| hcrTgeBit)
      (hfgitr2 := 0) (sctlr := sctlrUciBit))
    let rOnlyBit0 := fhRun (fhMachine .el1 civaps
      (scr := scrFgten2Bit) (hfgitr2 := fhBit 0))
    rEl1.sys.currentEl = .el2 ∧
    rEl1.cpu.pc = 0x800400 ∧
    rEl1.sys.elrEl2 = 0x2004 ∧
    rEl1.sys.esrEl2 = esrForDcCacheTrap 13 (x 5) ∧
    rEl1.sys.spsrEl2.el = .el1 ∧
    rEl1Off.sys.currentEl = .el1 ∧ rEl1Off.cpu.pc = 0x2004 ∧
    rNoEn2.sys.currentEl = .el1 ∧ rNoEn2.cpu.pc = 0x2004 ∧
    rEl0NoUci.sys.currentEl = .el1 ∧
    rEl0NoUci.cpu.pc = 0x400400 ∧
    rEl0NoUci.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Uci.sys.currentEl = .el2 ∧
    rEl0Uci.cpu.pc = 0x800400 ∧
    rEl0Uci.sys.esrEl2 = esrForDcCacheTrap 13 (x 5) ∧
    rEl0Uci.sys.spsrEl2.el = .el0 ∧
    rHost.sys.currentEl = .el0 ∧ rHost.cpu.pc = 0x2004 ∧
    rOnlyBit0.sys.currentEl = .el2 ∧
    rOnlyBit0.sys.esrEl2 = esrForDcCacheTrap 13 (x 5) := by
  native_decide

theorem hfgitr2_helpers :
    let m := fhMachine .el1 0 (scr := scrFgten2Bit)
      (hfgitr2 := fhBit 0)
    hfgitr2Bit m 0 = true ∧
    hfgitr2Bit m 1 = false ∧
    hfgitr2TrapsToEl2 m 0 = true ∧
    hfgitr2TrapsToEl2 m 1 = false ∧
    fgt2Active (fhMachine .el1 0 (scr := scrFgten2Bit)
      (hcr := hcrE2hBit ||| hcrTgeBit)) = false := by
  native_decide
