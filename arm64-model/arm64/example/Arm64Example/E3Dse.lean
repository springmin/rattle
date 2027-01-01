-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_E3DSE delegated SError exceptions: SCR_EL3.EnDSE/DSE pending
    state, AArch64_DelegatedSErrorTarget routing/masking (HCR_EL2.AMO,
    HCRX_EL2.TMEA, PSTATE.A, host TGE), exception delivery clearing DSE,
    ISR_EL1.A delegated view, and ESB Hint #16 synchronization. -/

theorem e3dse_encodings_and_pending_helpers :
    scrEnDseBit = 0x400000000000000 ∧
    scrDseBit = 0x200000000000000 ∧
    esbEncoding = 0xD503221F ∧
    encode (.vFp (.misc (.hint 16))) = 0xD503221F ∧
    decode? 0xD503221F = some (.vFp (.misc (.hint 16))) := by
  decide +kernel

def e3State (el : ExceptionLevel) (scr : UInt64) (hcr : UInt64 := 0)
    (hcrx : UInt64 := 0) (a : Bool := false) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el, spSel := true, a := a, i := true, f := true }
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def e3PendingScr : UInt64 := scrEnDseBit ||| scrDseBit ||| scrEaBit

theorem e3dse_enable_pending_and_isr :
    effectiveEnDse (e3State .el1 (scrEnDseBit ||| scrDseBit)) = false ∧
    effectiveEnDse (e3State .el1 (scrEnDseBit ||| scrEaBit)) = true ∧
    effectiveEnDse (e3State .el1 (scrEnDseBit ||| scrTmeaBit)) = true ∧
    effectiveEnDse (e3State .el1 (scrDseBit ||| scrEaBit)) = false ∧
    delegatedSerrorPending (e3State .el1 e3PendingScr) = true ∧
    delegatedSerrorPending (e3State .el1 (scrEnDseBit ||| scrEaBit)) = false ∧
    delegatedSerrorPending (e3State .el1
      (scrEnDseBit ||| scrDseBit ||| scrTmeaBit)) = true ∧
    delegatedSerrorPending (e3State .el2 e3PendingScr) = true ∧
    delegatedSerrorPending (e3State .el3 e3PendingScr) = false ∧
    (isrEl1Value (e3State .el1 e3PendingScr) &&& isrABit) ≠ 0 ∧
    (isrEl1Value (e3State .el2 e3PendingScr) &&& isrABit) ≠ 0 ∧
    (isrEl1Value (e3State .el1 (scrEnDseBit ||| scrEaBit)) &&&
      isrABit) = 0 ∧
    (isrEl1Value (e3State .el3 e3PendingScr) &&& isrABit) = 0 := by
  decide +kernel

theorem e3dse_target_matrix :
    let t := delegatedSerrorTargetOf
    t (e3State .el1 e3PendingScr) = .toEl1 ∧
    t (e3State .el1 e3PendingScr (a := true)) = .masked ∧
    t (e3State .el1 e3PendingScr hcrAmoBit (a := true)) = .toEl2 ∧
    t (e3State .el1 e3PendingScr hcrAmoBit) = .toEl2 ∧
    t (e3State .el1 (e3PendingScr ||| scrHxenBit) 0 hcrxTmeaBit
      (a := true)) = .toEl2 ∧
    t (e3State .el0 e3PendingScr) = .toEl1 ∧
    t (e3State .el0 e3PendingScr (a := true)) = .masked ∧
    t (e3State .el0 (e3PendingScr ||| scrHxenBit) 0 hcrxTmeaBit
      (a := true)) = .toEl2 ∧
    t (e3State .el0 e3PendingScr (hcrE2hBit ||| hcrTgeBit)) = .toEl2 ∧
    t (e3State .el0 e3PendingScr (hcrE2hBit ||| hcrTgeBit)
      (a := true)) = .masked ∧
    t (e3State .el2 e3PendingScr) = .masked ∧
    t (e3State .el2 e3PendingScr hcrAmoBit) = .toEl2 ∧
    t (e3State .el2 e3PendingScr hcrAmoBit (a := true)) = .masked ∧
    t (e3State .el3 e3PendingScr) = .masked := by
  decide +kernel

theorem e3dse_delivery_and_masking :
    let base (el : ExceptionLevel) (scr : UInt64) (hcr : UInt64 := 0)
        (a : Bool := false) := e3State el scr hcr 0 a
    let rEl1 := deliverPendingDelegatedSerror (base .el1 e3PendingScr)
    let rEl0 := deliverPendingDelegatedSerror (base .el0 e3PendingScr)
    let rEl1El2 := deliverPendingDelegatedSerror
      (base .el1 e3PendingScr hcrAmoBit)
    let rEl2 := deliverPendingDelegatedSerror
      (base .el2 e3PendingScr hcrAmoBit)
    let rMasked := deliverPendingDelegatedSerror
      (base .el1 e3PendingScr 0 (a := true))
    let rNoPending := deliverPendingDelegatedSerror
      (base .el1 (scrEnDseBit ||| scrEaBit))
    let rEl3 := deliverPendingDelegatedSerror (base .el3 e3PendingScr)
    rEl1.sys.currentEl = .el1 ∧
    rEl1.cpu.pc = 0x400380 ∧
    rEl1.sys.elrEl1 = 0x2000 ∧
    rEl1.sys.esrEl1 = 0 ∧
    rEl1.sys.pstate.a = true ∧
    (rEl1.sys.scrEl3 &&& scrDseBit) = 0 ∧
    (rEl1.sys.scrEl3 &&& scrEnDseBit) ≠ 0 ∧
    rEl0.sys.currentEl = .el1 ∧
    rEl0.cpu.pc = 0x400580 ∧
    rEl0.sys.elrEl1 = 0x2000 ∧
    (rEl0.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rEl1El2.sys.currentEl = .el2 ∧
    rEl1El2.cpu.pc = 0x800580 ∧
    rEl1El2.sys.elrEl2 = 0x2000 ∧
    (rEl1El2.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rEl2.sys.currentEl = .el2 ∧
    rEl2.cpu.pc = 0x800380 ∧
    rEl2.sys.elrEl2 = 0x2000 ∧
    (rEl2.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rMasked.sys.currentEl = .el1 ∧
    rMasked.cpu.pc = 0x2000 ∧
    rMasked.sys.elrEl1 = 0 ∧
    (rMasked.sys.scrEl3 &&& scrDseBit) ≠ 0 ∧
    rNoPending.sys.currentEl = .el1 ∧
    rNoPending.cpu.pc = 0x2000 ∧
    rNoPending.sys.elrEl1 = 0 ∧
    rEl3.sys.currentEl = .el3 ∧
    rEl3.cpu.pc = 0x2000 ∧
    rEl3.sys.elrEl3 = 0 ∧
    (rEl3.sys.scrEl3 &&& scrDseBit) ≠ 0 := by
  native_decide

theorem e3dse_esb_operation :
    let masked := e3State .el1 e3PendingScr 0 0 true
    let unmasked := e3State .el1 e3PendingScr
    (esbOperation masked).sys.scrEl3 &&& scrDseBit = 0 ∧
    (esbOperation unmasked).sys.scrEl3 &&& scrDseBit ≠ 0 ∧
    ((esbOperation unmasked).sys.scrEl3 &&& scrEnDseBit) ≠ 0 := by
  decide +kernel

theorem e3dse_step_esb_and_delivery :
    let memEsb := Memory.zero.write32 0x2000 esbEncoding
    let memNop := Memory.zero.write32 0x2000 (encode .nop)
    let withMem (m : MachineState) (mem : Memory) : MachineState :=
      { m with cpu := { m.cpu with mem := mem } }
    let run (m : MachineState) : MachineState :=
      match stepSystemWithSysRegs m with
      | .running m' => m'
      | _ => {}
    let rEsbMasked := run (withMem
      (e3State .el1 e3PendingScr 0 0 true) memEsb)
    let rNopMasked := run (withMem
      (e3State .el1 e3PendingScr 0 0 true) memNop)
    let rEsbUnmasked := run (withMem (e3State .el1 e3PendingScr) memEsb)
    let rEsbEl2 := run (withMem
      (e3State .el1 e3PendingScr hcrAmoBit) memEsb)
    let rVirtualPriority := run (withMem
      (e3State .el1 e3PendingScr (hcrAmoBit ||| hcrVseBit)) memNop)
    rEsbMasked.sys.currentEl = .el1 ∧
    rEsbMasked.cpu.pc = 0x2004 ∧
    rEsbMasked.sys.elrEl1 = 0 ∧
    (rEsbMasked.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rNopMasked.sys.currentEl = .el1 ∧
    rNopMasked.cpu.pc = 0x2004 ∧
    (rNopMasked.sys.scrEl3 &&& scrDseBit) ≠ 0 ∧
    rEsbUnmasked.sys.currentEl = .el1 ∧
    rEsbUnmasked.cpu.pc = 0x400380 ∧
    rEsbUnmasked.sys.elrEl1 = 0x2004 ∧
    (rEsbUnmasked.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rEsbEl2.sys.currentEl = .el2 ∧
    rEsbEl2.cpu.pc = 0x800580 ∧
    rEsbEl2.sys.elrEl2 = 0x2004 ∧
    (rEsbEl2.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rVirtualPriority.sys.currentEl = .el1 ∧
    rVirtualPriority.cpu.pc = 0x400380 ∧
    rVirtualPriority.sys.elrEl1 = 0x2004 ∧
    (rVirtualPriority.sys.scrEl3 &&& scrDseBit) ≠ 0 := by
  native_decide
