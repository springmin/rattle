-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.VSE virtual SError injection into a guest. -/

def virtSerrorState (masked : Bool) (vse : Bool) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000 }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, spSel := true, a := masked, i := true, f := true },
                 vbarEl1 := 0x500000 } }
    el2 :=
      { hcrEl2 := (if vse then hcrVseBit else 0) ||| hcrVmBit ||| hcrAmoBit, inGuest := true } }

theorem hcr_vse_bit_and_helpers :
    hcrVseBit = 256 ∧
    (({ hcrEl2 := 0 } : El2State).forceVirtualSerror).hasForcedVirtualSerror = true ∧
    (({ hcrEl2 := 0 } : El2State).forceVirtualSerror).hasForcedVirtualIrq = false ∧
    (({ hcrEl2 := 0 } : El2State).forceVirtualSerror).hcrEl2 = 256 := by
  decide +kernel

theorem virt_serror_injected_when_unmasked :
    let v := virtSerrorState false true
    let v' := v.deliverPendingIrq
    v'.host.sys.currentEl = .el1 ∧
    v'.host.cpu.pc = 0x500380 ∧
    v'.host.sys.pstate.a = true ∧
    v'.host.sys.pstate.el = .el1 := by
  decide +kernel

theorem virt_serror_masked_stays_pending :
    let v := virtSerrorState true true
    let v' := v.deliverPendingIrq
    v'.host.cpu.pc = 0x400000 ∧
    v'.host.sys.pstate.a = true ∧
    v'.el2.hcrEl2 &&& hcrVseBit != 0 := by
  decide +kernel

theorem virt_serror_absent_no_injection :
    let v := virtSerrorState false false
    let v' := v.deliverPendingIrq
    v'.host.cpu.pc = 0x400000 ∧
    v'.host.sys.pstate.a = false := by
  decide +kernel

theorem virt_serror_force_helper :
    let v := (virtSerrorState true false).forceVirtualSerror
    v.el2.hasForcedVirtualSerror = true ∧
    v.deliverPendingIrq.host.cpu.pc = 0x400000 := by
  decide +kernel
