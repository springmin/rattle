-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Virtual and delegated SError exception syndrome wiring:
    VSESR_EL2/VSESR_EL3[24:0] reported in ESR_ELx on delivery, and clearing
    of the corresponding pending source (HCR_EL2.VSE / SCR_EL3.DSE) when a
    virtual or delegated SError is taken. -/

theorem delegated_serror_delivery_reports_vsesr_el3 :
    let mEl1 : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
                 scrEl3 := scrEnDseBit ||| scrEaBit ||| scrDseBit,
                 fgt2 := { vsesrEl3 := 0x1ABCD },
                 vbarEl1 := 0x400000 } }
    let rEl1 := deliverPendingDelegatedSerror mEl1
    let mEl2 : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el2, pstate := { el := .el2, spSel := true },
                 hcrEl2 := hcrAmoBit,
                 scrEl3 := scrEnDseBit ||| scrEaBit ||| scrDseBit,
                 fgt2 := { vsesrEl3 := 0x1ABCD },
                 vbarEl2 := 0x800000 } }
    let rEl2 := deliverPendingDelegatedSerror mEl2
    rEl1.sys.currentEl = .el1 ∧
    rEl1.sys.esrEl1 = 0x1ABCD ∧
    (rEl1.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rEl2.sys.currentEl = .el2 ∧
    rEl2.sys.esrEl2 = 0x1ABCD ∧
    (rEl2.sys.scrEl3 &&& scrDseBit) = 0 := by
  native_decide

theorem virtual_serror_delivery_reports_vsesr_el2_and_clears_vse :
    let m : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, spSel := true, a := false },
                 hcrEl2 := hcrAmoBit ||| hcrVseBit,
                 fgt2 := { vsesrEl2 := 0x12345 },
                 vbarEl1 := 0x400000 } }
    let r := deliverPendingVirtualInterrupt m
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400380 ∧
    r.sys.esrEl1 = 0x12345 ∧
    (r.sys.hcrEl2 &&& hcrVseBit) = 0 ∧
    r.sys.pstate.a = true := by
  native_decide

theorem virt_machine_serror_uses_vsesr_el2_and_clears_vse :
    let v : VirtMachineState :=
      { host :=
          { cpu := { pc := 0x400000 }
            sys := { currentEl := .el1,
                     pstate := { el := .el1, spSel := true, a := false },
                     hcrEl2 := hcrVseBit,
                     fgt2 := { vsesrEl2 := 0x5678 },
                     vbarEl1 := 0x500000 } }
        el2 :=
          { hcrEl2 := hcrVseBit ||| hcrVmBit ||| hcrAmoBit,
            inGuest := true } }
    let v' := v.deliverPendingIrq
    v'.host.sys.currentEl = .el1 ∧
    v'.host.cpu.pc = 0x500380 ∧
    v'.host.sys.esrEl1 = 0x5678 ∧
    (v'.host.sys.hcrEl2 &&& hcrVseBit) = 0 ∧
    (v'.el2.hcrEl2 &&& hcrVseBit) = 0 ∧
    v'.host.sys.pstate.a = true := by
  native_decide
