-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_NMI GICv3 superpriority support: GICD_INMIR/GICR_INMIR0 NMI
    attributes, GICD_TYPER.NMI, ICC_NMIAR1_EL1/ISR_EL1 encodings and
    access rules, NMI selection/acknowledge, ISR_EL1 superpriority bits,
    HCRX_EL2.VINMI/VFNMI virtual NMI delivery, and ICH_LR_EL2.NMI with
    ICV_NMIAR1_EL1/ICV_IAR1_EL1 behavior. -/

abbrev msrAllintG (imm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.msrPstateImm .allint imm)))

theorem nmi_gic_encodings :
    encode (.mrs (x 0) .isrEl1) = 0xD538C100 ∧
    encode (.mrs (x 1) .iccNmiar1El1) = 0xD538C9A1 ∧
    decode? 0xD538C100 = some (.mrs (x 0) .isrEl1) ∧
    decode? 0xD538C9A1 = some (.mrs (x 1) .iccNmiar1El1) ∧
    sysRegClass .isrEl1 = .el1 ∧
    sysRegClass .iccNmiar1El1 = .el1 ∧
    intidNmi = 1022 ∧ intidSpurious = 1023 ∧
    gicdTyperNmiBit = (1 : UInt64) <<< 9 ∧
    gicdInmirOffset = 0xF80 ∧ gicrInmir0Offset = 0x10F80 ∧
    ichLrNmiBit = (1 : UInt64) <<< 59 ∧
    iccRprNmiBit = (1 : UInt64) <<< 63 ∧
    isrIsBit = (1 : UInt64) <<< 10 ∧ isrFsBit = (1 : UInt64) <<< 9 ∧
    isrABit = (1 : UInt64) <<< 8 ∧ isrIBit = (1 : UInt64) <<< 7 ∧
    isrFBit = (1 : UInt64) <<< 6 ∧
    hcrxVinmiBit = (1 : UInt64) <<< 7 ∧
    hcrxVfnmiBit = (1 : UInt64) <<< 8 := by
  decide +kernel

theorem nmi_gic_inmir_registers :
    let g0 : GicState := {}
    let g1 := g0.gicrWrite 0x10F80 0x80
    let g2 := g1.gicdWrite 0xF84 0x400
    let g3 := g2.gicdWrite 0xF84 0
    g0.gicdRead 0x4 = 0x200 ∧
    g0.gicrRead 0x10F80 = 0 ∧ g0.nmiMask = 0 ∧
    g1.gicrRead 0x10F80 = 0x80 ∧ g1.nmiMask = gicBit 7 ∧
    g1.isNmi 7 ∧ !g1.isNmi 8 ∧
    g2.gicdRead 0xF80 = 0x80 ∧ g2.gicdRead 0xF84 = 0x400 ∧
    g2.nmiMask = gicBit 7 ||| gicBit 42 ∧ g2.isNmi 42 ∧
    g3.isNmi 42 = false ∧ g3.nmiMask = gicBit 7 ∧
    (g1.setNmi 7 false).nmiMask = 0 := by
  decide +kernel

theorem gic_nmi_selection_and_ack :
    let g0 : GicState :=
      ({} : GicState).setPriority 7 0x20 |>.setPriority 42 0x80
        |>.setNmi 42 true |>.raiseIrq 7 |>.raiseIrq 42
    let gMasked := { g0 with priorityMask := 0x00 }
    let (iarIrq, gIar) := g0.acknowledge
    let (nmiIrq, gNmi) := g0.acknowledgeNmi
    let (nmiIrqMasked, gNmiMasked) := gMasked.acknowledgeNmi
    g0.pendingIrq? = some 7 ∧ g0.pendingNmi? = some 42 ∧
    g0.pendingGroup1Irq? = some 7 ∧
    gMasked.pendingIrq? = none ∧ gMasked.pendingNmi? = some 42 ∧
    iarIrq = some 7 ∧ (gIar.active &&& gicBit 7) ≠ 0 ∧
    (gIar.pendingNmi? = some 42) ∧
    nmiIrq = some 42 ∧ gNmi.pendingNmi? = none ∧
    (gNmi.active &&& gicBit 42) ≠ 0 ∧ gNmi.lastAck = 42 ∧
    gNmi.pendingIrq? = some 7 ∧
    nmiIrqMasked = some 42 ∧ gNmiMasked.active &&& gicBit 42 ≠ 0 ∧
    (({ gNmi with priorityMask := 0xFF } : GicState).active) = gicBit 42 := by
  decide +kernel

theorem nmi_gic_register_access_rules :
    let mEl0 : MachineState :=
      { cpu := { pc := 0x2000 },
        sys := { currentEl := .el0, pstate := { el := .el0 },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
    let mNmi0 : MachineState :=
      { cpu := { pc := 0x2000 },
        sys := { currentEl := .el1, pstate := { el := .el1 },
                 sctlrEl1 := 0, vbarEl1 := 0x400000 } }
    let mNmi1 : MachineState :=
      { mNmi0 with sys := { mNmi0.sys with sctlrEl1 := sctlrNmiBit } }
    let mEl2Nmi0 : MachineState :=
      { mNmi0 with sys := { mNmi0.sys with currentEl := .el2,
                                           pstate := { el := .el2 }, sctlrEl2 := 0 } }
    let mEl2Nmi1 : MachineState :=
      { mEl2Nmi0 with sys := { mEl2Nmi0.sys with sctlrEl2 := sctlrNmiBit } }
    let mEl3Nmi1 : MachineState :=
      { mNmi0 with sys := { mNmi0.sys with currentEl := .el3,
                                           pstate := { el := .el3 },
                                           sctlrEl3 := sctlrNmiBit } }
    (trapSysRegAccess mEl0 ({} : State) .isrEl1 false (x 0)).map
        (fun m => m.sys.esrEl1) = some esrForUndefinedInstruction ∧
    (trapSysRegAccess mEl0 ({} : State) .iccNmiar1El1 false (x 1)).map
        (fun m => m.sys.esrEl1) = some esrForUndefinedInstruction ∧
    (trapSysRegAccess mNmi0 ({} : State) .iccNmiar1El1 false (x 1)).map
        (fun m => m.sys.esrEl1) = some esrForUndefinedInstruction ∧
    trapSysRegAccess mNmi0 ({} : State) .isrEl1 false (x 0) = none ∧
    trapSysRegAccess mNmi1 ({} : State) .iccNmiar1El1 false (x 0) = none ∧
    (trapSysRegAccess mEl2Nmi0 ({} : State) .iccNmiar1El1 false (x 0)).map
        (fun m => m.sys.esrEl2) = some esrForUndefinedInstruction ∧
    trapSysRegAccess mEl2Nmi1 ({} : State) .iccNmiar1El1 false (x 0) = none ∧
    trapSysRegAccess mEl3Nmi1 ({} : State) .iccNmiar1El1 false (x 0) = none := by
  decide +kernel

abbrev runSysN : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => runSysN n m'
      | _ => m

theorem nmi_gic_step_programs :
    let g0 : GicState :=
      (({} : GicState).setPriority 7 0x20).setNmi 42 true
        |>.raiseIrq 7 |>.raiseIrq 42
    let mk (mem : Memory) (gic : GicState) : MachineState :=
      { cpu := { pc := 0x2000, mem := mem }, gic := gic
        sys := { currentEl := .el1, pstate := { el := .el1, allint := true },
                 sctlrEl1 := sctlrNmiBit,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
    let memA := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .isrEl1))
    let memA := memA.write32 0x2004 (encode (.mrs (x 1) .iccIar1El1))
    let memA := memA.write32 0x2008 (encode (.mrs (x 2) .iccNmiar1El1))
    let memA := memA.write32 0x200C (encode (.mrs (x 3) .isrEl1))
    let memA := memA.write32 0x2010 (encode (.nop))
    let r := runSysN 5 (mk memA g0)
    let memB := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .iccIar1El1))
    let memB := memB.write32 0x2004 (encode (.mrs (x 1) .iccNmiar1El1))
    let memB := memB.write32 0x2008 (encode (.nop))
    let m0B := mk memB g0
    let r1 := runSysN 1 m0B
    let r2 := runSysN 2 m0B
    let r3 := runSysN 3 m0B
    r.cpu.getReg (x 0) = isrIsBit ||| isrIBit ∧
    r.cpu.getReg (x 1) = UInt64.ofNat intidNmi ∧
    r.cpu.getReg (x 2) = 42 ∧
    r.cpu.getReg (x 3) = isrIBit ∧
    r.cpu.pc = 0x2014 ∧
    r.gic.pendingNmi? = none ∧
    (r.gic.active &&& gicBit 42) ≠ 0 ∧
    (r.gic.active &&& gicBit 7) = 0 ∧
    r.gic.pending = gicBit 7 ∧
    r1.cpu.getReg (x 0) = UInt64.ofNat intidNmi ∧
    r1.gic.pendingNmi? = some 42 ∧
    r1.gic.active = 0 ∧
    r2.cpu.getReg (x 1) = 42 ∧
    r2.gic.pendingNmi? = none ∧
    r2.gic.pending = gicBit 7 ∧
    r3.cpu.pc = 0x200C := by
  native_decide

abbrev nmiGicState (el : ExceptionLevel) (sctlr1 : UInt64) (hcr : UInt64)
    (hcrx : UInt64) (scr : UInt64) (allint spSel i f a : Bool)
    (gic : GicState) : MachineState :=
  { cpu := { pc := 0x1000, mem := Memory.zero.write32 0x1000 (encode .nop) }
    gic := gic
    sys := { currentEl := el,
             pstate := { el := el, allint := allint, spSel := spSel,
                         i := i, f := f, a := a },
             hcrEl2 := hcr, hcrxEl2 := hcrx, scrEl3 := scr,
             sctlrEl1 := sctlr1,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem nmi_physical_superpriority_masking :
    let gNmi : GicState := ({} : GicState).raiseNmiIrq 42
    let gNorm : GicState := ({} : GicState).raiseIrq 7
    let a := deliverPendingIrq
      (nmiGicState .el1 sctlrNmiBit 0 0 0 false false true false false gNmi)
    let b := deliverPendingIrq
      (nmiGicState .el1 sctlrNmiBit 0 0 0 true false true false false gNmi)
    let c := deliverPendingIrq
      (nmiGicState .el1 (sctlrNmiBit ||| sctlrSpintmaskBit) 0 0 0
        false true true false false gNmi)
    let d := deliverPendingIrq
      (nmiGicState .el1 0 0 0 0 false false true false false gNmi)
    let e := deliverPendingIrq
      (nmiGicState .el1 0 0 0 0 false false false false false gNmi)
    let f := deliverPendingIrq
      (nmiGicState .el1 sctlrNmiBit 0 0 0 false false true false false gNorm)
    let g := deliverPendingIrq
      (nmiGicState .el0 sctlrNmiBit 0 0 0 false false true false false gNmi)
    a.sys.currentEl = .el1 ∧ a.cpu.pc = 0x400080 ∧
    a.sys.elrEl1 = 0x1000 ∧ a.sys.pstate.i = true ∧
    a.gic.pendingNmi? = none ∧ (a.gic.active &&& gicBit 42) ≠ 0 ∧
    b.cpu.pc = 0x1000 ∧ b.gic.pendingNmi? = some 42 ∧ b.gic.active = 0 ∧
    c.cpu.pc = 0x1000 ∧ c.gic.pendingNmi? = some 42 ∧
    d.cpu.pc = 0x1000 ∧ d.gic.pendingNmi? = some 42 ∧ d.gic.active = 0 ∧
    e.cpu.pc = 0x400080 ∧ e.sys.currentEl = .el1 ∧
    f.cpu.pc = 0x1000 ∧ f.gic.pendingIrq? = some 7 ∧ f.gic.active = 0 ∧
    g.cpu.pc = 0x400480 ∧ g.sys.currentEl = .el1 ∧
    (g.gic.active &&& gicBit 42) ≠ 0 := by
  native_decide

theorem nmi_isr_el1_reporting :
    let gEmpty : GicState := {}
    let gNmi : GicState := ({} : GicState).raiseNmiIrq 42
    let gNorm : GicState := ({} : GicState).raiseIrq 7
    let gNmiActive : GicState := (gNmi.acknowledgeNmi).2
    let mk (hcr hcrx scr : UInt64) (gic : GicState) : MachineState :=
      nmiGicState .el1 sctlrNmiBit hcr hcrx scr false false false false false gic
    let mPhysNmi := mk 0 0 0 gNmi
    let mPhysNorm := mk 0 0 0 gNorm
    let mPhysNone := mk 0 0 0 ({} : GicState)
    let mVirtIrqNmi := mk (hcrImoBit ||| hcrViBit) hcrxVinmiBit scrHxenBit gEmpty
    let mVirtIrqNoHcrx := mk (hcrImoBit ||| hcrViBit) 0 scrHxenBit gEmpty
    let mVirtVgicNmi := mk (hcrImoBit ||| hcrViBit) 0 scrHxenBit gNmi
    let mVirtFiqNmi := mk (hcrFmoBit ||| hcrVfBit) hcrxVfnmiBit scrHxenBit gEmpty
    let mVirtFiqNoHcrx := mk (hcrFmoBit ||| hcrVfBit) 0 scrHxenBit gEmpty
    let mVirtSerr := mk (hcrAmoBit ||| hcrVseBit) 0 scrHxenBit gEmpty
    readSysReg mPhysNmi .isrEl1 = isrIsBit ||| isrIBit ∧
    readSysReg mPhysNorm .isrEl1 = isrIBit ∧
    readSysReg mPhysNone .isrEl1 = 0 ∧
    readSysReg
      (mk (hcrImoBit ||| hcrViBit) hcrxVinmiBit scrHxenBit gNmi)
      .iccHppir1El1 = UInt64.ofNat intidNmi ∧
    readSysReg mPhysNmi .iccRprEl1 = 0xFF ∧
    readSysReg (mk 0 0 0 gNmiActive) .iccRprEl1 = iccRprNmiBit ||| 0x80 ∧
    readSysReg mVirtIrqNmi .isrEl1 = isrIsBit ||| isrIBit ∧
    readSysReg mVirtIrqNoHcrx .isrEl1 = isrIBit ∧
    readSysReg mVirtVgicNmi .isrEl1 = isrIsBit ||| isrIBit ∧
    readSysReg mVirtFiqNmi .isrEl1 = isrFsBit ||| isrFBit ∧
    readSysReg mVirtFiqNoHcrx .isrEl1 = isrFBit ∧
    readSysReg mVirtSerr .isrEl1 = isrABit := by
  native_decide

theorem nmi_virtual_superpriority_masking :
    let virtIrq := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrImoBit ||| hcrViBit)
        hcrxVinmiBit scrHxenBit false false true false false {})
    let virtIrqAllint := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrImoBit ||| hcrViBit)
        hcrxVinmiBit scrHxenBit true false true false false {})
    let virtIrqNoHcrx := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrImoBit ||| hcrViBit)
        0 scrHxenBit false false true false false {})
    let virtIrqNoHxen := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrImoBit ||| hcrViBit)
        hcrxVinmiBit 0 false false true false false {})
    let virtIrqNoNmi := deliverPendingVirtualInterrupt
      (nmiGicState .el1 0 (hcrImoBit ||| hcrViBit)
        hcrxVinmiBit scrHxenBit false false true false false {})
    let virtFiq := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrFmoBit ||| hcrVfBit)
        hcrxVfnmiBit scrHxenBit false false false true false {})
    let virtFiqAllint := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrFmoBit ||| hcrVfBit)
        hcrxVfnmiBit scrHxenBit true false false true false {})
    let virtFiqNoHcrx := deliverPendingVirtualInterrupt
      (nmiGicState .el1 sctlrNmiBit (hcrFmoBit ||| hcrVfBit)
        0 scrHxenBit false false false true false {})
    virtIrq.cpu.pc = 0x400080 ∧ virtIrq.sys.currentEl = .el1 ∧
    virtIrq.sys.pstate.i = true ∧
    virtIrqAllint.cpu.pc = 0x1000 ∧ virtIrqAllint.sys.pstate.i = true ∧
    virtIrqNoHcrx.cpu.pc = 0x1000 ∧ virtIrqNoHcrx.sys.pstate.i = true ∧
    virtIrqNoHxen.cpu.pc = 0x1000 ∧ virtIrqNoNmi.cpu.pc = 0x1000 ∧
    virtFiq.cpu.pc = 0x400100 ∧ virtFiq.sys.currentEl = .el1 ∧
    virtFiq.sys.pstate.f = true ∧
    virtFiqAllint.cpu.pc = 0x1000 ∧
    virtFiqNoHcrx.cpu.pc = 0x1000 ∧ virtFiqNoHcrx.sys.pstate.f = true := by
  native_decide

theorem vgic_lr_nmi_roundtrip_and_ack :
    let lr : VgicListReg :=
      { vintid := 42, priority := 0x40, nmi := true,
        state := lrStatePendingBit }
    let raw := vgicListRegToRaw lr
    let lr2 := vgicListRegOfRaw raw
    let g0 := ({} : GicState).writeListReg 0 lr
    let gNorm := ({} : GicState).injectListIrq 0 7
    let gMixed := gNorm.writeListReg 1 lr
    (raw &&& ichLrNmiBit) = ichLrNmiBit ∧
    lr2.nmi = true ∧ lr2.vintid = 42 ∧ lr2.state = lrStatePendingBit ∧
    (vgicListRegOfRaw 0).nmi = false ∧
    g0.pendingNmiListIrq?.map (fun (idx, l) => (idx, l.vintid)) = some (0, 42) ∧
    g0.pendingListIrq? = none ∧
    g0.guestHppir1? = some intidNmi ∧
    gNorm.pendingNmiListIrq? = none ∧
    gNorm.pendingListIrq?.map (fun (idx, l) => (idx, l.vintid)) = some (0, 7) ∧
    gMixed.pendingNmiListIrq?.map (fun (idx, l) => (idx, l.vintid)) = some (1, 42) ∧
    gMixed.pendingListIrq?.map (fun (idx, l) => (idx, l.vintid)) = some (0, 7) ∧
    gMixed.guestAcknowledgeNmi.2.activeListIrq? = some 42 ∧
    gMixed.guestAcknowledgeNmi.2.pendingNmiListIrq? = none ∧
    gMixed.guestAcknowledgeNmi.2.pendingListIrq?.map (fun (_, l) => l.vintid) = some 7 ∧
    gMixed.guestAcknowledge.2.activeListIrq? = some 7 := by
  decide +kernel

def virtNmiBase (hostGic : GicState) (sctlr1 hcr hcrx : UInt64)
    (allint i : Bool) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1000, mem := Memory.zero.write32 0x1000 (encode .nop) }
        gic := hostGic
        sys := { currentEl := .el1,
                 pstate := { el := .el1, allint := allint, i := i },
                 scrEl3 := scrHxenBit, hcrxEl2 := hcrx, sctlrEl1 := sctlr1,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
    el2 := { hcrEl2 := hcr, vbarEl2 := 0x800000, inGuest := true }
    vgic := hostGic }

theorem virt_vgic_nmi_delivery_and_isr :
    let gNmi : GicState := ({} : GicState).raiseNmiIrq 42
    let mUnmasked := virtNmiBase gNmi sctlrNmiBit hcrImoBit 0 false true
    let deliv := mUnmasked.deliverPendingIrq
    let mAllint := virtNmiBase gNmi sctlrNmiBit hcrImoBit 0 true true
    let mNoNmi := virtNmiBase gNmi 0 hcrImoBit 0 false true
    let mLr := virtNmiBase
      (({} : GicState).writeListReg 0
        { vintid := 42, priority := 0x40, nmi := true,
          state := lrStatePendingBit })
      sctlrNmiBit hcrImoBit 0 false true
    let delivLr := mLr.deliverPendingIrq
    let rPr := vgicListRegToRaw
      { vintid := 42, priority := 0x40, nmi := true, state := lrStatePendingBit }
    let memIar := Memory.zero.write32 0x1000 (encode (.mrs (x 0) .iccIar1El1))
    let memIar := memIar.write32 0x1004 (encode (.mrs (x 1) .iccNmiar1El1))
    let memIar := memIar.write32 0x1008 (encode (.mrs (x 2) .isrEl1))
    let vCode := virtNmiBase gNmi sctlrNmiBit hcrImoBit 0 false false
    let vCode' := { vCode with
      host := { vCode.host with cpu :=
        { vCode.host.cpu with mem := memIar } } }
    let stepV (v : VirtMachineState) : VirtMachineState :=
      match vstepInner v with
      | .running v' => v'
      | _ => v
    let s1 := stepV vCode'
    let s2 := stepV s1
    let s3 := stepV s2
    let memNmi := Memory.zero.write32 0x1000 (encode (.mrs (x 0) .iccNmiar1El1))
    let memNmi := memNmi.write32 0x1004 (encode (.mrs (x 1) .isrEl1))
    let vNmiCode := virtNmiBase
      (({} : GicState).writeListReg 0
        { vintid := 42, priority := 0x40, nmi := true,
          state := lrStatePendingBit })
      sctlrNmiBit hcrImoBit 0 false false
    let vNmiCode' := { vNmiCode with
      host := { vNmiCode.host with cpu :=
        { vNmiCode.host.cpu with mem := memNmi } } }
    let n1 := stepV vNmiCode'
    let n2 := stepV n1
    deliv.host.cpu.pc = 0x400080 ∧ deliv.host.sys.currentEl = .el1 ∧
    deliv.vgic.pendingNmi? = none ∧
    (deliv.vgic.active &&& gicBit 42) ≠ 0 ∧
    mAllint.deliverPendingIrq.host.cpu.pc = 0x1000 ∧
    mNoNmi.deliverPendingIrq.host.cpu.pc = 0x1000 ∧
    (rPr &&& ichLrNmiBit) = ichLrNmiBit ∧
    (mLr.vgic.activeListIrq? = none) ∧
    delivLr.host.cpu.pc = 0x400080 ∧
    delivLr.vgic.activeListIrq? = some 42 ∧
    s1.host.cpu.getReg (x 0) = UInt64.ofNat intidNmi ∧
    s1.vgic.pendingNmi? = some 42 ∧
    s2.host.cpu.getReg (x 1) = 42 ∧
    s2.vgic.pendingNmi? = none ∧
    (s2.vgic.active &&& gicBit 42) ≠ 0 ∧
    s3.host.cpu.getReg (x 2) = 0 ∧
    n1.host.cpu.getReg (x 0) = 42 ∧
    n1.vgic.activeListIrq? = some 42 ∧
    n2.host.cpu.getReg (x 1) = 0 := by
  native_decide

theorem nmi_virt_forced_superpriority_delivery :
    let mk (i f : Bool) (hcr hcrx : UInt64) : VirtMachineState :=
      { host :=
          { cpu := { pc := 0x1000,
                     mem := Memory.zero.write32 0x1000 (encode .nop) }
            sys := { currentEl := .el1,
                     pstate := { el := .el1, i := i, f := f },
                     scrEl3 := scrHxenBit, hcrxEl2 := hcrx,
                     sctlrEl1 := sctlrNmiBit,
                     vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
        el2 := { hcrEl2 := hcr, vbarEl2 := 0x800000, inGuest := true }
        vgic := {} }
    let irq := (mk true false (hcrImoBit ||| hcrViBit) hcrxVinmiBit).deliverPendingIrq
    let irqNoNmi := (mk true false (hcrImoBit ||| hcrViBit) 0).deliverPendingIrq
    let fiq := (mk false true (hcrFmoBit ||| hcrVfBit) hcrxVfnmiBit).deliverPendingIrq
    let fiqNoNmi := (mk false true (hcrFmoBit ||| hcrVfBit) 0).deliverPendingIrq
    irq.host.cpu.pc = 0x400080 ∧ irq.host.sys.currentEl = .el1 ∧
    irqNoNmi.host.cpu.pc = 0x1000 ∧
    fiq.host.cpu.pc = 0x400100 ∧ fiq.host.sys.currentEl = .el1 ∧
    fiqNoNmi.host.cpu.pc = 0x1000 := by
  native_decide

/-! FEAT_GICv3_NMI Non-maskable LPI and vLPI attributes. -/

theorem lpi_vlpi_nmi_config_table_roundtrip :
    let g := ({} : GicState).setLpiConfig 8192 true 0x80 true
    let gW : GicState := { g with gicrPropbaser := 0x500000 }
    let mem := gW.writeLpiConfigTable Memory.zero
    let gL : GicState := { ({} : GicState) with gicrPropbaser := 0x500000 }
    let gLoaded := gL.loadLpiConfig mem 8192
    let gNorm := ({} : GicState).setLpiConfig 8192 true 0x80 false
    lpiConfigByte { intid := 8192, enabled := true, priority := 0x80, nmi := true } =
        0x83 ∧
    lpiConfigByte { intid := 8192, enabled := true, priority := 0x80, nmi := false } =
        0x81 ∧
    (g.lpiEntry? 8192).map (fun e => (e.enabled, e.priority, e.nmi)) =
        some (true, 0x80, true) ∧
    mem.read8 0x500000 = 0x83 ∧
    (gLoaded.lpiEntry? 8192).map (fun e => (e.enabled, e.priority, e.nmi)) =
        some (true, 0x80, true) ∧
    (gNorm.lpiEntry? 8192).map (fun e => e.nmi) = some false ∧
    let gv : GicState := { ({} : GicState) with gicrVpropbaser := 0x520000 ||| 15 }
    let gvSet := gv.setVlpiConfig 3 8192 true 0x40 true
    let memV := gvSet.writeVlpiConfigTable Memory.zero
    let gvLoaded := gv.loadVlpiConfig memV 3 8192
    vlpiConfigByte { vpeId := 3, intid := 8192, enabled := true,
                     priority := 0x40, nmi := true } = 0x43 ∧
    memV.read8 0x520000 = 0x43 ∧
    (gvLoaded.vlpiEntry? 3 8192).map (fun e => (e.enabled, e.priority, e.nmi)) =
        some (true, 0x40, true) := by
  native_decide

theorem lpi_nmi_selection_ack_eoi_and_registers :
    let g0 : GicState :=
      ({} : GicState).setLpiConfig 8192 true 0x80 true |>.raiseLpi 8192
        |>.setLpiConfig 8193 true 0x40 true |>.raiseLpi 8193
        |>.setLpiConfig 8194 true 0x20 false |>.raiseLpi 8194
    let (a1, g1) := g0.acknowledgeNmi
    let g1e := g1.eoi 8193
    let (a2, g2) := g1e.acknowledgeNmi
    let g2d := g2.deactivate 8192
    let mNmi := nmiGicState .el1 sctlrNmiBit 0 0 0 false false true false false g0
    let mAct := { mNmi with gic := g1 }
    let mDg := { mNmi with gic := g2d }
    g0.pendingLpi? = some 8194 ∧
    g0.pendingNmiLpi? = some 8193 ∧
    g0.pendingNmi? = some 8193 ∧
    a1 = some 8193 ∧ g1.activeNmi = true ∧
    (g1.lpiEntry? 8193).map (fun e => (e.pending, e.active)) =
        some (false, true) ∧
    g1.pendingNmi? = some 8192 ∧
    g1e.activeNmi = false ∧ g1e.pendingNmi? = some 8192 ∧
    a2 = some 8192 ∧ g2.activeNmi = true ∧
    g2d.activeNmi = false ∧
    (g2d.lpiEntry? 8192).map (fun e => e.active) = some false ∧
    g1e.pendingLpi? = some 8194 ∧
    readSysReg mNmi .isrEl1 = isrIsBit ||| isrIBit ∧
    readSysReg mNmi .iccHppir1El1 = UInt64.ofNat intidNmi ∧
    readSysReg mNmi .iccRprEl1 = 0xFF ∧
    readSysReg mAct .iccRprEl1 = iccRprNmiBit ||| 0xFF ∧
    readSysReg mDg .iccRprEl1 = 0xFF := by
  native_decide

theorem lpi_nmi_system_program_and_eoir_dir :
    let g0 : GicState :=
      ({} : GicState).setLpiConfig 8193 true 0x40 true |>.raiseLpi 8193
    let m0 := nmiGicState .el1 sctlrNmiBit 0 0 0 true false true false false g0
    let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .isrEl1))
    let mem := mem.write32 0x2004 (encode (.mrs (x 1) .iccIar1El1))
    let mem := mem.write32 0x2008 (encode (.mrs (x 2) .iccNmiar1El1))
    let mem := mem.write32 0x200C (encode (.mrs (x 3) .isrEl1))
    let mem := mem.write32 0x2010 (encode (.msr .iccEoir1El1 (x 2)))
    let mem := mem.write32 0x2014 (encode (.nop))
    let m0 := { m0 with cpu := { m0.cpu with pc := 0x2000, mem := mem } }
    let r := runSysN 6 m0
    let gd := ((g0.acknowledgeNmi).2)
    let mDir0 := nmiGicState .el1 sctlrNmiBit 0 0 0 false false true false false gd
    let mDir0 := { mDir0 with cpu := { mDir0.cpu with pc := 0x2000, regs := (RegFile.zero.set (x 2) 8193), mem := Memory.write32 Memory.zero 0x2000 (encode (.msr .iccDirEl1 (x 2))) } }
    let rDir := runSysN 1 mDir0
    r.cpu.getReg (x 0) = UInt64.ofNat (isrIsBit.toNat ||| isrIBit.toNat) ∧
    r.cpu.getReg (x 1) = UInt64.ofNat intidNmi ∧
    r.cpu.getReg (x 2) = 8193 ∧
    r.cpu.getReg (x 3) = 0 ∧
    r.gic.pendingNmi? = none ∧
    r.gic.activeNmi = false ∧
    (r.gic.lpiEntry? 8193).map (fun e => (e.pending, e.active)) =
        some (false, false) ∧
    r.cpu.pc = 0x2018 ∧
    rDir.gic.activeNmi = false ∧
    (rDir.gic.lpiEntry? 8193).map (fun e => e.active) = some false := by
  native_decide

theorem vlpi_nmi_attributes_ack_and_delivery :
    let g0 : GicState := ({} : GicState).raiseNmiVlpi 3 8192
    let gNorm : GicState :=
      ({} : GicState).setVlpiConfig 3 8192 true 0x40 false |>.raiseVlpi 3 8192
    let g0Ack := (g0.guestAcknowledgeNmi).2
    let mNmi := nmiGicState .el1 sctlrNmiBit 0 0 0 false false true false false g0
    let mDur := virtNmiBase g0 sctlrNmiBit (hcrImoBit ||| hcrViBit) 0 false true
    let mDurI := virtNmiBase g0 0 (hcrImoBit ||| hcrViBit) 0 false true
    let mDurAllint := virtNmiBase g0 sctlrNmiBit (hcrImoBit ||| hcrViBit) 0 true true
    let deliv := mDur.deliverPendingIrq
    let delivAllint := mDurAllint.deliverPendingIrq
    let memSys := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .iccIar1El1))
    let memSys := memSys.write32 0x2004 (encode (.mrs (x 1) .iccNmiar1El1))
    let mSys : MachineState :=
      { mNmi with sys := { mNmi.sys with hcrEl2 := hcrImoBit },
                  cpu := { pc := 0x2000, mem := memSys } }
    let rSys := runSysN 2 mSys
    g0.pendingNmiVlpi? = some (3, 8192) ∧
    g0.pendingVlpi? = none ∧
    g0.guestHppir1? = some intidNmi ∧
    g0.guestAcknowledge.1 = none ∧
    (g0.guestAcknowledgeNmi).1 = some 8192 ∧
    g0Ack.pendingNmiVlpi? = none ∧
    (g0Ack.vlpiEntry? 3 8192).map (fun e => (e.pending, e.active)) =
        some (false, true) ∧
    g0Ack.activeNmi = true ∧
    g0Ack.guestHppir1? = none ∧
    gNorm.pendingNmiVlpi? = none ∧
    gNorm.pendingVlpi? = some (3, 8192) ∧
    gNorm.guestAcknowledgeNmi.1 = none ∧
    readSysReg mNmi .isrEl1 = 0 ∧
    readSysReg
      { mNmi with sys := { mNmi.sys with hcrEl2 := hcrImoBit } }
      .isrEl1 = isrIsBit ||| isrIBit ∧
    readSysReg
      { mNmi with sys := { mNmi.sys with hcrEl2 := hcrImoBit } }
      .iccHppir1El1 = UInt64.ofNat intidNmi ∧
    readSysReg { mNmi with gic := g0Ack } .iccRprEl1 =
        iccRprNmiBit ||| 0xFF ∧
    deliv.host.cpu.pc = 0x400080 ∧ deliv.host.sys.currentEl = .el1 ∧
    deliv.vgic.pendingNmiVlpi? = none ∧
    (deliv.vgic.vlpiEntry? 3 8192).map (fun e => e.active) = some true ∧
    mDurI.deliverPendingIrq.host.cpu.pc = 0x1000 ∧
    delivAllint.host.cpu.pc = 0x1000 ∧
    rSys.cpu.getReg (x 0) = UInt64.ofNat intidNmi ∧
    rSys.cpu.getReg (x 1) = 8192 ∧
    (rSys.gic.vlpiEntry? 3 8192).map (fun e => e.active) = some true := by
  native_decide

/-! GIC Group0 physical FIQ signaling and GICD_CTLR.DS. -/

theorem gic_group0_physical_fiq_delivery :
    let g0 := ({} : GicState).raiseIrq 7 |>.setGroup 7 false
      |>.setGroup0Enabled true
    let iOff := nmiGicState .el1 0 0 0 0 false false false false false g0
    let fMasked := nmiGicState .el1 0 0 0 0 false false false true false g0
    let fDeliv := deliverPendingFiq iOff
    let iDeliv := deliverPendingIrq iOff
    let ticked := tickAndService iOff 1
    let gDS := g0.setDs true
    let mDS := nmiGicState .el1 0 0 0 0 false false false false false gDS
    let fDs := deliverPendingFiq mDS
    let iDs := deliverPendingIrq mDS
    let mEl3 := nmiGicState .el1 0 0 0 scrFiqBit false false false false false g0
    let fEl3 := deliverPendingFiq mEl3
    readSysReg iOff .isrEl1 = isrFBit ∧
    readSysReg iOff .iccHppir1El1 = UInt64.ofNat intidSpurious ∧
    fMasked.cpu.pc = 0x1000 ∧ fMasked.gic.pendingFiq? = some 7 ∧
    fMasked.gic.active = 0 ∧
    fDeliv.sys.currentEl = .el1 ∧ fDeliv.cpu.pc = 0x400100 ∧
    fDeliv.sys.elrEl1 = 0x1000 ∧ fDeliv.sys.pstate.f = true ∧
    fDeliv.gic.pendingFiq? = none ∧
    (fDeliv.gic.active &&& gicBit 7) ≠ 0 ∧
    iDeliv.cpu.pc = 0x1000 ∧ iDeliv.gic.pendingFiq? = some 7 ∧
    iDeliv.gic.active = 0 ∧
    ticked.sys.currentEl = .el1 ∧ ticked.cpu.pc = 0x400100 ∧
    ticked.sys.elrEl1 = 0x1000 ∧ ticked.sys.pstate.f = true ∧
    (ticked.gic.active &&& gicBit 7) ≠ 0 ∧
    gDS.pendingFiq? = none ∧ gDS.pendingIrq? = some 7 ∧
    fDs.cpu.pc = 0x1000 ∧ fDs.gic.active = 0 ∧
    iDs.sys.currentEl = .el1 ∧ iDs.cpu.pc = 0x400080 ∧
    iDs.sys.elrEl1 = 0x1000 ∧ iDs.sys.pstate.i = true ∧
    (iDs.gic.active &&& gicBit 7) ≠ 0 ∧
    fEl3.sys.currentEl = .el3 ∧ fEl3.cpu.pc = 0x600100 ∧
    fEl3.sys.elrEl3 = 0x1000 ∧
    (fEl3.gic.active &&& gicBit 7) ≠ 0 := by
  native_decide
