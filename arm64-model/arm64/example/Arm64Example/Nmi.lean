-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_NMI: PSTATE.ALLINT, SPSR_ELx.ALLINT bit 13, SCTLR_ELx.NMI/
    SPINTMASK, ALLINT system register and MSR immediate encodings,
    EL0/HCRX_EL2.TALLINT trap rules, exception entry/ERET updates, and
    ALLINT/SP interrupt masking for physical and virtual IRQ/FIQ. -/

abbrev msrAllint (imm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.msrPstateImm .allint imm)))

theorem nmi_encodings :
    encode (.mrs (x 0) .allint) = 0xD5384300 ∧
    encode (.msr .allint (x 1)) = 0xD5184301 ∧
    encode (msrAllint 0) = 0xD501401F ∧
    encode (msrAllint 1) = 0xD501411F ∧
    decode? 0xD5384300 = some (.mrs (x 0) .allint) ∧
    decode? 0xD5184301 = some (.msr .allint (x 1)) ∧
    decode? 0xD501401F = some (msrAllint 0) ∧
    decode? 0xD501411F = some (msrAllint 1) ∧
    spsrAllintBit = (1 : UInt64) <<< 13 ∧
    sctlrNmiBit = (1 : UInt64) <<< 61 ∧
    sctlrSpintmaskBit = (1 : UInt64) <<< 62 ∧
    esrForSysInstrTrapWord 0xD501411F = 0x620053E2 ∧
    esrForSysRegTrap .allint true (x 1) = 0x62301026 ∧
    esrForSysRegTrap .allint false (x 0) = 0x62301007 := by
  decide +kernel

theorem nmi_register_rw_and_spsr :
    readSysReg (writeSysReg ({} : MachineState) .allint 0xFFFFFFFF) .allint =
      spsrAllintBit ∧
    readSysReg (writeSysReg ({} : MachineState) .allint spsrAllintBit) .allint =
      spsrAllintBit ∧
    (writeSysReg ({} : MachineState) .allint spsrAllintBit).sys.pstate.allint = true ∧
    (writeSysReg ({} : MachineState) .allint spsrAllintBit).cpu.allint = true ∧
    (writeSysReg ({} : MachineState) .allint 0).sys.pstate.allint = false ∧
    ((packPState { allint := true }) &&& spsrAllintBit) = spsrAllintBit ∧
    ((packPState { allint := false }) &&& spsrAllintBit) = 0 ∧
    (writeSysReg ({} : MachineState) .spsrEl1 spsrAllintBit).sys.spsrEl1.allint = true ∧
    (writeSysReg ({} : MachineState) .spsrEl2 spsrAllintBit).sys.spsrEl2.allint = true ∧
    (writeSysReg ({} : MachineState) .spsrEl3 spsrAllintBit).sys.spsrEl3.allint = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.allint = false ∧
    sysRegClass .allint = .el1 ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .allint false = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el2, pstate := { el := .el2 } } } : MachineState)
      .allint true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el3, pstate := { el := .el3 } } } : MachineState)
      .allint false = .none := by
  decide +kernel

theorem nmi_access_traps :
    let mEl0 : MachineState :=
      { cpu := { pc := 0x2000 },
        sys := { currentEl := .el0, pstate := { el := .el0 },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
    let el0Read := trapSysRegAccess mEl0 ({} : State) .allint false (x 0)
    let el0Write := trapSysRegAccess mEl0 ({} : State) .allint true (x 1)
    let mTallint : MachineState :=
      { cpu := { pc := 0x2000 },
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 scrEl3 := scrHxenBit, hcrxEl2 := hcrxTallintBit,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }
    let el1WriteTrap := trapSysRegAccess mTallint ({} : State) .allint true (x 1)
    let el1Read := trapSysRegAccess mTallint ({} : State) .allint false (x 0)
    let mNoHxen : MachineState :=
      { mTallint with sys := { mTallint.sys with scrEl3 := 0 } }
    let mEl2 : MachineState :=
      { mTallint with sys := { mTallint.sys with currentEl := .el2, pstate := { el := .el2 } } }
    let mTge : MachineState :=
      { mEl0 with sys := { mEl0.sys with hcrEl2 := hcrTgeBit } }
    (el0Read.map (fun m => m.sys.currentEl)) = some .el1 ∧
    (el0Read.map (fun m => m.sys.esrEl1)) = some esrForUndefinedInstruction ∧
    (el0Write.map (fun m => m.sys.currentEl)) = some .el1 ∧
    (el0Write.map (fun m => m.sys.esrEl1)) = some esrForUndefinedInstruction ∧
    (el1WriteTrap.map (fun m => m.sys.currentEl)) = some .el2 ∧
    (el1WriteTrap.map (fun m => m.sys.esrEl2)) =
      some (esrForSysRegTrap .allint true (x 1)) ∧
    (el1WriteTrap.map (fun m => m.cpu.pc)) = some 0x800400 ∧
    el1Read = none ∧
    trapSysRegAccess mNoHxen ({} : State) .allint true (x 1) = none ∧
    trapSysRegAccess mEl2 ({} : State) .allint true (x 1) = none ∧
    (let tgeRead := trapSysRegAccess mTge ({} : State) .allint false (x 0)
     (tgeRead.map (fun m => m.sys.currentEl)) = some .el2 ∧
     (tgeRead.map (fun m => m.sys.esrEl2)) = some esrForUndefinedInstruction) ∧
    (accessTrapOfMisc? mEl0 (.smeZtOp (.msrPstateImm .allint 1))).isSome = true ∧
    (accessTrapOfMisc? mTallint (.smeZtOp (.msrPstateImm .allint 1))) =
      some { kind := .systemRegisterTrap 0x620053E2, target := .el2 } ∧
    (accessTrapOfMisc? mTallint (.smeZtOp (.msrPstateImm .allint 0))) = none ∧
    (accessTrapOfMisc? mNoHxen (.smeZtOp (.msrPstateImm .allint 1))) = none ∧
    (accessTrapOfMisc? mEl2 (.smeZtOp (.msrPstateImm .allint 1))) = none := by
  decide +kernel

abbrev nmiRunSysN : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => nmiRunSysN n m'
      | _ => m

def nmiProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (msrAllint 1))
  let mem := mem.write32 0x2004 (encode (.mrs (x 0) .allint))
  let mem := mem.write32 0x2008 (encode (msrAllint 0))
  let mem := mem.write32 0x200C (encode (.msr .allint (x 1)))
  let mem := mem.write32 0x2010 (encode (.mrs (x 2) .allint))
  mem.write32 0x2014 (encode (.nop))

abbrev nmiStart : MachineState :=
  { cpu := { pc := 0x2000, mem := nmiProgram,
             regs := RegFile.zero.set (x 1) spsrAllintBit }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000 } }

abbrev nmiEl0Start : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.zero.write32 0x2000 (encode (msrAllint 1)) }
    sys := { currentEl := .el0, pstate := { el := .el0, i := false },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

abbrev nmiTallintStart (imm : UInt32) : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.zero.write32 0x2000 (encode (msrAllint imm)) }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             scrEl3 := scrHxenBit, hcrxEl2 := hcrxTallintBit,
             sctlrEl1 := 0, sctlrEl2 := 0,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

theorem nmi_execution :
    let r1 := nmiRunSysN 1 nmiStart
    let r2 := nmiRunSysN 2 nmiStart
    let r3 := nmiRunSysN 3 nmiStart
    let r4 := nmiRunSysN 4 nmiStart
    let r5 := nmiRunSysN 5 nmiStart
    let e0 := nmiRunSysN 1 nmiEl0Start
    let t1 := nmiRunSysN 1 (nmiTallintStart 1)
    let t0 := nmiRunSysN 1
      { (nmiTallintStart 0) with
        sys := { (nmiTallintStart 0).sys with
          pstate := { el := .el1, i := true, allint := true } } }
    r1.sys.pstate.allint = true ∧ r1.cpu.allint = true ∧ r1.cpu.pc = 0x2004 ∧
    r2.cpu.getReg (x 0) = spsrAllintBit ∧ r2.cpu.pc = 0x2008 ∧
    r3.sys.pstate.allint = false ∧ r3.cpu.allint = false ∧ r3.cpu.pc = 0x200C ∧
    r4.sys.pstate.allint = true ∧ r4.cpu.allint = true ∧ r4.cpu.pc = 0x2010 ∧
    r5.cpu.getReg (x 2) = spsrAllintBit ∧ r5.cpu.pc = 0x2014 ∧
    e0.sys.currentEl = .el1 ∧ e0.cpu.pc = 0x400400 ∧
    e0.sys.esrEl1 = esrForUndefinedInstruction ∧ e0.sys.elrEl1 = 0x2000 ∧
    e0.sys.pstate.allint = true ∧ e0.sys.pstate.spSel = true ∧
    e0.sys.spsrEl1.allint = false ∧
    t1.sys.currentEl = .el2 ∧ t1.cpu.pc = 0x800400 ∧
    t1.sys.esrEl2 = 0x620053E2 ∧ t1.sys.elrEl2 = 0x2000 ∧
    t1.sys.pstate.allint = true ∧ t1.sys.spsrEl2.allint = false ∧
    t0.sys.currentEl = .el1 ∧ t0.cpu.pc = 0x2004 ∧
    t0.sys.pstate.allint = false ∧ t0.cpu.allint = false := by
  native_decide

theorem nmi_exception_entry_and_eret :
    let mBase (sctlr1 sctlr2 sctlr3 : UInt64) : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, allint := true },
                 sctlrEl1 := sctlr1, sctlrEl2 := sctlr2, sctlrEl3 := sctlr3,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }
    let e1NoMask := takeException
      (mBase 0 0 0) .synchronous .lowerA64
    let e1Mask := takeException
      (mBase sctlrSpintmaskBit 0 0) .synchronous .lowerA64
    let e2NoMask := takeExceptionToEl2
      (mBase 0 0 0) .synchronous .lowerA64 0
    let e2Mask := takeExceptionToEl2
      (mBase 0 sctlrSpintmaskBit 0) .synchronous .lowerA64 0
    let e3NoMask := takeExceptionToEl3
      (mBase 0 0 0) .synchronous .lowerA64 0
    let e3Mask := takeExceptionToEl3
      (mBase 0 0 sctlrSpintmaskBit) .synchronous .lowerA64 0
    let mRet : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el1, pstate := { el := .el1 },
                 vbarEl1 := 0x400000, elrEl1 := 0x3000,
                 spsrEl1 := { el := .el0, allint := true, spSel := false } } }
    let r := eret mRet
    e1NoMask.sys.pstate.allint = true ∧
    e1NoMask.sys.pstate.spSel = true ∧
    e1NoMask.sys.spsrEl1.allint = true ∧
    e1Mask.sys.pstate.allint = false ∧
    e1Mask.sys.pstate.spSel = true ∧
    e1Mask.sys.spsrEl1.allint = true ∧
    e2NoMask.sys.pstate.allint = true ∧
    e2Mask.sys.pstate.allint = false ∧
    e3NoMask.sys.pstate.allint = true ∧
    e3Mask.sys.pstate.allint = false ∧
    r.sys.currentEl = .el0 ∧ r.cpu.pc = 0x3000 ∧
    r.sys.pstate.allint = true ∧ r.sys.pstate.spSel = false := by
  decide +kernel

abbrev nmiIrqState (el : ExceptionLevel) (sctlr1 sctlr2 sctlr3 : UInt64)
    (allint spSel i : Bool) : MachineState :=
  { cpu := { pc := 0x1000, mem := Memory.zero.write32 0x1000 (encode .nop) }
    sys := { currentEl := el,
             pstate := { el := el, allint := allint, spSel := spSel, i := i },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2, sctlrEl3 := sctlr3 } }

theorem nmi_physical_irq_masking :
    let masked := injectIrq
      (nmiIrqState .el1 sctlrNmiBit 0 0 true true false) 7
    let unmasked := injectIrq
      (nmiIrqState .el1 sctlrNmiBit 0 0 false true false) 7
    let noNmi := injectIrq
      (nmiIrqState .el1 0 0 0 true true false) 7
    let spMasked := injectIrq
      (nmiIrqState .el1 (sctlrNmiBit ||| sctlrSpintmaskBit) 0 0 false true false) 7
    let spUnmasked := injectIrq
      (nmiIrqState .el1 (sctlrNmiBit ||| sctlrSpintmaskBit) 0 0 false false false) 7
    let spAllintMasked := injectIrq
      (nmiIrqState .el1 (sctlrNmiBit ||| sctlrSpintmaskBit) 0 0 true false false) 7
    let el0Exec := injectIrq
      (nmiIrqState .el0 sctlrNmiBit 0 0 true false false) 7
    let el2Masked := injectIrq
      (nmiIrqState .el2 0 sctlrNmiBit 0 true true false) 7
    let el2Unmasked := injectIrq
      (nmiIrqState .el2 0 sctlrNmiBit 0 false true false) 7
    let el3Masked := injectIrq
      (nmiIrqState .el3 0 0 sctlrNmiBit true true false) 7
    let el3Unmasked := injectIrq
      (nmiIrqState .el3 0 0 sctlrNmiBit false true false) 7
    masked.cpu.pc = 0x1000 ∧ masked.sys.currentEl = .el1 ∧
    masked.gic.pendingIrq? = some 7 ∧ masked.gic.active = 0 ∧
    unmasked.cpu.pc = 0x400280 ∧ unmasked.sys.currentEl = .el1 ∧
    unmasked.sys.elrEl1 = 0x1000 ∧ unmasked.sys.pstate.i = true ∧
    unmasked.gic.active &&& gicBit 7 ≠ 0 ∧
    noNmi.cpu.pc = 0x400280 ∧ noNmi.sys.currentEl = .el1 ∧
    spMasked.cpu.pc = 0x1000 ∧ spMasked.gic.pendingIrq? = some 7 ∧
    spUnmasked.cpu.pc = 0x400080 ∧ spUnmasked.sys.currentEl = .el1 ∧
    spAllintMasked.cpu.pc = 0x1000 ∧
    el0Exec.cpu.pc = 0x400480 ∧ el0Exec.sys.currentEl = .el1 ∧
    el2Masked.cpu.pc = 0x1000 ∧ el2Masked.gic.pendingIrq? = some 7 ∧
    el2Unmasked.cpu.pc = 0x800280 ∧ el2Unmasked.sys.currentEl = .el2 ∧
    el3Masked.cpu.pc = 0x1000 ∧ el3Masked.gic.pendingIrq? = some 7 ∧
    el3Unmasked.cpu.pc = 0x600280 ∧ el3Unmasked.sys.currentEl = .el3 := by
  native_decide

abbrev nmiVirtualState (sctlr1 : UInt64) (hcr : UInt64)
    (allint spSel i f a : Bool) : MachineState :=
  { cpu := { pc := 0x1000 }
    sys := { currentEl := .el1,
             pstate := { el := .el1, allint := allint, spSel := spSel,
                         i := i, f := f, a := a },
             vbarEl1 := 0x400000,
             hcrEl2 := hcr, sctlrEl1 := sctlr1 } }

theorem nmi_virtual_interrupt_masking :
    let virqMasked := deliverPendingVirtualInterrupt
      (nmiVirtualState sctlrNmiBit (hcrImoBit ||| hcrViBit) true false false true true)
    let virqUnmasked := deliverPendingVirtualInterrupt
      (nmiVirtualState sctlrNmiBit (hcrImoBit ||| hcrViBit) false false false true true)
    let virqNoNmi := deliverPendingVirtualInterrupt
      (nmiVirtualState 0 (hcrImoBit ||| hcrViBit) true false false true true)
    let virqSpMasked := deliverPendingVirtualInterrupt
      (nmiVirtualState (sctlrNmiBit ||| sctlrSpintmaskBit)
        (hcrImoBit ||| hcrViBit) false true false true true)
    let vfiqMasked := deliverPendingVirtualInterrupt
      (nmiVirtualState sctlrNmiBit (hcrFmoBit ||| hcrVfBit) true false true false true)
    let vfiqUnmasked := deliverPendingVirtualInterrupt
      (nmiVirtualState sctlrNmiBit (hcrFmoBit ||| hcrVfBit) false false true false true)
    let vserr := deliverPendingVirtualInterrupt
      (nmiVirtualState sctlrNmiBit (hcrAmoBit ||| hcrVseBit) true false true true false)
    virqMasked.cpu.pc = 0x1000 ∧ virqMasked.sys.pstate.i = false ∧
    virqUnmasked.cpu.pc = 0x400080 ∧ virqUnmasked.sys.currentEl = .el1 ∧
    virqUnmasked.sys.elrEl1 = 0x1000 ∧ virqUnmasked.sys.pstate.i = true ∧
    virqNoNmi.cpu.pc = 0x400080 ∧
    virqSpMasked.cpu.pc = 0x1000 ∧
    vfiqMasked.cpu.pc = 0x1000 ∧ vfiqMasked.sys.pstate.f = false ∧
    vfiqUnmasked.cpu.pc = 0x400100 ∧ vfiqUnmasked.sys.currentEl = .el1 ∧
    vfiqUnmasked.sys.pstate.f = true ∧
    vserr.cpu.pc = 0x400180 ∧ vserr.sys.currentEl = .el1 ∧
    vserr.sys.pstate.a = true := by
  native_decide
