-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MTE asynchronous Tag Check Faults and PSTATE.TCO:
    SCTLR_ELx.TCF/TCF0 modes (ignore/sync/async/asymmetric), TFSR_EL1/
    TFSRE0_EL1/TFSR_EL2/TFSR_EL3 reporting selected by EL and address
    bit 55, TCO register and `MSR TCO, #imm`, and exception/ERET handling
    of PSTATE.TCO at SPSR bit 25. -/

theorem mte_async_register_encodings :
    encode (.mrs (x 0) .tfsre0El1) = 0xD5385620 ∧
    encode (.msr .tfsre0El1 (x 1)) = 0xD5185621 ∧
    encode (.mrs (x 0) .tfsrEl3) = 0xD53E5600 ∧
    encode (.msr .tfsrEl3 (x 1)) = 0xD51E5601 ∧
    encode (.mrs (x 0) .tco) = 0xD53B42E0 ∧
    encode (.msr .tco (x 1)) = 0xD51B42E1 ∧
    encode (.vFp (.misc (.smeZtOp (.msrTcoImm 0)))) = 0xD503409F ∧
    encode (.vFp (.misc (.smeZtOp (.msrTcoImm 1)))) = 0xD503419F ∧
    decode? 0xD5385620 = some (.mrs (x 0) .tfsre0El1) ∧
    decode? 0xD53E5600 = some (.mrs (x 0) .tfsrEl3) ∧
    decode? 0xD53B42E0 = some (.mrs (x 0) .tco) ∧
    decode? 0xD5185621 = some (.msr .tfsre0El1 (x 1)) ∧
    decode? 0xD51E5601 = some (.msr .tfsrEl3 (x 1)) ∧
    decode? 0xD51B42E1 = some (.msr .tco (x 1)) ∧
    decode? 0xD503409F = some (.vFp (.misc (.smeZtOp (.msrTcoImm 0)))) ∧
    decode? 0xD503419F = some (.vFp (.misc (.smeZtOp (.msrTcoImm 1)))) := by
  decide +kernel

theorem mte_async_register_rw_and_traps :
    readSysReg (writeSysReg ({} : MachineState) .tfsrEl1 0xFFFFFFFF) .tfsrEl1 = 3 ∧
    readSysReg (writeSysReg ({} : MachineState) .tfsre0El1 0xFFFFFFFF) .tfsre0El1 = 3 ∧
    readSysReg (writeSysReg ({} : MachineState) .tfsrEl2 0xFFFFFFFF) .tfsrEl2 = 3 ∧
    readSysReg (writeSysReg ({} : MachineState) .tfsrEl3 0xFFFFFFFF) .tfsrEl3 = 3 ∧
    (writeSysReg ({} : MachineState) .tfsre0El1 3).sys.mte.tfsrEl0 = 3 ∧
    (writeSysReg ({} : MachineState) .tfsrEl3 1).sys.mte.tfsrEl3 = 1 ∧
    readSysReg (writeSysReg ({} : MachineState) .tco 0xFFFFFFFF) .tco = spsrTcoBit ∧
    (writeSysReg ({} : MachineState) .tco spsrTcoBit).sys.pstate.tco = true ∧
    readSysReg (writeSysReg ({} : MachineState) .tco 0) .tco = 0 ∧
    (writeSysReg ({} : MachineState) .spsrEl1 spsrTcoBit).sys.spsrEl1.tco = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.tco = false ∧
    ((packPState { tco := true }) &&& spsrTcoBit) = spsrTcoBit ∧
    ((packPState { tco := false }) &&& spsrTcoBit) = 0 ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      .tfsre0El1 false = .toEl1 ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 },
                  scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit } } :
        MachineState)
      .tfsre0El1 true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .tfsre0El1 true = .toEl2 ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .tfsrEl3 false = .toEl3 ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el3, pstate := { el := .el3 } } } : MachineState)
      .tfsrEl3 true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      .tco true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .tco false = .none := by
  decide +kernel

abbrev mteTcfSys (el : ExceptionLevel) (hcrx sctlr1 sctlr2 sctlr3 : UInt64) :
    MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcrx, sctlrEl1 := sctlr1,
             sctlrEl2 := sctlr2, sctlrEl3 := sctlr3 } }

theorem mte_tcf_mode_selection :
    mteEffectiveTcfField
      (mteTcfSys .el1 0 (sctlrTcfSyncMode ||| sctlrAtaBit) 0 0) = 1 ∧
    mteEffectiveTcfField
      (mteTcfSys .el1 0 (sctlrTcfAsyncMode ||| sctlrAtaBit) 0 0) = 2 ∧
    mteEffectiveTcfField
      (mteTcfSys .el1 0 (sctlrTcfAsymMode ||| sctlrAtaBit) 0 0) = 3 ∧
    mteEffectiveTcfField (mteTcfSys .el1 0 0 0 0) = 0 ∧
    mteEffectiveTcfField
      (mteTcfSys .el0 0 (sctlrTcf0SyncMode ||| sctlrAta0Bit) 0 0) = 1 ∧
    mteEffectiveTcfField
      (mteTcfSys .el0 0 (sctlrTcf0AsyncMode ||| sctlrAta0Bit) 0 0) = 2 ∧
    mteEffectiveTcfField
      (mteTcfSys .el0 0 (sctlrTcf0AsymMode ||| sctlrAta0Bit) 0 0) = 3 ∧
    mteEffectiveTcfField
      (mteTcfSys .el0 (hcrE2hBit ||| hcrTgeBit) 0
        (sctlrTcf0AsyncMode ||| sctlrAta0Bit) 0) = 2 ∧
    mteEffectiveTcfField
      (mteTcfSys .el0 0 (sctlrTcfSyncMode ||| sctlrAtaBit) 0 0) = 0 ∧
    mteEffectiveTcfField
      (mteTcfSys .el2 0 0 (sctlrTcfSyncMode ||| sctlrAtaBit) 0) = 1 ∧
    mteEffectiveTcfField
      (mteTcfSys .el3 0 0 0 (sctlrTcfAsyncMode ||| sctlrAtaBit)) = 2 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1
      (sctlrTcfSyncMode ||| sctlrAtaBit)) .sctlrEl1 =
      (sctlrTcfSyncMode ||| sctlrAtaBit) ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl2
      (sctlrTcfAsymMode ||| sctlrAtaBit)) .sctlrEl2 =
      (sctlrTcfAsymMode ||| sctlrAtaBit) ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl3
      (sctlrTcf0AsyncMode ||| sctlrAtaBit)) .sctlrEl3 =
      (sctlrTcf0AsyncMode ||| sctlrAtaBit) := by
  decide +kernel

abbrev mteAsyncSys (el : ExceptionLevel) (sctlr1 sctlr2 sctlr3 : UInt64)
    (scr hcr : UInt64) (va : UInt64 := 0x0500000000001000) (tco : Bool := false) :
    MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (.ldr64 (x 0) (x 1) 0))
             regs := (RegFile.zero.set (x 1) va)
             mtetags := fun _ => 4 }
    sys := { currentEl := el, pstate := { el := el, i := true, tco := tco },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000, vbarEl3 := 0x400000,
             scrEl3 := scr, hcrEl2 := hcr,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2, sctlrEl3 := sctlr3 } }

abbrev mteAsyncStoreSys (mode : UInt64) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (.str64 (x 0) (x 1) 0))
             regs := ((RegFile.zero.set (x 1) 0x0500000000001000).set (x 0) 0x1234)
             mtetags := fun _ => 4 }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit,
             sctlrEl1 := sctlrAtaBit ||| mode } }

def mteRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem mte_tcf_sync_ignore_async_modes :
    let va : UInt64 := 0x0500000000001000
    let m0 := mteAsyncSys .el1 (sctlrAtaBit ||| (0 : UInt64)) 0 0
      scrAtaBit hcrAtaBit
    let mSync := mteAsyncSys .el1 (sctlrAtaBit ||| sctlrTcfSyncMode) 0 0
      scrAtaBit hcrAtaBit
    let mAsync := mteAsyncSys .el1 (sctlrAtaBit ||| sctlrTcfAsyncMode) 0 0
      scrAtaBit hcrAtaBit
    let mHi := mteAsyncSys .el1 (sctlrAtaBit ||| sctlrTcfAsyncMode) 0 0
      scrAtaBit hcrAtaBit 0x0080000000001000
    let mAsymLoad := mteAsyncSys .el1 (sctlrAtaBit ||| sctlrTcfAsymMode) 0 0
      scrAtaBit hcrAtaBit
    let mEl0 := mteAsyncSys .el0
      (sctlrAta0Bit ||| sctlrTcf0AsyncMode) 0 0 scrAtaBit hcrAtaBit
    let mHost0 := mteAsyncSys .el0 0
      (sctlrAta0Bit ||| sctlrTcf0AsyncMode) 0 scrAtaBit
      (hcrAtaBit ||| hcrE2hBit ||| hcrTgeBit)
    let mEl2 := mteAsyncSys .el2 0 (sctlrAtaBit ||| sctlrTcfAsyncMode) 0
      scrAtaBit 0
    let mEl3 := mteAsyncSys .el3 0 0 (sctlrAtaBit ||| sctlrTcfAsyncMode)
      0 0
    let r0 := mteRun m0
    let rSync := mteRun mSync
    let rAsync := mteRun mAsync
    let rHi := mteRun mHi
    let rAsymLoad := mteRun mAsymLoad
    let rAsymStore := mteRun (mteAsyncStoreSys sctlrTcfAsymMode)
    let rStoreSync := mteRun (mteAsyncStoreSys sctlrTcfSyncMode)
    let rEl0 := mteRun mEl0
    let rHost0 := mteRun mHost0
    let rEl2 := mteRun mEl2
    let rEl3 := mteRun mEl3
    r0.sys.esrEl1 = 0 ∧ r0.sys.mte.tfsrEl1 = 0 ∧ r0.cpu.pc = 0x2004 ∧
    rSync.sys.esrEl1 = esrForTagCheckFault false ∧
    rSync.sys.farEl1 = va ∧ rSync.cpu.pc = 0x400000 ∧
    rSync.sys.mte.tfsrEl1 = 0 ∧ rSync.sys.pstate.tco = true ∧
    rAsync.sys.esrEl1 = 0 ∧ rAsync.sys.mte.tfsrEl1 = 1 ∧
    rAsync.cpu.pc = 0x2004 ∧
    rHi.sys.mte.tfsrEl1 = 2 ∧ rHi.cpu.pc = 0x2004 ∧
    rAsymLoad.sys.esrEl1 = esrForTagCheckFault false ∧
    rAsymLoad.sys.farEl1 = va ∧ rAsymLoad.cpu.pc = 0x400000 ∧
    rAsymLoad.sys.mte.tfsrEl1 = 0 ∧
    rAsymStore.sys.mte.tfsrEl1 = 1 ∧ rAsymStore.cpu.pc = 0x2004 ∧
    rAsymStore.sys.esrEl1 = 0 ∧
    rStoreSync.sys.esrEl1 = esrForTagCheckFault true ∧
    rStoreSync.sys.farEl1 = va ∧ rStoreSync.cpu.pc = 0x400000 ∧
    rEl0.sys.mte.tfsrEl0 = 1 ∧ rEl0.sys.mte.tfsrEl1 = 0 ∧
    rEl0.cpu.pc = 0x2004 ∧
    rHost0.sys.mte.tfsrEl0 = 1 ∧ rHost0.cpu.pc = 0x2004 ∧
    rEl2.sys.tfsrEl2 = 1 ∧ rEl2.cpu.pc = 0x2004 ∧
    rEl3.sys.mte.tfsrEl3 = 1 ∧ rEl3.cpu.pc = 0x2004 := by
  native_decide

theorem mte_tco_suppresses_checks :
    let mNoTco := mteAsyncSys .el1
      (sctlrAtaBit ||| sctlrTcfSyncMode) 0 0 scrAtaBit hcrAtaBit
      0x0500000000001000 false
    let mTco := mteAsyncSys .el1
      (sctlrAtaBit ||| sctlrTcfSyncMode) 0 0 scrAtaBit hcrAtaBit
      0x0500000000001000 true
    let rTco := mteRun mTco
    let va : UInt64 := 0x0500000000001000
    mteTagCheckPasses mTco va 8 = true ∧
    mteTagCheckPasses mNoTco va 8 = false ∧
    mteTagMismatchAddr? mTco va 8 = none ∧
    mteTagMismatchAddr? mNoTco va 8 = some (mteGranuleAlign va) ∧
    rTco.sys.mte.tfsrEl1 = 0 ∧ rTco.cpu.pc = 0x2004 ∧
    rTco.sys.esrEl1 = 0 ∧
    (syncMteToCpu mTco).cpu.tco = true ∧
    (syncMteFromCpu (syncMteToCpu mTco)).sys.pstate.tco = true ∧
    (syncMteFromCpu { mTco with cpu := { mTco.cpu with tco := false } }).sys.pstate.tco =
      false := by
  native_decide

abbrev mteTcoProg (w1 w2 w3 w4 : UInt32) : MachineState :=
  let mem := Memory.write32 (Memory.write32 (Memory.write32 (Memory.write32
    Memory.zero 0x2000 w1) 0x2004 w2) 0x2008 w3) 0x200c w4
  { cpu := { pc := 0x2000, mem := mem,
             regs := ((RegFile.zero.set (x 1) 0x0500000000001000).set
               (x 2) spsrTcoBit).set (x 0) 0x99,
             mtetags := fun _ => 4 }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit,
             sctlrEl1 := sctlrAtaBit ||| sctlrTcfSyncMode } }

def mteRunSysN : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => mteRunSysN n m'
      | _ => m

theorem mte_tco_msr_immediate_and_register :
    let wTco1 := encode (.vFp (.misc (.smeZtOp (.msrTcoImm 1))))
    let wLdr := encode (.ldr64 (x 0) (x 1) 0)
    let wTco0 := encode (.vFp (.misc (.smeZtOp (.msrTcoImm 0))))
    let m1 := mteRunSysN 1 (mteTcoProg wTco1 wLdr wTco0 wLdr)
    let m2 := mteRunSysN 2 (mteTcoProg wTco1 wLdr wTco0 wLdr)
    let m4 := mteRunSysN 4 (mteTcoProg wTco1 wLdr wTco0 wLdr)
    let wMsrReg := encode (.msr .tco (x 2))
    let wMrsTco := encode (.mrs (x 3) .tco)
    m1.sys.pstate.tco = true ∧ m1.cpu.tco = true ∧ m1.cpu.pc = 0x2004 ∧
    m2.sys.pstate.tco = true ∧ m2.sys.mte.tfsrEl1 = 0 ∧
    m2.cpu.pc = 0x2008 ∧ m2.cpu.getReg (x 0) = 0 ∧
    m4.sys.pstate.tco = true ∧
    m4.sys.spsrEl1.tco = false ∧
    m4.sys.esrEl1 = esrForTagCheckFault false ∧
    m4.sys.farEl1 = 0x0500000000001000 ∧ m4.cpu.pc = 0x400000 ∧
    let mReg0 := mteTcoProg wMsrReg wLdr wMrsTco wTco0
    let r1 := mteRunSysN 1 mReg0
    let r2 := mteRunSysN 2 mReg0
    let r3 := mteRunSysN 3 mReg0
    r1.sys.pstate.tco = true ∧ r1.cpu.pc = 0x2004 ∧
    r2.sys.pstate.tco = true ∧ r2.sys.mte.tfsrEl1 = 0 ∧
    r2.cpu.pc = 0x2008 ∧
    r3.cpu.pc = 0x200c ∧ r3.cpu.getReg (x 3) = spsrTcoBit := by
  native_decide

theorem mte_exception_entry_and_eret_tco :
    let mNoTco := mteAsyncSys .el0 (sctlrAta0Bit ||| sctlrTcf0SyncMode) 0 0
      scrAtaBit hcrAtaBit 0x0500000000001000 false
    let mTco := mteAsyncSys .el0 (sctlrAta0Bit ||| sctlrTcf0SyncMode) 0 0
      scrAtaBit hcrAtaBit 0x0500000000001000 true
    let e0 := takeExceptionToEl1 mNoTco .synchronous .lowerA64 0x02000000
    let e1 := takeExceptionToEl1 mTco .synchronous .lowerA64 0x02000000
    let eretOn : MachineState :=
      { cpu := { pc := 0x2000, mem := Memory.write32 Memory.zero 0x2000
                   (encode .eret) }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 elrEl1 := 0x3000,
                 spsrEl1 := { el := .el0, tco := true } } }
    let eretOff : MachineState :=
      { cpu := { pc := 0x2000, mem := Memory.write32 Memory.zero 0x2000
                   (encode .eret) }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 elrEl1 := 0x3000,
                 spsrEl1 := { el := .el0, tco := false } } }
    let rOn := match stepSystemWithSysRegs eretOn with
      | .running m => m | _ => {}
    let rOff := match stepSystemWithSysRegs eretOff with
      | .running m => m | _ => {}
    e0.sys.pstate.tco = true ∧ e0.sys.spsrEl1.tco = false ∧
    e1.sys.pstate.tco = true ∧ e1.sys.spsrEl1.tco = true ∧
    rOn.sys.pstate.tco = true ∧ rOn.sys.currentEl = .el0 ∧
    rOn.cpu.pc = 0x3000 ∧
    rOff.sys.pstate.tco = false ∧ rOff.sys.currentEl = .el0 ∧
    rOff.cpu.pc = 0x3000 := by
  native_decide
