-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TEA external abort routing and VHE/E2H state transitions. -/

theorem hcr_tea_e2h_bits :
    hcrTeaBit = 0x2000000000 ∧
    hcrE2hBit = 0x400000000 ∧
    dataAbortEsr .externalAbort = 0x90000010 ∧
    dataAbortEsr .permission = 0x9000000F := by
  decide +kernel

def teaState (el : ExceptionLevel) (hcr scr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             scrEl3 := scr, vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000 } }

theorem sync_external_abort_target_matrix :
    syncExternalAbortTarget (teaState .el0 0 0) = .el1 ∧
    syncExternalAbortTarget (teaState .el1 0 0) = .el1 ∧
    syncExternalAbortTarget (teaState .el0 hcrTeaBit 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el1 hcrTeaBit 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el2 hcrTeaBit 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el3 hcrTeaBit 0) = .el3 ∧
    syncExternalAbortTarget (teaState .el1 (hcrTeaBit ||| hcrE2hBit) 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el1 hcrTeaBit scrEaBit) = .el3 ∧
    syncExternalAbortTarget (teaState .el2 0 scrEaBit) = .el3 ∧
    syncExternalAbortTarget (teaState .el0 hcrTgeBit 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el0 (hcrTgeBit ||| hcrE2hBit) 0) = .el2 ∧
    syncExternalAbortTarget (teaState .el0 hcrTgeBit scrEaBit) = .el3 ∧
    syncExternalAbortTarget (teaState .el1 hcrTgeBit 0) = .el1 ∧
    syncExternalAbortTarget (teaState .el3 0 scrEaBit) = .el3 := by
  decide +kernel

theorem hcr_tea_abort_enters_el2 :
    let r := takeSynchronousExternalAbort (teaState .el1 hcrTeaBit 0)
      (dataAbortEsr .externalAbort) 0x1234
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2000 ∧
    r.sys.esrEl2 = 0x90000010 ∧
    r.sys.farEl2 = 0x1234 ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true ∧
    (eret r).cpu.pc = 0x2000 ∧
    (eret r).sys.currentEl = .el1 := by
  decide +kernel

theorem scr_ea_precedes_tea_abort :
    let r := takeSynchronousExternalAbort (teaState .el1 hcrTeaBit scrEaBit)
      (dataAbortEsr .externalAbort) 0x1234
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2000 ∧
    r.sys.esrEl3 = 0x90000010 ∧
    r.sys.security = .secure := by
  decide +kernel

theorem hcr_tea_does_not_reroute_translation_fault :
    let ext := translationFaultState (teaState .el1 hcrTeaBit 0) .externalAbort 0x1000
    let perm := translationFaultState (teaState .el1 hcrTeaBit 0) .permission 0x2000
    let plain := translationFaultState (teaState .el1 0 0) .externalAbort 0x3000
    ext.sys.currentEl = .el2 ∧ ext.cpu.pc = 0x800400 ∧
    ext.sys.esrEl2 = 0x90000010 ∧
    perm.sys.currentEl = .el1 ∧ perm.cpu.pc = 0x400000 ∧
    perm.sys.esrEl1 = 0x9000000F ∧
    plain.sys.currentEl = .el1 ∧ plain.cpu.pc = 0x400000 ∧
    plain.sys.esrEl1 = 0x90000010 := by
  decide +kernel

theorem inject_sync_external_abort_tea :
    let r := injectSyncExternalAbort (teaState .el0 hcrTeaBit 0)
      (dataAbortEsr .externalAbort) 0x4000
    r.sys.currentEl = .el2 ∧ r.cpu.pc = 0x800400 ∧
    r.sys.esrEl2 = 0x90000010 ∧ r.sys.farEl2 = 0x4000 := by
  decide +kernel

theorem vhe_el_is_in_host_matrix :
    elIsInHost (teaState .el2 hcrE2hBit 0) .el2 = true ∧
    elIsInHost (teaState .el2 hcrE2hBit 0) .el0 = false ∧
    elIsInHost (teaState .el0 (hcrE2hBit ||| hcrTgeBit) 0) .el0 = true ∧
    elIsInHost (teaState .el0 hcrE2hBit 0) .el0 = false ∧
    elIsInHost (teaState .el0 hcrTgeBit 0) .el0 = false ∧
    elIsInHost (teaState .el2 hcrTgeBit 0) .el2 = false ∧
    elIsInHost (teaState .el1 (hcrE2hBit ||| hcrTgeBit) 0) .el1 = false ∧
    elIsInHost (teaState .el3 (hcrE2hBit ||| hcrTgeBit) 0) .el3 = false := by
  decide +kernel

theorem vhe_redirect_mapping :
    let el2 := teaState .el2 hcrE2hBit 0
    let el2NoE2h := teaState .el2 0 0
    let el1 := teaState .el1 hcrE2hBit 0
    vheActive el2 = true ∧
    vheActive el2NoE2h = false ∧
    vheActive el1 = false ∧
    vheSysRegRedirect el2 .sctlrEl1 = .sctlrEl2 ∧
    vheSysRegRedirect el2 .ttbr0El1 = .ttbr0El2 ∧
    vheSysRegRedirect el2 .tcrEl1 = .tcrEl2 ∧
    vheSysRegRedirect el2 .mairEl1 = .mairEl2 ∧
    vheSysRegRedirect el2 .vbarEl1 = .vbarEl2 ∧
    vheSysRegRedirect el2 .elrEl1 = .elrEl2 ∧
    vheSysRegRedirect el2 .spsrEl1 = .spsrEl2 ∧
    vheSysRegRedirect el2 .esrEl1 = .esrEl2 ∧
    vheSysRegRedirect el2 .farEl1 = .farEl2 ∧
    vheSysRegRedirect el2 .spEl1 = .spEl2 ∧
    vheSysRegRedirect el2 .cntkctlEl1 = .cnthctlEl2 ∧
    vheSysRegRedirect el2NoE2h .sctlrEl1 = .sctlrEl1 ∧
    vheSysRegRedirect el1 .sctlrEl1 = .sctlrEl1 := by
  decide +kernel

theorem vhe_read_write_redirection :
    let m0 := teaState .el2 hcrE2hBit 0
    let m1 := writeSysReg m0 .sctlrEl1 0x1234
    let m2 := writeSysReg m1 .ttbr0El1 0x2000
    let m3 := writeSysReg m2 .tcrEl1 0x3000
    let m4 := writeSysReg m3 .mairEl1 0x4000
    let m5 := writeSysReg m4 .vbarEl1 0x900000
    let m6 := writeSysReg m5 .elrEl1 0x5000
    let m7 := writeSysReg m6 .spsrEl1 0xB0000000
    let m8 := writeSysReg m7 .esrEl1 0x6000
    let m9 := writeSysReg m8 .farEl1 0x7000
    let m10 := writeSysReg m9 .spEl1 0x8000
    let m11 := writeSysReg m10 .cntkctlEl1 0x9000
    readSysReg m1 .sctlrEl1 = 0x1234 ∧
    readSysReg m1 .sctlrEl2 = 0x1234 ∧
    m1.sys.sctlrEl1 = 0 ∧
    readSysReg m2 .ttbr0El1 = 0x2000 ∧
    readSysReg m3 .tcrEl1 = 0x3000 ∧
    readSysReg m4 .mairEl1 = 0x4000 ∧
    readSysReg m5 .vbarEl1 = 0x900000 ∧ m5.sys.vbarEl2 = 0x900000 ∧
    readSysReg m6 .elrEl1 = 0x5000 ∧ m6.sys.elrEl2 = 0x5000 ∧
    m7.sys.spsrEl2.n = true ∧ m7.sys.spsrEl2.c = true ∧
    m7.sys.spsrEl1.n = false ∧ readSysReg m7 .spsrEl1 = 0xB0000000 ∧
    readSysReg m8 .esrEl1 = 0x6000 ∧
    readSysReg m9 .farEl1 = 0x7000 ∧
    readSysReg m10 .spEl1 = 0x8000 ∧
    readSysReg m11 .cntkctlEl1 = 0x9000 := by
  decide +kernel

theorem vhe_redirect_disabled_without_e2h :
    let m0 := teaState .el2 0 0
    let m1 := writeSysReg m0 .sctlrEl1 0x55
    readSysReg m1 .sctlrEl1 = 0x55 ∧ m1.sys.sctlrEl1 = 0x55 ∧
    m1.sys.sctlrEl2 = 0 := by
  decide +kernel

def vheHostReturnState : MachineState :=
  let m0 := teaState .el2 (hcrE2hBit ||| hcrTgeBit) 0
  let m1 := writeSysReg m0 .vbarEl1 0x900000
  let m2 := writeSysReg m1 .elrEl1 0x2000
  { m2 with sys := { m2.sys with
      spsrEl2 := { el := .el0, spSel := false, a := false, i := false, f := false } } }

theorem vhe_host_eret_el0_and_svc_roundtrip :
    let m := vheHostReturnState
    let e := eret m
    let r := takeException e .synchronous .lowerA64 (esrForSvc 0x42)
    e.sys.currentEl = .el0 ∧ e.cpu.pc = 0x2000 ∧
    m.sys.vbarEl2 = 0x900000 ∧ m.sys.elrEl2 = 0x2000 ∧
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x900400 ∧
    r.sys.elrEl2 = 0x2000 ∧
    r.sys.esrEl2 = 0x56000042 ∧
    r.sys.spsrEl2.el = .el0 ∧
    (eret r).sys.currentEl = .el0 ∧
    (eret r).cpu.pc = 0x2000 := by
  decide +kernel

def vheHostFromEl0 : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             hcrEl2 := hcrE2hBit ||| hcrTgeBit,
             vbarEl2 := 0x900000 } }

theorem vhe_host_svc_el0_to_el2 :
    let r := takeException vheHostFromEl0 .synchronous .lowerA64 (esrForSvc 0x42)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x900400 ∧
    r.sys.elrEl2 = 0x2000 ∧
    r.sys.spsrEl2.el = .el0 ∧
    r.sys.esrEl2 = 0x56000042 ∧
    r.sys.pstate.i = true := by
  decide +kernel

def vheMsrProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .sctlrEl1 (x 0)))
  let mem := mem.write32 0x2004 (encode (.mrs (x 1) .sctlrEl2))
  mem.write32 0x2008 (encode .nop)

def vheMsrState : MachineState :=
  { cpu := { pc := 0x2000, mem := vheMsrProgram,
             regs := RegFile.zero.set (x 0) 0x55 }
    sys := { currentEl := .el2, pstate := { el := .el2 },
             hcrEl2 := hcrE2hBit } }

theorem vhe_msr_mrs_exec_redirection :
    let s1 := match stepSystemWithSysRegs vheMsrState with
      | .running m => m
      | _ => {}
    let s2 := match stepSystemWithSysRegs s1 with
      | .running m => m
      | _ => {}
    s1.cpu.pc = 0x2004 ∧ s1.sys.sctlrEl2 = 0x55 ∧ s1.sys.sctlrEl1 = 0 ∧
    s2.cpu.pc = 0x2008 ∧ s2.cpu.getReg (x 1) = 0x55 ∧
    s2.sys.sctlrEl1 = 0 := by
  native_decide

theorem scr_tmea_sync_external_abort_routing :
    scrTmeaBit = 0x8000000000000 ∧
    let aState (el : ExceptionLevel) (hcr scr : UInt64) : MachineState :=
      let m := teaState el hcr scr
      { m with sys := { m.sys with pstate := { m.sys.pstate with a := true } } }
    syncExternalAbortTarget (aState .el0 0 scrTmeaBit) = .el3 ∧
    syncExternalAbortTarget (aState .el1 0 scrTmeaBit) = .el3 ∧
    syncExternalAbortTarget (aState .el2 0 scrTmeaBit) = .el3 ∧
    syncExternalAbortTarget (aState .el3 0 scrTmeaBit) = .el3 ∧
    syncExternalAbortTarget (aState .el1 hcrTeaBit scrTmeaBit) = .el2 ∧
    syncExternalAbortTarget (aState .el0 hcrTeaBit scrTmeaBit) = .el2 ∧
    syncExternalAbortTarget
      (aState .el0 (hcrE2hBit ||| hcrTgeBit) scrTmeaBit) = .el2 ∧
    syncExternalAbortTarget (teaState .el1 0 scrTmeaBit) = .el1 ∧
    syncExternalAbortTarget (teaState .el2 0 scrTmeaBit) = .el2 ∧
    syncExternalAbortTarget (aState .el1 0 0) = .el1 ∧
    let rEl1 := takeSynchronousExternalAbort
      (aState .el1 0 scrTmeaBit) (dataAbortEsr .externalAbort) 0x1234
    let rEl2 := takeSynchronousExternalAbort
      (aState .el2 0 scrTmeaBit) (dataAbortEsr .externalAbort) 0x5678
    let rTea := takeSynchronousExternalAbort
      (aState .el1 hcrTeaBit scrTmeaBit) (dataAbortEsr .externalAbort) 0
    rEl1.sys.currentEl = .el3 ∧ rEl1.cpu.pc = 0x600400 ∧
    rEl1.sys.elrEl3 = 0x2000 ∧
    rEl1.sys.esrEl3 = 0x90000010 ∧ rEl1.sys.farEl3 = 0x1234 ∧
    rEl2.sys.currentEl = .el3 ∧ rEl2.cpu.pc = 0x600400 ∧
    rEl2.sys.elrEl3 = 0x2000 ∧
    rEl2.sys.esrEl3 = 0x90000010 ∧ rEl2.sys.farEl3 = 0x5678 ∧
    rTea.sys.currentEl = .el2 ∧ rTea.cpu.pc = 0x800400 := by
  native_decide

theorem scr_ease_sync_external_abort_vector :
    scrEaseBit = 0x80000 ∧
    let aState (el : ExceptionLevel) (hcr scr : UInt64) : MachineState :=
      let m := teaState el hcr scr
      { m with sys := { m.sys with pstate := { m.sys.pstate with a := true } } }
    let rEase := takeSynchronousExternalAbort
      (aState .el1 0 (scrTmeaBit ||| scrEaseBit))
      (dataAbortEsr .externalAbort) 0x1234
    let rNoEase := takeSynchronousExternalAbort
      (aState .el1 0 scrTmeaBit)
      (dataAbortEsr .externalAbort) 0x1234
    let rEl2Ease := takeSynchronousExternalAbort
      (aState .el2 0 (scrTmeaBit ||| scrEaseBit))
      (dataAbortEsr .externalAbort) 0x5678
    let rTeaEase := takeSynchronousExternalAbort
      (aState .el1 hcrTeaBit (scrTmeaBit ||| scrEaseBit))
      (dataAbortEsr .externalAbort) 0
    rEase.sys.currentEl = .el3 ∧ rEase.cpu.pc = 0x600580 ∧
    rEase.sys.elrEl3 = 0x2000 ∧
    rEase.sys.esrEl3 = 0x90000010 ∧ rEase.sys.farEl3 = 0x1234 ∧
    rNoEase.sys.currentEl = .el3 ∧ rNoEase.cpu.pc = 0x600400 ∧
    rEl2Ease.sys.currentEl = .el3 ∧ rEl2Ease.cpu.pc = 0x600580 ∧
    rEl2Ease.sys.farEl3 = 0x5678 ∧
    rTeaEase.sys.currentEl = .el2 ∧ rTeaEase.cpu.pc = 0x800400 ∧
    rTeaEase.sys.esrEl2 = 0x90000010 := by
  native_decide
