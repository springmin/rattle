-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME state control: SMSTART/SMSTOP/SVCR resets, SMCR_EL1/2/3 EZT0 and CPTR_EL3. -/

def cpStateAllow : UInt64 := 0x03330000
def smcrEzt0 : UInt64 := 0x40000000
def cptrEl3Allow : UInt64 := 0x1100

def sampleCpu : State :=
  { pc := 0x2000
    fp := { fpsr := 0x1234 }
    sve := { vl := 128,
             z := fun j =>
               if j = (x 0) then ZReg.zero.setLane 32 0 0x1111 else ZReg.zero,
             p := fun j =>
               if j.val = 0 then PReg.zero.setWord 0 0xFFFF else PReg.zero,
             ffr := PReg.zero.setWord 0 0xAA }
    sme := { sm := false, zaActive := false,
             za := fun j =>
               if j.val = 0 then ZReg.zero.setLane 8 0 0x55 else ZReg.zero,
             zt0 := ZReg.zero.setWord 0 0xABCD } }

def runOne (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem smstart_sm_only_resets_sve_not_za :
    let s := runOne sampleCpu (.vFp (.misc (.smeControl true true false)))
    s.pc = 0x2004 ∧
    s.sme.sm = true ∧
    s.sme.zaActive = false ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.sve.getP 0).getWord 0 = 0 ∧
    s.sve.ffr.getWord 0 = 0 ∧
    s.fp.fpsr = 0x0800009F ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0x55 ∧
    s.sme.zt0.getWord 0 = 0xABCD := by
  native_decide

theorem smstart_za_only_resets_za_not_sve :
    let s := runOne sampleCpu (.vFp (.misc (.smeControl true false true)))
    s.pc = 0x2004 ∧
    s.sme.sm = false ∧
    s.sme.zaActive = true ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x1111 ∧
    (s.sve.getP 0).getWord 0 = 0xFFFF ∧
    s.sve.ffr.getWord 0 = 0xAA ∧
    s.fp.fpsr = 0x1234 ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0 ∧
    s.sme.zt0.getWord 0 = 0 := by
  native_decide

theorem smstart_both_resets_sve_and_za :
    let s := runOne sampleCpu (.vFp (.misc (.smeControl true true true)))
    s.sme.sm = true ∧ s.sme.zaActive = true ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.sve.getP 0).getWord 0 = 0 ∧
    s.sve.ffr.getWord 0 = 0 ∧
    s.fp.fpsr = 0x0800009F ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0 ∧
    s.sme.zt0.getWord 0 = 0 := by
  native_decide

theorem smstart_idempotent_preserves_state :
    let already := { sampleCpu with
      sme := { sampleCpu.sme with sm := true, zaActive := true } }
    let s := runOne already (.vFp (.misc (.smeControl true true true)))
    (s.sve.getZ (x 0)).getLane 32 0 = 0x1111 ∧
    (s.sve.getP 0).getWord 0 = 0xFFFF ∧
    s.sve.ffr.getWord 0 = 0xAA ∧
    s.fp.fpsr = 0x1234 ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0x55 ∧
    s.sme.zt0.getWord 0 = 0xABCD := by
  native_decide

theorem smstop_sm_resets_sve_only :
    let smOn := { sampleCpu with
      sme := { sampleCpu.sme with sm := true } }
    let s := runOne smOn (.vFp (.misc (.smeControl false true false)))
    s.sme.sm = false ∧ s.sme.zaActive = false ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.sve.getP 0).getWord 0 = 0 ∧
    s.sve.ffr.getWord 0 = 0 ∧
    s.fp.fpsr = 0x0800009F ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0x55 ∧
    s.sme.zt0.getWord 0 = 0xABCD := by
  native_decide

theorem smstop_za_preserves_architectural_arbitrary_state :
    let zaOn := { sampleCpu with
      sme := { sampleCpu.sme with zaActive := true } }
    let s := runOne zaOn (.vFp (.misc (.smeControl false false true)))
    s.sme.sm = false ∧ s.sme.zaActive = false ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0x1111 ∧
    (s.sve.getP 0).getWord 0 = 0xFFFF ∧
    s.sve.ffr.getWord 0 = 0xAA ∧
    s.fp.fpsr = 0x1234 ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0x55 ∧
    s.sme.zt0.getWord 0 = 0xABCD := by
  native_decide

def sampleMachine : MachineState :=
  { cpu := sampleCpu
    sys := { currentEl := .el1, pstate := { el := .el1 },
             cpacrEl1 := cpStateAllow, cptrEl3 := cptrEl3Allow,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem svcr_write_reset_semantics :
    let s1 := writeSysReg sampleMachine .svcr 1
    let s2 := writeSysReg sampleMachine .svcr 2
    let s3 := writeSysReg sampleMachine .svcr 3
    readSysReg s1 .svcr = 1 ∧
    s1.cpu.sme.sm = true ∧ s1.cpu.sme.zaActive = false ∧
    (s1.cpu.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    s1.cpu.fp.fpsr = 0x0800009F ∧
    (smeGetRow s1.cpu.sme 0).getLane 8 0 = 0x55 ∧
    s1.cpu.sme.zt0.getWord 0 = 0xABCD ∧
    readSysReg s2 .svcr = 2 ∧
    s2.cpu.sme.sm = false ∧ s2.cpu.sme.zaActive = true ∧
    (s2.cpu.sve.getZ (x 0)).getLane 32 0 = 0x1111 ∧
    s2.cpu.fp.fpsr = 0x1234 ∧
    (smeGetRow s2.cpu.sme 0).getLane 8 0 = 0 ∧
    s2.cpu.sme.zt0.getWord 0 = 0 ∧
    s3.cpu.sme.sm = true ∧ s3.cpu.sme.zaActive = true ∧
    (s3.cpu.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    s3.cpu.fp.fpsr = 0x0800009F ∧
    (smeGetRow s3.cpu.sme 0).getLane 8 0 = 0 ∧
    s3.cpu.sme.zt0.getWord 0 = 0 := by
  native_decide

theorem svcr_msr_system_step_resets_state :
    let m := { sampleMachine with
      cpu := { sampleCpu with
        mem := Memory.zero.write32 0x2000 (encode (.msr .svcr (x 1))),
        regs := RegFile.zero.set (x 1) 3 } }
    let s := match stepSystemWithSysRegs m with
      | .running m' => m'
      | _ => {}
    s.cpu.pc = 0x2004 ∧
    readSysReg s .svcr = 3 ∧
    s.cpu.sme.sm = true ∧ s.cpu.sme.zaActive = true ∧
    (s.cpu.sve.getZ (x 0)).getLane 32 0 = 0 ∧
    (s.cpu.sve.getP 0).getWord 0 = 0 ∧
    s.cpu.sve.ffr.getWord 0 = 0 ∧
    s.cpu.fp.fpsr = 0x0800009F ∧
    (smeGetRow s.cpu.sme 0).getLane 8 0 = 0 ∧
    s.cpu.sme.zt0.getWord 0 = 0 := by
  native_decide

theorem smcr_cptr_encodings :
    encode (.mrs (x 0) .smcrEl1) = 0xD53812C0 ∧
    encode (.msr .smcrEl1 (x 1)) = 0xD51812C1 ∧
    encode (.mrs (x 0) .smcrEl2) = 0xD53C12C0 ∧
    encode (.msr .smcrEl2 (x 1)) = 0xD51C12C1 ∧
    encode (.mrs (x 0) .smcrEl3) = 0xD53E12C0 ∧
    encode (.msr .smcrEl3 (x 1)) = 0xD51E12C1 ∧
    encode (.mrs (x 0) .cptrEl3) = 0xD53E1140 ∧
    encode (.msr .cptrEl3 (x 1)) = 0xD51E1141 := by
  decide +kernel

theorem smcr_cptr_roundtrip :
    decode? (encode (.mrs (x 0) .smcrEl1)) = some (.mrs (x 0) .smcrEl1) ∧
    decode? (encode (.msr .smcrEl1 (x 1))) = some (.msr .smcrEl1 (x 1)) ∧
    decode? (encode (.mrs (x 0) .smcrEl2)) = some (.mrs (x 0) .smcrEl2) ∧
    decode? (encode (.msr .smcrEl2 (x 1))) = some (.msr .smcrEl2 (x 1)) ∧
    decode? (encode (.mrs (x 0) .smcrEl3)) = some (.mrs (x 0) .smcrEl3) ∧
    decode? (encode (.msr .smcrEl3 (x 1))) = some (.msr .smcrEl3 (x 1)) ∧
    decode? (encode (.mrs (x 0) .cptrEl3)) = some (.mrs (x 0) .cptrEl3) ∧
    decode? (encode (.msr .cptrEl3 (x 1))) = some (.msr .cptrEl3 (x 1)) := by
  decide +kernel

namespace Arm64

def MachineState.setEl (m : MachineState) (el : ExceptionLevel) : MachineState :=
  { m with
      sys := { m.sys with
        currentEl := el
        pstate := { el := el } } }

def MachineState.withVheHost (m : MachineState) : MachineState :=
  { m with
      sys := { m.sys with
        currentEl := .el2
        pstate := { el := .el2 }
        hcrEl2 := hcrE2hBit
        smcrEl1 := 0x11111111
        smcrEl2 := 0x22222222 } }

def MachineState.asHostEl0 (m : MachineState) : MachineState :=
  { m with
      sys := { m.sys with
        currentEl := .el0
        pstate := { el := .el0 }
        hcrEl2 := hcrE2hBit ||| hcrTgeBit } }

end Arm64

theorem smcr_cptr_privilege_matrix :
    sysRegClass .smcrEl1 = .el1 ∧
    sysRegClass .smcrEl2 = .el2 ∧
    sysRegClass .smcrEl3 = .el3 ∧
    sysRegClass .cptrEl3 = .el3 ∧
    sysRegTrapTarget (({} : MachineState).setEl .el0) .smcrEl1 false = .toEl1 ∧
    sysRegTrapTarget (({} : MachineState).setEl .el1) .smcrEl1 false = SysRegTrapTarget.none ∧
    sysRegTrapTarget (({} : MachineState).setEl .el2) .smcrEl2 false = SysRegTrapTarget.none ∧
    sysRegTrapTarget (({} : MachineState).setEl .el1) .smcrEl2 false = .toEl2 ∧
    sysRegTrapTarget (({} : MachineState).setEl .el2) .smcrEl3 false = .toEl3 ∧
    sysRegTrapTarget (({} : MachineState).setEl .el2) .cptrEl3 false = .toEl3 ∧
    sysRegTrapTarget (({} : MachineState).setEl .el3) .smcrEl3 false = SysRegTrapTarget.none ∧
    sysRegTrapTarget (({} : MachineState).setEl .el3) .cptrEl3 false = SysRegTrapTarget.none := by
  decide +kernel


theorem smcr_cptr_rw_and_vhe_redirect :
    let m := sampleMachine
    let w := writeSysReg m .smcrEl1 0x8000000F
    let vhe := m.withVheHost
    readSysReg w .smcrEl1 = 0x8000000F ∧
    vheSysRegRedirect vhe .smcrEl1 = .smcrEl2 ∧
    readSysReg vhe .smcrEl1 = 0x22222222 := by
  native_decide

def accessState (cpacr cptr cptr3 : UInt64)
    (smcr1 smcr2 smcr3 : UInt64) (sm za : Bool) : MachineState :=
  { cpu := { pc := 0x2000, sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             cpacrEl1 := cpacr, cptrEl2 := cptr, cptrEl3 := cptr3,
             smcrEl1 := smcr1, smcrEl2 := smcr2, smcrEl3 := smcr3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cptr_el3_access_checks :
    let allow := accessState cpStateAllow 0 cptrEl3Allow smcrEzt0 smcrEzt0 smcrEzt0 false false
    let noSme := accessState cpStateAllow 0 0x100 smcrEzt0 smcrEzt0 smcrEzt0 false false
    let noSve := accessState cpStateAllow 0 0x1000 smcrEzt0 smcrEzt0 smcrEzt0 false false
    let tfp := accessState cpStateAllow 0 0x1500 smcrEzt0 smcrEzt0 smcrEzt0 false false
    checkSmeEnabledTarget allow = none ∧
    checkOriginalSveEnabledTarget allow = none ∧
    checkSmeEnabledTarget noSme =
      some { kind := .sme .accessTrap, target := .el3 } ∧
    checkOriginalSveEnabledTarget noSme = none ∧
    checkSmeEnabledTarget noSve = none ∧
    checkOriginalSveEnabledTarget noSve =
      some { kind := .sveAccess, target := .el3 } ∧
    checkSmeEnabledTarget tfp =
      some { kind := .fpAccess, target := .el3 } ∧
    checkOriginalSveEnabledTarget tfp =
      some { kind := .fpAccess, target := .el3 } := by
  decide +kernel

theorem smcr_ezt0_access_checks :
    let allow := accessState cpStateAllow 0 cptrEl3Allow smcrEzt0 smcrEzt0 smcrEzt0 false true
    let noSmcr1 := accessState cpStateAllow 0 cptrEl3Allow 0 smcrEzt0 smcrEzt0 false true
    let noSmcr2 := accessState cpStateAllow 0 cptrEl3Allow smcrEzt0 0 smcrEzt0 false true
    let noSmcr3 := accessState cpStateAllow 0 cptrEl3Allow smcrEzt0 smcrEzt0 0 false true
    let inactive := accessState cpStateAllow 0 cptrEl3Allow 0 0 0 false false
    let host :=
      (accessState 0 0 cptrEl3Allow 0 smcrEzt0 smcrEzt0 false true).asHostEl0
    let hostNoSmcr2 :=
      (accessState 0 0 cptrEl3Allow smcrEzt0 0 smcrEzt0 false true).asHostEl0
    checkSmeZt0EnabledTarget allow = none ∧
    checkSmeZt0EnabledTarget noSmcr1 =
      some { kind := .sme .inaccessibleZT0, target := .el1 } ∧
    checkSmeZt0EnabledTarget noSmcr2 =
      some { kind := .sme .inaccessibleZT0, target := .el2 } ∧
    checkSmeZt0EnabledTarget noSmcr3 =
      some { kind := .sme .inaccessibleZT0, target := .el3 } ∧
    checkSmeZt0EnabledTarget inactive =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    checkSmeZt0EnabledTarget host = none ∧
    checkSmeZt0EnabledTarget hostNoSmcr2 =
      some { kind := .sme .inaccessibleZT0, target := .el2 } := by
  decide +kernel

def trapProgState (w : UInt32) (cpacr cptr cptr3 : UInt64)
    (smcr1 smcr2 smcr3 : UInt64) (sm za : Bool) : MachineState :=
  let m := accessState cpacr cptr cptr3 smcr1 smcr2 smcr3 sm za
  { m with cpu := { m.cpu with mem := Memory.zero.write32 0x2000 w } }

def runExt (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem cptr_el3_system_trap_matrix :
    let smW := encode (.vFp (.misc .smeZeroZa))
    let sveW := encode (.vFp (.misc (.svePtrue false 8 0 31)))
    let smeDeny := runExt
      (trapProgState smW cpStateAllow 0 0 smcrEzt0 smcrEzt0 smcrEzt0 false true)
    let sveDeny := runExt
      (trapProgState sveW cpStateAllow 0 0x1000 smcrEzt0 smcrEzt0 smcrEzt0 false false)
    smeDeny.sys.currentEl = .el3 ∧
    smeDeny.cpu.pc = 0x600400 ∧
    smeDeny.sys.elrEl3 = 0x2000 ∧
    smeDeny.sys.esrEl3 = 0x76000000 ∧
    smeDeny.sys.security = .secure ∧
    sveDeny.sys.currentEl = .el3 ∧
    sveDeny.cpu.pc = 0x600400 ∧
    sveDeny.sys.elrEl3 = 0x2000 ∧
    sveDeny.sys.esrEl3 = 0x66000000 := by
  native_decide

theorem smcr_ezt0_system_trap_matrix :
    let ztW := encode (.vFp (.misc .smeZeroZt0))
    let deny1 := runExt
      (trapProgState ztW cpStateAllow 0 cptrEl3Allow 0 smcrEzt0 smcrEzt0 false true)
    let deny2 := runExt
      (trapProgState ztW cpStateAllow 0 cptrEl3Allow smcrEzt0 0 smcrEzt0 false true)
    let deny3 := runExt
      (trapProgState ztW cpStateAllow 0 cptrEl3Allow smcrEzt0 smcrEzt0 0 false true)
    let ok := runExt
      (trapProgState ztW cpStateAllow 0 cptrEl3Allow smcrEzt0 smcrEzt0 smcrEzt0 false true)
    deny1.sys.currentEl = .el1 ∧
    deny1.cpu.pc = 0x400000 ∧
    deny1.sys.elrEl1 = 0x2000 ∧
    deny1.sys.esrEl1 = 0x76000004 ∧
    deny2.sys.currentEl = .el2 ∧
    deny2.cpu.pc = 0x800400 ∧
    deny2.sys.elrEl2 = 0x2000 ∧
    deny2.sys.esrEl2 = 0x76000004 ∧
    deny3.sys.currentEl = .el3 ∧
    deny3.cpu.pc = 0x600400 ∧
    deny3.sys.elrEl3 = 0x2000 ∧
    deny3.sys.esrEl3 = 0x76000004 ∧
    ok.sys.currentEl = .el1 ∧
    ok.cpu.pc = 0x2004 ∧
    ok.cpu.sme.zt0.getWord 0 = 0 := by
  native_decide
