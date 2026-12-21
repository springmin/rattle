-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME/SVE access checks, streaming/ZA state traps and exception routing. -/

def smeTrapState (el : ExceptionLevel) (cpacr cptr hcr : UInt64)
    (sm za : Bool) : MachineState :=
  { cpu := { pc := 0x2000, sme := { sm := sm, zaActive := za } }
    sys := { currentEl := el, pstate := { el := el },
             cpacrEl1 := cpacr, cptrEl2 := cptr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def cpacrAllowAll : UInt64 := 0x03330000

theorem sme_access_trap_esr_values :
    esrForSmeAccessTrap .accessTrap = 0x76000000 ∧
    esrForSmeAccessTrap .streaming = 0x76000001 ∧
    esrForSmeAccessTrap .notStreaming = 0x76000002 ∧
    esrForSmeAccessTrap .inactiveZA = 0x76000003 ∧
    esrForSmeAccessTrap .inaccessibleZT0 = 0x76000004 ∧
    esrForSveAccessTrap = 0x66000000 ∧
    esrForFpAccessTrap = 0x1E000000 := by
  decide +kernel

theorem sme_enabled_cpacr_matrix :
    let deny := smeTrapState .el1 0 0 0 false false
    let el1Only := smeTrapState .el1 0x01300000 0 0 false false
    let el0Only := smeTrapState .el0 0x01300000 0 0 false false
    let fpDisabled := smeTrapState .el1 0x03000000 0 0 false false
    let allow := smeTrapState .el1 cpacrAllowAll 0 0 false false
    checkSmeEnabledTarget deny =
        some { kind := .sme .accessTrap, target := .el1 } ∧
    checkSmeEnabledTarget el1Only = none ∧
    checkSmeEnabledTarget el0Only =
        some { kind := .sme .accessTrap, target := .el1 } ∧
    checkSmeEnabledTarget fpDisabled =
        some { kind := .fpAccess, target := .el1 } ∧
    checkSmeEnabledTarget allow = none := by
  decide +kernel

theorem sme_enabled_cptr_nonvhe_matrix :
    let tsm := smeTrapState .el1 cpacrAllowAll 0x1000 0 false false
    let tfp := smeTrapState .el1 cpacrAllowAll 0x400 0 false false
    let allow := smeTrapState .el1 cpacrAllowAll 0 0 false false
    let tsmEl0 := smeTrapState .el0 cpacrAllowAll 0x1000 0 false false
    checkSmeEnabledTarget tsm =
        some { kind := .sme .accessTrap, target := .el2 } ∧
    checkSmeEnabledTarget tfp =
        some { kind := .fpAccess, target := .el2 } ∧
    checkSmeEnabledTarget allow = none ∧
    checkSmeEnabledTarget tsmEl0 =
        some { kind := .sme .accessTrap, target := .el2 } := by
  decide +kernel

theorem sme_enabled_cptr_vhe_matrix :
    let e2h := hcrE2hBit
    let e2hTge := hcrE2hBit ||| hcrTgeBit
    let noField := smeTrapState .el2 cpacrAllowAll 0 e2h false false
    let el1Only := smeTrapState .el2 cpacrAllowAll 0x01330000 e2h false false
    let el0HostOnly := smeTrapState .el0 0 0x01330000 e2hTge false false
    let el0NonHost := smeTrapState .el0 cpacrAllowAll 0x01330000 e2h false false
    let allow := smeTrapState .el2 cpacrAllowAll 0x03330000 e2h false false
    checkSmeEnabledTarget noField =
        some { kind := .sme .accessTrap, target := .el2 } ∧
    checkSmeEnabledTarget el1Only = none ∧
    checkSmeEnabledTarget el0HostOnly =
        some { kind := .sme .accessTrap, target := .el2 } ∧
    checkSmeEnabledTarget el0NonHost = none ∧
    checkSmeEnabledTarget allow = none := by
  decide +kernel

theorem sve_enabled_matrix :
    let el1Deny := smeTrapState .el1 0x00300000 0 0 false false
    let el1FpDeny := smeTrapState .el1 0x00030000 0 0 false false
    let el1Allow := smeTrapState .el1 cpacrAllowAll 0 0 false false
    let streamingIgnoresZen := smeTrapState .el1 0x03300000 0 0 true false
    let streamingDeny := smeTrapState .el1 0x00300000 0 0 true false
    let el2Tz := smeTrapState .el2 0 0x100 0 false false
    checkSveEnabledTarget el1Deny =
        some { kind := .sveAccess, target := .el1 } ∧
    checkSveEnabledTarget el1FpDeny =
        some { kind := .fpAccess, target := .el1 } ∧
    checkSveEnabledTarget el1Allow = none ∧
    checkSveEnabledTarget streamingIgnoresZen = none ∧
    checkSveEnabledTarget streamingDeny =
        some { kind := .sme .accessTrap, target := .el1 } ∧
    checkSveEnabledTarget el2Tz =
        some { kind := .sveAccess, target := .el2 } := by
  decide +kernel

theorem streaming_and_za_state_matrix :
    let allowEl1 := smeTrapState .el1 cpacrAllowAll 0 0 false false
    let allowEl0 := smeTrapState .el0 cpacrAllowAll 0 0 false false
    let smOnly := smeTrapState .el1 cpacrAllowAll 0 0 true false
    let smZa := smeTrapState .el1 cpacrAllowAll 0 0 true true
    let zaOnly := smeTrapState .el1 cpacrAllowAll 0 0 false true
    checkStreamingSveEnabledTarget allowEl1 =
        some { kind := .sme .notStreaming, target := .el1 } ∧
    checkStreamingSveEnabledTarget smOnly = none ∧
    checkStreamingSveAndZaEnabledTarget allowEl1 =
        some { kind := .sme .notStreaming, target := .el1 } ∧
    checkStreamingSveAndZaEnabledTarget smOnly =
        some { kind := .sme .inactiveZA, target := .el1 } ∧
    checkStreamingSveAndZaEnabledTarget smZa = none ∧
    checkStreamingSveAndZaEnabledTarget
        (smeTrapState .el0 cpacrAllowAll 0 0 true false) =
      some { kind := .sme .inactiveZA, target := .el0 } ∧
    checkSmeAndZaEnabledTarget allowEl1 =
        some { kind := .sme .inactiveZA, target := .el1 } ∧
    checkSmeAndZaEnabledTarget zaOnly = none ∧
    checkSmeZt0EnabledTarget allowEl1 =
        some { kind := .sme .inactiveZA, target := .el1 } ∧
    checkSmeZt0EnabledTarget zaOnly = none ∧
    checkSmeAndZaEnabledTarget allowEl0 =
        some { kind := .sme .inactiveZA, target := .el0 } := by
  decide +kernel

theorem access_trap_routing_el0 :
    let deny := smeTrapState .el0 0 0 0 false false
    let tge := smeTrapState .el0 0 0 hcrTgeBit false false
    let tr := match checkSmeEnabledTarget deny with
      | some t => takeAccessTrap deny t
      | none => {}
    let tr2 := match checkSmeEnabledTarget tge with
      | some t => takeAccessTrap tge t
      | none => {}
    tr.sys.currentEl = .el1 ∧
    tr.cpu.pc = 0x400400 ∧
    tr.sys.elrEl1 = 0x2000 ∧
    tr.sys.esrEl1 = 0x76000000 ∧
    tr.sys.spsrEl1.el = .el0 ∧
    tr2.sys.currentEl = .el2 ∧
    tr2.cpu.pc = 0x800400 ∧
    tr2.sys.elrEl2 = 0x2000 ∧
    tr2.sys.esrEl2 = 0x76000000 ∧
    tr2.sys.spsrEl2.el = .el0 := by
  decide +kernel

theorem access_trap_routing_streaming_sp :
    let s0 := smeTrapState .el1 cpacrAllowAll 0 0 false false
    let s1 := { s0 with sys := { s0.sys with pstate := { s0.sys.pstate with spSel := true } } }
    let r0 := match checkStreamingSveAndZaEnabledTarget s0 with
      | some t => takeAccessTrap s0 t
      | none => {}
    let r1 := match checkStreamingSveAndZaEnabledTarget s1 with
      | some t => takeAccessTrap s1 t
      | none => {}
    r0.sys.currentEl = .el1 ∧
    r0.cpu.pc = 0x400000 ∧
    r0.sys.elrEl1 = 0x2000 ∧
    r0.sys.esrEl1 = 0x76000002 ∧
    r1.sys.currentEl = .el1 ∧
    r1.cpu.pc = 0x400200 ∧
    r1.sys.elrEl1 = 0x2000 ∧
    r1.sys.esrEl1 = 0x76000002 := by
  decide +kernel

theorem access_trap_routing_el2_el3 :
    let el1Cptr := smeTrapState .el1 cpacrAllowAll 0x1000 0 false false
    let r2 := match checkSmeEnabledTarget el1Cptr with
      | some t => takeAccessTrap el1Cptr t
      | none => {}
    let el1 := smeTrapState .el1 cpacrAllowAll 0 0 false false
    let r3 := takeAccessTrap el1 { kind := .sme .inaccessibleZT0, target := .el3 }
    let fpTge := smeTrapState .el0 0x03000000 0 hcrTgeBit false false
    let rfp := match checkSmeEnabledTarget fpTge with
      | some t => takeAccessTrap fpTge t
      | none => {}
    let sveTge := smeTrapState .el0 0x00300000 0 hcrTgeBit false false
    let rsve := match checkSveEnabledTarget sveTge with
      | some t => takeAccessTrap sveTge t
      | none => {}
    r2.sys.currentEl = .el2 ∧
    r2.cpu.pc = 0x800400 ∧
    r2.sys.elrEl2 = 0x2000 ∧
    r2.sys.esrEl2 = 0x76000000 ∧
    r2.sys.spsrEl2.el = .el1 ∧
    r3.sys.currentEl = .el3 ∧
    r3.cpu.pc = 0x600400 ∧
    r3.sys.elrEl3 = 0x2000 ∧
    r3.sys.esrEl3 = 0x76000004 ∧
    r3.sys.security = .secure ∧
    rfp.sys.currentEl = .el2 ∧
    rfp.sys.esrEl2 = 0 ∧
    rfp.cpu.pc = 0x800400 ∧
    rsve.sys.currentEl = .el2 ∧
    rsve.sys.esrEl2 = 0x66000000 ∧
    rsve.cpu.pc = 0x800400 := by
  decide +kernel

def smeProgState (w : UInt32) (el : ExceptionLevel) (cpacr cptr hcr : UInt64)
    (sm za : Bool) : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.zero.write32 0x2000 w,
             sme := { sm := sm, zaActive := za } }
    sys := { currentEl := el, pstate := { el := el },
             cpacrEl1 := cpacr, cptrEl2 := cptr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def runExtended (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def runPlain (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_zero_za_trap_matrix :
    let w := encode (.vFp (.misc .smeZeroZa))
    let denied := runExtended (smeProgState w .el1 0 0 0 false false)
    let inactive := runExtended (smeProgState w .el1 cpacrAllowAll 0 0 false false)
    let allowed := runExtended (smeProgState w .el1 cpacrAllowAll 0 0 false true)
    let tge := runExtended (smeProgState w .el0 0 0 hcrTgeBit false false)
    denied.sys.currentEl = .el1 ∧
    denied.cpu.pc = 0x400000 ∧
    denied.sys.elrEl1 = 0x2000 ∧
    denied.sys.esrEl1 = 0x76000000 ∧
    inactive.sys.currentEl = .el1 ∧
    inactive.cpu.pc = 0x400000 ∧
    inactive.sys.elrEl1 = 0x2000 ∧
    inactive.sys.esrEl1 = 0x76000003 ∧
    allowed.sys.currentEl = .el1 ∧
    allowed.cpu.pc = 0x2004 ∧
    tge.sys.currentEl = .el2 ∧
    tge.cpu.pc = 0x800400 ∧
    tge.sys.elrEl2 = 0x2000 ∧
    tge.sys.esrEl2 = 0x76000000 ∧
    tge.sys.spsrEl2.el = .el0 := by
  decide +kernel

theorem sme_mova_state_trap_matrix :
    let w := encode (.vFp (.misc (.smeMova true 32 false 0 (x 12) 0 0 (x 0))))
    let noSm := runExtended (smeProgState w .el1 cpacrAllowAll 0 0 false true)
    let noZa := runExtended (smeProgState w .el1 cpacrAllowAll 0 0 true false)
    let ok := runExtended (smeProgState w .el1 cpacrAllowAll 0 0 true true)
    let host := runExtended
      (smeProgState w .el0 0 0 (hcrE2hBit ||| hcrTgeBit) true true)
    noSm.sys.currentEl = .el1 ∧
    noSm.cpu.pc = 0x400000 ∧
    noSm.sys.elrEl1 = 0x2000 ∧
    noSm.sys.esrEl1 = 0x76000002 ∧
    noZa.sys.currentEl = .el1 ∧
    noZa.cpu.pc = 0x400000 ∧
    noZa.sys.elrEl1 = 0x2000 ∧
    noZa.sys.esrEl1 = 0x76000003 ∧
    ok.sys.currentEl = .el1 ∧
    ok.cpu.pc = 0x2004 ∧
    host.sys.currentEl = .el2 ∧
    host.cpu.pc = 0x800400 ∧
    host.sys.elrEl2 = 0x2000 ∧
    host.sys.esrEl2 = 0x76000000 := by
  decide +kernel

theorem sme_zt0_and_smstart_traps :
    let ztW := encode (.vFp (.misc .smeZeroZt0))
    let smW := encode (.vFp (.misc (.smeControl true true true)))
    let ztDeny := runExtended
      (smeProgState ztW .el1 cpacrAllowAll 0 0 false false)
    let ztOk := runExtended
      (smeProgState ztW .el1 cpacrAllowAll 0 0 false true)
    let smDeny := runExtended (smeProgState smW .el1 0 0 0 false false)
    let smOk := runExtended
      (smeProgState smW .el1 cpacrAllowAll 0 0 false false)
    ztDeny.sys.currentEl = .el1 ∧
    ztDeny.cpu.pc = 0x400000 ∧
    ztDeny.sys.esrEl1 = 0x76000003 ∧
    ztOk.sys.currentEl = .el1 ∧
    ztOk.cpu.pc = 0x2004 ∧
    ztOk.cpu.sme.zt0.getWord 0 = 0 ∧
    smDeny.sys.currentEl = .el1 ∧
    smDeny.cpu.pc = 0x400000 ∧
    smDeny.sys.esrEl1 = 0x76000000 ∧
    smOk.sys.currentEl = .el1 ∧
    smOk.cpu.pc = 0x2004 ∧
    smOk.cpu.sme.sm = true ∧
    smOk.cpu.sme.zaActive = true := by
  decide +kernel

theorem sve_and_svcr_system_access :
    let sveW := encode (.vFp (.misc (.svePtrue false 8 0 31)))
    let svcrRead := encode (.mrs (x 0) .svcr)
    let sveDeny := runExtended
      (smeProgState sveW .el1 0x00300000 0 0 false false)
    let sveOk := runExtended
      (smeProgState sveW .el1 cpacrAllowAll 0 0 false false)
    let readDeny := runExtended
      (smeProgState svcrRead .el0 0 0 0 false false)
    let readOk := runExtended
      (smeProgState svcrRead .el0 cpacrAllowAll 0 0 false false)
    sveDeny.sys.currentEl = .el1 ∧
    sveDeny.cpu.pc = 0x400000 ∧
    sveDeny.sys.elrEl1 = 0x2000 ∧
    sveDeny.sys.esrEl1 = 0x66000000 ∧
    sveOk.sys.currentEl = .el1 ∧
    sveOk.cpu.pc = 0x2004 ∧
    readDeny.sys.currentEl = .el1 ∧
    readDeny.cpu.pc = 0x400400 ∧
    readDeny.sys.elrEl1 = 0x2000 ∧
    readDeny.sys.esrEl1 = 0x76000000 ∧
    readOk.sys.currentEl = .el0 ∧
    readOk.cpu.pc = 0x2004 := by
  decide +kernel

theorem plain_step_system_applies_access_trap :
    let w := encode (.vFp (.misc .smeZeroZa))
    let r := runPlain (smeProgState w .el1 0 0 0 false false)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400000 ∧
    r.sys.elrEl1 = 0x2000 ∧
    r.sys.esrEl1 = 0x76000000 := by
  decide +kernel
