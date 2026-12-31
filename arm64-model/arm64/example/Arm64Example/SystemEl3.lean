-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! EL3 system registers, SCR_EL3 routing and secure/non-secure return state. -/

theorem el3_scr_el3_encodes :
    encode (.mrs (x 0) .scrEl3) = 0xD53E1100 := by decide +kernel

theorem el3_vbar_el3_encodes :
    encode (.mrs (x 0) .vbarEl3) = 0xD53EC000 := by decide +kernel

theorem el3_elr_el3_encodes :
    encode (.mrs (x 0) .elrEl3) = 0xD53E4020 := by decide +kernel

theorem el3_spsr_el3_encodes :
    encode (.mrs (x 0) .spsrEl3) = 0xD53E4000 := by decide +kernel

theorem el3_esr_el3_encodes :
    encode (.mrs (x 0) .esrEl3) = 0xD53E5200 := by decide +kernel

theorem el3_far_el3_encodes :
    encode (.mrs (x 0) .farEl3) = 0xD53E6000 := by decide +kernel

theorem el3_sctlr_el3_encodes :
    encode (.mrs (x 0) .sctlrEl3) = 0xD53E1000 := by decide +kernel

theorem el3_ttbr0_el3_encodes :
    encode (.mrs (x 0) .ttbr0El3) = 0xD53E2000 := by decide +kernel

theorem el3_tcr_el3_encodes :
    encode (.mrs (x 0) .tcrEl3) = 0xD53E2040 := by decide +kernel

theorem el3_mair_el3_encodes :
    encode (.mrs (x 0) .mairEl3) = 0xD53EA200 := by decide +kernel

theorem el3_msr_scr_encodes :
    encode (.msr .scrEl3 (x 0)) = 0xD51E1100 := by decide +kernel

theorem el3_scr_roundtrip :
    decode? (encode (.mrs (x 0) .scrEl3)) = some (.mrs (x 0) .scrEl3) := by
  decide +kernel

theorem el3_vbar_roundtrip :
    decode? (encode (.msr .vbarEl3 (x 3))) = some (.msr .vbarEl3 (x 3)) := by
  decide +kernel

theorem el3_sysreg_pure_roundtrip :
    let m0 : MachineState := { sys := { currentEl := .el3, pstate := { el := .el3 } } }
    let m1 := writeSysReg m0 .scrEl3 0x31
    let m2 := writeSysReg m1 .vbarEl3 0x600000
    let m3 := writeSysReg m2 .elrEl3 0x1234
    let m4 := writeSysReg m3 .spsrEl3 0xA00003C0
    let m5 := writeSysReg m4 .esrEl3 0x56000042
    let m6 := writeSysReg m5 .farEl3 0x2000
    let m7 := writeSysReg m6 .sctlrEl3 0x1000
    let m8 := writeSysReg m7 .ttbr0El3 0x4000
    let m9 := writeSysReg m8 .tcrEl3 0x2000
    let m10 := writeSysReg m9 .mairEl3 0xFF00
    readSysReg m10 .scrEl3 = 0x31 ∧
    readSysReg m10 .vbarEl3 = 0x600000 ∧
    readSysReg m10 .elrEl3 = 0x1234 ∧
    readSysReg m10 .spsrEl3 = 0xA00003C0 ∧
    readSysReg m10 .esrEl3 = 0x56000042 ∧
    readSysReg m10 .farEl3 = 0x2000 ∧
    readSysReg m10 .sctlrEl3 = 0x1000 ∧
    readSysReg m10 .ttbr0El3 = 0x4000 ∧
    readSysReg m10 .tcrEl3 = 0x2000 ∧
    readSysReg m10 .mairEl3 = 0xFF00 ∧
    m10.sys.security = .secure := by
  decide +kernel

def el3ExecProgram : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.msr .scrEl3 (x 1)))
  let mem := mem.write32 0x1004 (encode (.mrs (x 2) .scrEl3))
  let mem := mem.write32 0x1008 (encode (.msr .vbarEl3 (x 1)))
  let mem := mem.write32 0x100C (encode (.mrs (x 3) .vbarEl3))
  let mem := mem.write32 0x1010 (encode (.msr .elrEl3 (x 1)))
  let mem := mem.write32 0x1014 (encode (.mrs (x 4) .elrEl3))
  let mem := mem.write32 0x1018 (encode (.msr .spsrEl3 (x 5)))
  let mem := mem.write32 0x101C (encode (.mrs (x 6) .spsrEl3))
  let mem := mem.write32 0x1020 (encode (.msr .farEl3 (x 1)))
  let mem := mem.write32 0x1024 (encode (.mrs (x 7) .farEl3))
  mem.write32 0x1028 (encode (.mrs (x 8) .currentEl))

def el3ExecStart : MachineState :=
  { cpu := { pc := 0x1000, mem := el3ExecProgram,
             regs := ((RegFile.zero.set (x 1) 0x6123456789ABCDEF).set (x 5) 0xA00003C0) }
    sys := { currentEl := .el3, pstate := { el := .el3, spSel := true } } }

def el3ExecStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => m

def el3ExecRun : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m => el3ExecRun n (el3ExecStep m)

def el3ExecFinal := el3ExecRun 11 el3ExecStart

theorem el3_exec_roundtrip :
    el3ExecFinal.cpu.getReg (x 2) = 0x6123456789ABCDEF ∧
    el3ExecFinal.cpu.getReg (x 3) = 0x6123456789ABCDEF ∧
    el3ExecFinal.cpu.getReg (x 4) = 0x6123456789ABCDEF ∧
    el3ExecFinal.cpu.getReg (x 6) = 0xA00003C0 ∧
    el3ExecFinal.cpu.getReg (x 7) = 0x6123456789ABCDEF ∧
    el3ExecFinal.cpu.getReg (x 8) = 12 ∧
    el3ExecFinal.sys.scrEl3 = 0x6123456789ABCDEF ∧
    el3ExecFinal.sys.vbarEl3 = 0x6123456789ABCDEF ∧
    el3ExecFinal.sys.elrEl3 = 0x6123456789ABCDEF ∧
    el3ExecFinal.sys.farEl3 = 0x6123456789ABCDEF ∧
    el3ExecFinal.cpu.pc = 0x102C := by
  native_decide

def el3TrapState : MachineState :=
  { cpu := { pc := 0x1000, flags := { n := true, z := false, c := true, v := false } }
    sys := { currentEl := .el0, pstate := { el := .el0, spSel := false },
             vbarEl1 := 0x400000, vbarEl3 := 0x600000,
             scrEl3 := scrIrqBit ||| scrNsBit, security := .nonSecure } }

def el3Irq := takeException el3TrapState .irq .lowerA64 0x1234 0x5678
def el3IrqReturn := eret el3Irq

theorem el3_routes_irq_and_returns_nonsecure :
    el3Irq.sys.currentEl = .el3 ∧
    el3Irq.cpu.pc = 0x600480 ∧
    el3Irq.sys.elrEl3 = 0x1000 ∧
    el3Irq.sys.esrEl3 = 0x1234 ∧
    el3Irq.sys.farEl3 = 0x5678 ∧
    el3Irq.sys.spsrEl3.el = .el0 ∧
    el3Irq.sys.spsrEl3.n = true ∧
    el3Irq.sys.security = .secure ∧
    el3Irq.sys.pstate.el = .el3 ∧
    (el3Irq.sys.pstate.d && el3Irq.sys.pstate.a &&
      el3Irq.sys.pstate.i && el3Irq.sys.pstate.f) ∧
    el3IrqReturn.cpu.pc = 0x1000 ∧
    el3IrqReturn.sys.currentEl = .el0 ∧
    el3IrqReturn.sys.pstate.el = .el0 ∧
    el3IrqReturn.sys.security = .nonSecure ∧
    el3IrqReturn.cpu.flags.n = true ∧
    el3IrqReturn.cpu.flags.c = true := by
  decide +kernel

def el3FiqState : MachineState :=
  { cpu := { pc := 0x1100 }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, vbarEl3 := 0x600000,
             scrEl3 := scrFiqBit } }

theorem el3_routes_fiq :
    let r := takeException el3FiqState .fiq .lowerA64
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x600500 ∧ r.sys.elrEl3 = 0x1100 := by
  decide +kernel

theorem el3_sync_stays_el1_when_not_el3 :
    let r := takeException el3TrapState .synchronous .lowerA64 0x56000001
    r.sys.currentEl = .el1 ∧ r.cpu.pc = 0x400400 ∧
      r.sys.elrEl1 = 0x1000 ∧ r.sys.esrEl1 = 0x56000001 := by
  decide +kernel

def el3SvcState : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
             vbarEl1 := 0x400000, vbarEl3 := 0x600000 } }

theorem el3_svc_enters_el3_vector :
    let r := svcException el3SvcState 0x42
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x600200 ∧
      r.sys.elrEl3 = 0x2000 ∧ r.sys.esrEl3 = 0x56000042 ∧
      r.sys.security = .secure := by
  decide +kernel

theorem el3_svc_eret_stays_el3 :
    let r := eret (svcException el3SvcState 0x42)
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x2000 ∧ r.sys.security = .secure := by
  decide +kernel

def el0ScrState : MachineState :=
  { sys := { currentEl := .el0, pstate := { el := .el0 }, security := .secure } }

theorem scr_write_from_lower_sets_security :
    let m := writeSysReg el0ScrState .scrEl3 1
    m.sys.scrEl3 = 1 ∧ m.sys.security = .nonSecure ∧
      readSysReg m .scrEl3 = 1 := by
  decide +kernel

/-! HVC/SMC exception instructions and EL3 system-register traps. -/

theorem hvc_encodes :
    encode (.vFp (.misc (.hvc 0x1234))) = 0xD4024682 := by decide +kernel

theorem smc_encodes :
    encode (.vFp (.misc (.smc 0xABCD))) = 0xD41579A3 := by decide +kernel

theorem hvc_roundtrip :
    decode? (encode (.vFp (.misc (.hvc 0x1234)))) =
      some (.vFp (.misc (.hvc 0x1234))) := by decide +kernel

theorem smc_roundtrip :
    decode? (encode (.vFp (.misc (.smc 0xABCD)))) =
      some (.vFp (.misc (.smc 0xABCD))) := by decide +kernel

theorem hvc_smc_esr_values :
    esrForHvc 0x1234 = 0x5A001234 ∧ esrForSmc 0xABCD = 0x5E00ABCD := by
  decide +kernel

def hvcTrapState : MachineState :=
  { cpu := { pc := 0x3000, flags := { n := true, z := false, c := true, v := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             scrEl3 := scrHceBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

def hvcTrap := hvcException hvcTrapState 0x1234
def hvcTrapReturn := eret hvcTrap

theorem hvc_enters_el2_and_returns :
    hvcTrap.sys.currentEl = .el2 ∧
    hvcTrap.cpu.pc = 0x800400 ∧
    hvcTrap.sys.elrEl2 = 0x3000 ∧
    hvcTrap.sys.esrEl2 = 0x5A001234 ∧
    hvcTrap.sys.spsrEl2.el = .el1 ∧
    hvcTrap.sys.spsrEl2.n = true ∧
    hvcTrap.sys.pstate.el = .el2 ∧
    (hvcTrap.sys.pstate.d && hvcTrap.sys.pstate.a &&
      hvcTrap.sys.pstate.i && hvcTrap.sys.pstate.f) ∧
    hvcTrapReturn.cpu.pc = 0x3000 ∧
    hvcTrapReturn.sys.currentEl = .el1 ∧
    hvcTrapReturn.sys.pstate.el = .el1 ∧
    hvcTrapReturn.cpu.flags.n = true ∧
    hvcTrapReturn.cpu.flags.c = true := by
  decide +kernel

def smcTrapState : MachineState :=
  { cpu := { pc := 0x4000, flags := { n := false, z := true, c := false, v := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl3 := 0x600000, scrEl3 := scrNsBit, security := .nonSecure } }

def smcTrap := smcException smcTrapState 0xABCD
def smcTrapReturn := eret smcTrap

theorem smc_enters_el3_and_returns_nonsecure :
    smcTrap.sys.currentEl = .el3 ∧
    smcTrap.cpu.pc = 0x600400 ∧
    smcTrap.sys.elrEl3 = 0x4000 ∧
    smcTrap.sys.esrEl3 = 0x5E00ABCD ∧
    smcTrap.sys.spsrEl3.el = .el1 ∧
    smcTrap.sys.spsrEl3.z = true ∧
    smcTrap.sys.pstate.el = .el3 ∧
    smcTrap.sys.security = .secure ∧
    smcTrapReturn.cpu.pc = 0x4000 ∧
    smcTrapReturn.sys.currentEl = .el1 ∧
    smcTrapReturn.sys.security = .nonSecure ∧
    smcTrapReturn.cpu.flags.z = true := by
  decide +kernel

def smcFromEl3State : MachineState :=
  { cpu := { pc := 0x5000 }
    sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
             vbarEl3 := 0x600000 } }

theorem smc_from_el3_uses_current_spx :
    let r := smcException smcFromEl3State 0x11
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x600200 ∧
      r.sys.elrEl3 = 0x5000 ∧ r.sys.esrEl3 = 0x5E000011 := by
  decide +kernel

def hvcProgram : Memory :=
  Memory.zero.write32 0x3000 (encode (.vFp (.misc (.hvc 0x1234))))

def hvcExecStart : MachineState :=
  { cpu := { pc := 0x3000, mem := hvcProgram }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             scrEl3 := scrHceBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

def hvcExecAfter : MachineState :=
  match stepSystem hvcExecStart with
  | .running m => m
  | _ => {}

theorem hvc_exec_enters_el2 :
    hvcExecAfter.sys.currentEl = .el2 ∧
    hvcExecAfter.cpu.pc = 0x800400 ∧
    hvcExecAfter.sys.elrEl2 = 0x3004 ∧
    hvcExecAfter.sys.esrEl2 = 0x5A001234 := by
  native_decide

def smcProgram : Memory :=
  let mem := Memory.zero.write32 0x4000 (encode (.vFp (.misc (.smc 0xABCD))))
  mem.write32 0x600400 (encode .eret)

def smcExecStart : MachineState :=
  { cpu := { pc := 0x4000, mem := smcProgram,
             flags := { n := false, z := true, c := false, v := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl3 := 0x600000, scrEl3 := scrNsBit, security := .nonSecure } }

def smcExecStep1 : MachineState :=
  match stepSystem smcExecStart with
  | .running m => m
  | _ => {}

def smcExecStep2 : MachineState :=
  match stepSystem smcExecStep1 with
  | .running m => m
  | _ => {}

theorem smc_exec_and_eret_roundtrip :
    smcExecStep1.sys.currentEl = .el3 ∧
    smcExecStep1.cpu.pc = 0x600400 ∧
    smcExecStep1.sys.elrEl3 = 0x4004 ∧
    smcExecStep1.sys.esrEl3 = 0x5E00ABCD ∧
    smcExecStep1.sys.security = .secure ∧
    smcExecStep2.cpu.pc = 0x4004 ∧
    smcExecStep2.sys.currentEl = .el1 ∧
    smcExecStep2.sys.security = .nonSecure ∧
    smcExecStep2.cpu.flags.z = true := by
  native_decide

def el3ReadTrapProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .scrEl3))

def el3ReadTrapStart : MachineState :=
  { cpu := { pc := 0x2000, mem := el3ReadTrapProgram }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl1 := 0x400000, vbarEl3 := 0x600000 } }

def el3ReadTrapAfter : MachineState :=
  match stepSystemWithSysRegs el3ReadTrapStart with
  | .running m => m
  | _ => {}

theorem el1_read_el3_sysreg_traps_to_el3 :
    el3ReadTrapAfter.sys.currentEl = .el3 ∧
    el3ReadTrapAfter.cpu.pc = 0x600400 ∧
    el3ReadTrapAfter.sys.elrEl3 = 0x2004 ∧
    el3ReadTrapAfter.sys.esrEl3 = esrForSysRegTrap .scrEl3 false (x 0) ∧
    el3ReadTrapAfter.sys.security = .secure ∧
    el3ReadTrapAfter.cpu.getReg (x 0) = 0 := by
  native_decide

def el3WriteTrapProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.movz (x 1) 0x31 0))
  mem.write32 0x2004 (encode (.msr .scrEl3 (x 1)))

def el3WriteTrapStart : MachineState :=
  { cpu := { pc := 0x2000, mem := el3WriteTrapProgram }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl1 := 0x400000, vbarEl3 := 0x600000, scrEl3 := 0 } }

def el3WriteTrapMov : MachineState :=
  match stepSystemWithSysRegs el3WriteTrapStart with
  | .running m => m
  | _ => {}

def el3WriteTrapAfter : MachineState :=
  match stepSystemWithSysRegs el3WriteTrapMov with
  | .running m => m
  | _ => {}

theorem el1_write_el3_sysreg_traps_to_el3 :
    el3WriteTrapAfter.sys.currentEl = .el3 ∧
    el3WriteTrapAfter.cpu.pc = 0x600400 ∧
    el3WriteTrapAfter.sys.elrEl3 = 0x2008 ∧
    el3WriteTrapAfter.sys.esrEl3 = esrForSysRegTrap .scrEl3 true (x 1) ∧
    el3WriteTrapAfter.sys.scrEl3 = 0 ∧
    el3WriteTrapAfter.sys.security = .secure := by
  native_decide

def guestHvcVirt : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x4000,
                 mem := Memory.zero.write32 0x4000
                   (encode (.vFp (.misc (.hvc 0x55)))) }
        sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
                 scrEl3 := scrHceBit,
                 vbarEl2 := 0x800000 } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, inGuest := true } }

def guestHvcVirtStep : VirtMachineState :=
  match vstep guestHvcVirt with
  | .running v => v
  | _ => {}

theorem guest_hvc_traps_to_el2 :
    guestHvcVirtStep.host.sys.currentEl = .el2 ∧
    guestHvcVirtStep.host.cpu.pc = 0x800400 ∧
    guestHvcVirtStep.el2.inGuest = false ∧
    guestHvcVirtStep.el2.elrEl2 = 0x4004 ∧
    guestHvcVirtStep.el2.esrEl2 = 0x5A000055 := by
  native_decide

theorem scr_nse_rme_security_selection :
    scrNseBit = 0x4000000000000000 ∧
    let lowerState : MachineState :=
      { sys := { currentEl := .el0, pstate := { el := .el0 },
                 security := .secure } }
    let root := writeSysReg lowerState .scrEl3 (scrNsBit ||| scrNseBit)
    let ns := writeSysReg lowerState .scrEl3 scrNsBit
    let sec := writeSysReg lowerState .scrEl3 0
    let reserved := writeSysReg lowerState .scrEl3 scrNseBit
    root.sys.security = .root ∧
    root.sys.lowerSecurity = .root ∧
    root.sys.scrEl3 = (scrNsBit ||| scrNseBit) ∧
    ns.sys.security = .nonSecure ∧ ns.sys.lowerSecurity = .nonSecure ∧
    sec.sys.security = .secure ∧ sec.sys.lowerSecurity = .secure ∧
    reserved.sys.security = .secure ∧ reserved.sys.lowerSecurity = .secure ∧
    (let m : MachineState :=
      { cpu := { pc := 0x1000 }
        sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
                 scrEl3 := scrNsBit ||| scrNseBit,
                 spsrEl3 := { el := .el1 }, security := .secure } }
     (writeSysReg m .spsrEl3 (0x4 : UInt64)).sys.security = .secure) ∧
    (let m : MachineState :=
      { cpu := { pc := 0x1000 }
        sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
                 scrEl3 := scrNsBit ||| scrNseBit,
                 spsrEl3 := { el := .el1 }, security := .secure } }
     (eretWithTarget m 0x2000).sys.currentEl = .el1 ∧
     (eretWithTarget m 0x2000).sys.security = .root ∧
     (eretWithTarget m 0x2000).cpu.pc = 0x2000) ∧
    (let m : MachineState :=
      { cpu := { pc := 0x1000 }
        sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
                 scrEl3 := scrNsBit,
                 spsrEl3 := { el := .el1 }, security := .secure } }
     (eretWithTarget m 0x2000).sys.security = .nonSecure) ∧
    (let m : MachineState :=
      { cpu := { pc := 0x1000 }
        sys := { currentEl := .el3, pstate := { el := .el3, spSel := true },
                 scrEl3 := 0,
                 spsrEl3 := { el := .el1 }, security := .secure } }
     (eretWithTarget m 0x2000).sys.security = .secure) := by
  native_decide
