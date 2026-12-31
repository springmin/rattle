-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TLOR/TERR and SCR_EL3.TLOR/TERR traps for LORegion and RAS registers. -/

theorem hcr_scr_lor_terr_bits :
    hcrTlorBit = 0x800000000 ∧
    hcrTerrBit = 0x1000000000 ∧
    hcrTeaBit = 0x2000000000 ∧
    scrTlorBit = 0x4000 ∧
    scrTerrBit = 0x8000 := by
  decide +kernel

theorem lor_ras_sysreg_codes :
    SysRegId.code .lorSaEl1 = 0xD538A400 ∧
    SysRegId.code .lorEaEl1 = 0xD538A420 ∧
    SysRegId.code .lorNEl1 = 0xD538A440 ∧
    SysRegId.code .lorCEl1 = 0xD538A460 ∧
    SysRegId.code .lorIdEl1 = 0xD538A4E0 ∧
    SysRegId.code .errIdrEl1 = 0xD5385300 ∧
    SysRegId.code .errSelrEl1 = 0xD5385320 ∧
    SysRegId.code .erxFrEl1 = 0xD5385400 ∧
    SysRegId.code .erxCtlrEl1 = 0xD5385420 ∧
    SysRegId.code .erxStatusEl1 = 0xD5385440 ∧
    SysRegId.code .erxAddrEl1 = 0xD5385460 ∧
    SysRegId.code .erxPfGfEl1 = 0xD5385480 ∧
    SysRegId.code .erxPfGctlEl1 = 0xD53854A0 ∧
    SysRegId.code .erxPfGcdnEl1 = 0xD53854C0 ∧
    SysRegId.code .erxMisc0El1 = 0xD5385500 ∧
    SysRegId.code .erxMisc1El1 = 0xD5385520 ∧
    SysRegId.code .erxMisc2El1 = 0xD5385540 ∧
    SysRegId.code .erxMisc3El1 = 0xD5385560 := by
  decide +kernel

theorem lor_ras_roundtrip :
    decode? (encode (.mrs (x 5) .lorSaEl1)) = some (.mrs (x 5) .lorSaEl1) ∧
    decode? (encode (.mrs (x 5) .lorEaEl1)) = some (.mrs (x 5) .lorEaEl1) ∧
    decode? (encode (.mrs (x 5) .lorNEl1)) = some (.mrs (x 5) .lorNEl1) ∧
    decode? (encode (.mrs (x 5) .lorCEl1)) = some (.mrs (x 5) .lorCEl1) ∧
    decode? (encode (.mrs (x 5) .lorIdEl1)) = some (.mrs (x 5) .lorIdEl1) ∧
    decode? (encode (.mrs (x 5) .errIdrEl1)) = some (.mrs (x 5) .errIdrEl1) ∧
    decode? (encode (.mrs (x 5) .errSelrEl1)) = some (.mrs (x 5) .errSelrEl1) ∧
    decode? (encode (.mrs (x 5) .erxFrEl1)) = some (.mrs (x 5) .erxFrEl1) ∧
    decode? (encode (.mrs (x 5) .erxCtlrEl1)) = some (.mrs (x 5) .erxCtlrEl1) ∧
    decode? (encode (.mrs (x 5) .erxStatusEl1)) = some (.mrs (x 5) .erxStatusEl1) ∧
    decode? (encode (.mrs (x 5) .erxAddrEl1)) = some (.mrs (x 5) .erxAddrEl1) ∧
    decode? (encode (.mrs (x 5) .erxPfGfEl1)) = some (.mrs (x 5) .erxPfGfEl1) ∧
    decode? (encode (.mrs (x 5) .erxPfGctlEl1)) = some (.mrs (x 5) .erxPfGctlEl1) ∧
    decode? (encode (.mrs (x 5) .erxPfGcdnEl1)) = some (.mrs (x 5) .erxPfGcdnEl1) ∧
    decode? (encode (.mrs (x 5) .erxMisc0El1)) = some (.mrs (x 5) .erxMisc0El1) ∧
    decode? (encode (.mrs (x 5) .erxMisc1El1)) = some (.mrs (x 5) .erxMisc1El1) ∧
    decode? (encode (.mrs (x 5) .erxMisc2El1)) = some (.mrs (x 5) .erxMisc2El1) ∧
    decode? (encode (.mrs (x 5) .erxMisc3El1)) = some (.mrs (x 5) .erxMisc3El1) ∧
    decode? (encode (.msr .lorSaEl1 (x 5))) = some (.msr .lorSaEl1 (x 5)) ∧
    decode? (encode (.msr .errSelrEl1 (x 5))) = some (.msr .errSelrEl1 (x 5)) ∧
    decode? (encode (.msr .erxMisc3El1 (x 5))) = some (.msr .erxMisc3El1 (x 5)) := by
  decide +kernel

def lorRasState (el : ExceptionLevel) (hcr scr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr, scrEl3 := scr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_scr_lor_trap_matrix :
    sysRegTrapTarget (lorRasState .el1 hcrTlorBit 0) .lorSaEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTlorBit) .lorSaEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrTlorBit scrTlorBit) .lorSaEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el0 hcrTlorBit 0) .lorIdEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el0 0 scrTlorBit) .lorIdEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el0 0 0) .lorIdEl1 false = .toEl1 ∧
    sysRegTrapTarget (lorRasState .el2 0 scrTlorBit) .lorIdEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 hcrTlorBit 0) .lorIdEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el3 hcrTlorBit scrTlorBit) .lorIdEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 hcrTerrBit 0) .lorSaEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 hcrTlorBit 0) .errIdrEl1 false = .none := by
  decide +kernel

theorem hcr_scr_ras_trap_matrix :
    sysRegTrapTarget (lorRasState .el1 hcrTerrBit 0) .errIdrEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTerrBit) .erxCtlrEl1 true = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrTerrBit scrTerrBit) .erxStatusEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el0 hcrTerrBit 0) .errSelrEl1 true = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el0 0 scrTerrBit) .erxAddrEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el0 0 0) .erxMisc0El1 false = .toEl1 ∧
    sysRegTrapTarget (lorRasState .el2 0 scrTerrBit) .erxMisc3El1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 hcrTerrBit scrFienBit) .erxPfGfEl1
      false = .none ∧
    sysRegTrapTarget (lorRasState .el3 hcrTerrBit scrTerrBit) .erxPfGcdnEl1 false = .none := by
  decide +kernel

def lorRasProgram (insn : Instr) : Memory :=
  (Memory.zero.write32 0x2000 (encode insn)).write32 0x2004 (encode .nop)

def lorRasStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def lorReadState (el : ExceptionLevel) (hcr scr : UInt64) (id : SysRegId) : MachineState :=
  { cpu := { pc := 0x2000, mem := lorRasProgram (.mrs (x 0) id) }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr, scrEl3 := scr,
             lorSaEl1 := 0x11223344, errIdrEl1 := 0x55667788,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def lorWriteState (el : ExceptionLevel) (hcr scr : UInt64) (id : SysRegId) : MachineState :=
  { cpu := { pc := 0x2000, mem := lorRasProgram (.msr id (x 1)),
             regs := RegFile.zero.set (x 1) 0xCAFEBABE }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr, scrEl3 := scr,
             lorNEl1 := 0x10, errSelrEl1 := 0x20,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tlor_execution :
    let trapped2 := lorRasStep (lorReadState .el1 hcrTlorBit 0 .lorSaEl1)
    let trapped3 := lorRasStep (lorReadState .el1 0 scrTlorBit .lorIdEl1)
    let allowed := lorRasStep (lorReadState .el1 0 0 .lorSaEl1)
    trapped2.sys.currentEl = .el2 ∧ trapped2.cpu.pc = 0x800400 ∧
    trapped2.sys.elrEl2 = 0x2004 ∧
    trapped2.sys.esrEl2 = esrForSysRegTrap .lorSaEl1 false (x 0) ∧
    trapped2.cpu.getReg (x 0) = 0 ∧
    trapped3.sys.currentEl = .el3 ∧ trapped3.cpu.pc = 0x600400 ∧
    trapped3.sys.elrEl3 = 0x2004 ∧
    trapped3.sys.esrEl3 = esrForSysRegTrap .lorIdEl1 false (x 0) ∧
    trapped3.sys.spsrEl3.el = .el1 ∧
    allowed.sys.currentEl = .el1 ∧ allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 0) = 0x11223344 := by
  native_decide

theorem hcr_terr_execution :
    let trapped2 := lorRasStep (lorReadState .el1 hcrTerrBit 0 .errIdrEl1)
    let trapped3 := lorRasStep (lorReadState .el1 0 scrTerrBit .errIdrEl1)
    let writeTrapped := lorRasStep (lorWriteState .el1 hcrTerrBit 0 .errSelrEl1)
    let writeAllowed := lorRasStep (lorWriteState .el1 0 0 .errSelrEl1)
    let writeLor := lorRasStep (lorWriteState .el1 0 0 .lorNEl1)
    trapped2.sys.currentEl = .el2 ∧ trapped2.cpu.pc = 0x800400 ∧
    trapped2.sys.elrEl2 = 0x2004 ∧
    trapped2.sys.esrEl2 = esrForSysRegTrap .errIdrEl1 false (x 0) ∧
    trapped2.cpu.getReg (x 0) = 0 ∧
    trapped3.sys.currentEl = .el3 ∧ trapped3.cpu.pc = 0x600400 ∧
    trapped3.sys.elrEl3 = 0x2004 ∧
    trapped3.sys.esrEl3 = esrForSysRegTrap .errIdrEl1 false (x 0) ∧
    writeTrapped.sys.currentEl = .el2 ∧
    writeTrapped.sys.esrEl2 = esrForSysRegTrap .errSelrEl1 true (x 1) ∧
    writeTrapped.sys.errSelrEl1 = 0x20 ∧
    writeAllowed.sys.currentEl = .el1 ∧ writeAllowed.cpu.pc = 0x2004 ∧
    writeAllowed.sys.errSelrEl1 = 0xCAFEBABE ∧
    writeLor.sys.currentEl = .el1 ∧ writeLor.sys.lorNEl1 = 0xCAFEBABE := by
  native_decide

theorem scr_fien_ras_trap_matrix :
    scrFienBit = 0x200000 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit 0) .erxPfGfEl1 false =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit 0) .erxPfGctlEl1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit 0) .erxPfGcdnEl1 false =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit scrFienBit)
      .erxPfGfEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el2 0 0) .erxPfGfEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 0 0) .erxPfGctlEl1 true = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 0 0) .erxPfGcdnEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 0 scrFienBit) .erxPfGfEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 hcrTerrBit 0) .erxPfGfEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit scrTerrBit)
      .erxPfGfEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el0 0 0) .erxPfGfEl1 false = .toEl1 ∧
    sysRegTrapTarget (lorRasState .el3 0 0) .erxPfGfEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el2 0 0) .erxAddrEl1 false = .none := by
  decide +kernel

theorem scr_fien_execution :
    let r1 := lorRasStep
      (lorReadState .el1 hcrFienBit 0 .erxPfGfEl1)
    let w2 := lorRasStep (lorWriteState .el2 0 0 .erxPfGcdnEl1)
    let okay := lorRasStep
      (lorReadState .el1 hcrFienBit scrFienBit .erxPfGfEl1)
    let misc := lorRasStep (lorReadState .el2 0 0 .erxMisc0El1)
    r1.sys.currentEl = .el3 ∧ r1.cpu.pc = 0x600400 ∧
    r1.sys.elrEl3 = 0x2004 ∧
    r1.sys.esrEl3 = esrForSysRegTrap .erxPfGfEl1 false (x 0) ∧
    r1.cpu.getReg (x 0) = 0 ∧
    w2.sys.currentEl = .el3 ∧ w2.cpu.pc = 0x600400 ∧
    w2.sys.elrEl3 = 0x2004 ∧
    w2.sys.esrEl3 = esrForSysRegTrap .erxPfGcdnEl1 true (x 1) ∧
    okay.sys.currentEl = .el1 ∧ okay.cpu.pc = 0x2004 ∧
    misc.sys.currentEl = .el2 ∧ misc.cpu.pc = 0x2004 := by
  native_decide

theorem scr_twerr_ras_write_traps :
    scrTwerrBit = 0x10000000000000 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxCtlrEl1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxCtlrEl1 false =
      .none ∧
    sysRegTrapTarget (lorRasState .el2 0 scrTwerrBit) .erxMisc3El1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 0 scrTwerrBit) .erxMisc3El1 false =
      .none ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .errSelrEl1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxStatusEl1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxAddrEl1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxMisc0El1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxMisc1El1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTwerrBit) .erxMisc2El1 true =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrTerrBit scrTwerrBit) .erxCtlrEl1
      true = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit (scrTwerrBit ||| scrFienBit))
      .erxPfGfEl1 true = .none ∧
    sysRegTrapTarget (lorRasState .el0 0 scrTwerrBit) .errSelrEl1 true =
      .toEl1 ∧
    sysRegTrapTarget (lorRasState .el3 0 scrTwerrBit) .erxCtlrEl1 true =
      .none := by
  decide +kernel

theorem scr_twerr_execution :
    let w2 := lorRasStep
      (lorWriteState .el2 0 scrTwerrBit .erxMisc3El1)
    let r2 := lorRasStep
      (lorReadState .el2 0 scrTwerrBit .erxMisc3El1)
    let w1 := lorRasStep
      (lorWriteState .el1 hcrTerrBit 0 .erxCtlrEl1)
    w2.sys.currentEl = .el3 ∧ w2.cpu.pc = 0x600400 ∧
    w2.sys.elrEl3 = 0x2004 ∧
    w2.sys.esrEl3 = esrForSysRegTrap .erxMisc3El1 true (x 1) ∧
    r2.sys.currentEl = .el2 ∧ r2.cpu.pc = 0x2004 ∧
    w1.sys.currentEl = .el2 ∧ w1.cpu.pc = 0x800400 ∧
    w1.sys.esrEl2 = esrForSysRegTrap .erxCtlrEl1 true (x 1) := by
  native_decide

theorem hcr_fien_ras_trap_matrix :
    hcrFienBit = 0x800000000000 ∧
    sysRegTrapTarget (lorRasState .el1 0 0) .erxPfGfEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 0 0) .erxPfGctlEl1 true = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 0 0) .erxPfGcdnEl1 false = .toEl2 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit 0) .erxPfGfEl1 false =
      .toEl3 ∧
    sysRegTrapTarget (lorRasState .el1 hcrFienBit scrFienBit)
      .erxPfGfEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 0 scrTerrBit) .erxPfGfEl1 false =
      .toEl2 ∧
    sysRegTrapTarget (lorRasState .el2 0 0) .erxPfGfEl1 false = .toEl3 ∧
    sysRegTrapTarget (lorRasState .el2 0 scrFienBit) .erxPfGfEl1 false =
      .none ∧
    sysRegTrapTarget (lorRasState .el0 0 0) .erxPfGfEl1 false = .toEl1 ∧
    sysRegTrapTarget (lorRasState .el3 0 0) .erxPfGfEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 0 0) .erxAddrEl1 false = .none ∧
    sysRegTrapTarget (lorRasState .el1 0 0) .erxPfGfEl1 true = .toEl2 := by
  decide +kernel

theorem hcr_fien_execution :
    let r := lorRasStep (lorReadState .el1 0 0 .erxPfGfEl1)
    let w := lorRasStep (lorWriteState .el1 0 0 .erxPfGctlEl1)
    let allow := lorRasStep
      (lorWriteState .el1 hcrFienBit scrFienBit .erxPfGctlEl1)
    let nonPf := lorRasStep
      (lorReadState .el1 0 0 .erxAddrEl1)
    r.sys.currentEl = .el2 ∧ r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .erxPfGfEl1 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 ∧
    w.sys.currentEl = .el2 ∧ w.cpu.pc = 0x800400 ∧
    w.sys.esrEl2 = esrForSysRegTrap .erxPfGctlEl1 true (x 1) ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    nonPf.sys.currentEl = .el1 ∧ nonPf.cpu.pc = 0x2004 := by
  native_decide
