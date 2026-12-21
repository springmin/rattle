-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TID2 cache ID / CTR_EL0 trap semantics. -/

theorem hcr_tid2_and_uct_bits :
    hcrTid2Bit = 0x20000 ∧
    sctlrUctBit = 0x8000 := by
  decide +kernel

theorem tid2_id_codes_and_roundtrips :
    SysRegId.code .ctrEl0 = 0xD53B0020 ∧
    SysRegId.code .ccsidrEl1 = 0xD5390000 ∧
    SysRegId.code .clidrEl1 = 0xD5390020 ∧
    SysRegId.code .ccsidr2El1 = 0xD5390040 ∧
    SysRegId.code .csselrEl1 = 0xD53A0000 ∧
    decode? (encode (.mrs (x 5) .ctrEl0)) = some (.mrs (x 5) .ctrEl0) ∧
    decode? (encode (.mrs (x 5) .ccsidrEl1)) = some (.mrs (x 5) .ccsidrEl1) ∧
    decode? (encode (.mrs (x 5) .clidrEl1)) = some (.mrs (x 5) .clidrEl1) ∧
    decode? (encode (.mrs (x 5) .ccsidr2El1)) = some (.mrs (x 5) .ccsidr2El1) ∧
    decode? (encode (.mrs (x 5) .csselrEl1)) = some (.mrs (x 5) .csselrEl1) ∧
    decode? (encode (.msr .csselrEl1 (x 5))) = some (.msr .csselrEl1 (x 5)) := by
  decide +kernel

def hcrTid2State (el : ExceptionLevel) (hcr sctlr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             sctlrEl1 := sctlr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tid2_pure_matrix :
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .ccsidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .clidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .ccsidr2El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .csselrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el1 0 0) .ccsidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 0 0) .clidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 0 0) .ccsidr2El1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 0 0) .csselrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .actlrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .revidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el0 hcrTid2Bit 0) .ccsidrEl1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTid2State .el2 hcrTid2Bit 0) .ccsidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el3 hcrTid2Bit 0) .ccsidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el1 hcrTid2Bit 0) .ctrEl0 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el1 0 0) .ctrEl0 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el0 0 0) .ctrEl0 false = .toEl1 ∧
    sysRegTrapTarget (hcrTid2State .el0 hcrTid2Bit 0) .ctrEl0 false = .toEl1 ∧
    sysRegTrapTarget (hcrTid2State .el0 0 sctlrUctBit) .ctrEl0 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el0 hcrTid2Bit sctlrUctBit) .ctrEl0 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid2State .el2 hcrTid2Bit 0) .ctrEl0 false = .none ∧
    sysRegTrapTarget (hcrTid2State .el3 hcrTid2Bit 0) .ctrEl0 false = .none := by
  decide +kernel

def tid2ReadState (el : ExceptionLevel) (id : SysRegId) (hcr sctlr : UInt64) : MachineState :=
  let mem := (Memory.zero.write32 0x2000 (encode (.mrs (x 0) id))).write32 0x2004 (encode .nop)
  { cpu := { pc := 0x2000, mem := mem }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             sctlrEl1 := sctlr,
             ctrEl0 := 0x8444C004,
             ccsidrEl1 := 0x701FE019,
             clidrEl1 := 0x0A200023,
             ccsidr2El1 := 0x00000000,
             csselrEl1 := 0x00000002,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tid2Step (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_tid2_el1_ccsidr_traps_el2 :
    let r := tid2Step (tid2ReadState .el1 .ccsidrEl1 hcrTid2Bit 0)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .ccsidrEl1 false (x 0) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

theorem hcr_tid2_off_el1_reads_cache_ids :
    let a := tid2Step (tid2ReadState .el1 .ccsidrEl1 0 0)
    let b := tid2Step (tid2ReadState .el1 .clidrEl1 0 0)
    let c := tid2Step (tid2ReadState .el1 .ccsidr2El1 0 0)
    let d := tid2Step (tid2ReadState .el1 .csselrEl1 0 0)
    let e := tid2Step (tid2ReadState .el1 .ctrEl0 0 0)
    a.cpu.getReg (x 0) = 0x701FE019 ∧
    b.cpu.getReg (x 0) = 0x0A200023 ∧
    c.cpu.getReg (x 0) = 0 ∧
    d.cpu.getReg (x 0) = 2 ∧
    e.cpu.getReg (x 0) = 0x8444C004 ∧
    a.sys.currentEl = .el1 ∧ b.sys.currentEl = .el1 ∧
    c.sys.currentEl = .el1 ∧ d.sys.currentEl = .el1 ∧ e.sys.currentEl = .el1 := by
  native_decide

theorem hcr_tid2_ctr_el0_uct_el0_access :
    let trapped := tid2Step (tid2ReadState .el0 .ctrEl0 0 0)
    let allowed := tid2Step (tid2ReadState .el0 .ctrEl0 0 sctlrUctBit)
    let tid2Trapped := tid2Step (tid2ReadState .el0 .ctrEl0 hcrTid2Bit sctlrUctBit)
    trapped.sys.currentEl = .el1 ∧ trapped.cpu.pc = 0x400400 ∧
    allowed.sys.currentEl = .el0 ∧ allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 0) = 0x8444C004 ∧
    tid2Trapped.sys.currentEl = .el2 ∧
    tid2Trapped.sys.elrEl2 = 0x2004 ∧
    tid2Trapped.sys.esrEl2 = esrForSysRegTrap .ctrEl0 false (x 0) := by
  native_decide
