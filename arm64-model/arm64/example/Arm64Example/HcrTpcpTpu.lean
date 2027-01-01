-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TID0/TIDCP/TPCP/TPU traps and DC/IC cache maintenance ops. -/

theorem hcr_tid_tpcp_tpu_bits :
    hcrTid0Bit = 0x8000 ∧
    hcrTidcpBit = 0x100000 ∧
    hcrTpcpBit = 0x800000 ∧
    hcrTpuBit = 0x1000000 ∧
    sctlrUciBit = 0x4000000 := by
  decide +kernel

theorem tid0_tidcp_sysreg_roundtrip :
    SysRegId.code .idPfr0El1 = 0xD5380100 ∧
    SysRegId.code .impDefCrn11El1 = 0xD538B000 ∧
    SysRegId.code .impDefCrn15El1 = 0xD538F000 ∧
    decode? (encode (.mrs (x 5) .idPfr0El1)) =
      some (.mrs (x 5) .idPfr0El1) ∧
    decode? (encode (.mrs (x 5) .impDefCrn11El1)) =
      some (.mrs (x 5) .impDefCrn11El1) ∧
    decode? (encode (.mrs (x 5) .impDefCrn15El1)) =
      some (.mrs (x 5) .impDefCrn15El1) ∧
    decode? (encode (.msr .impDefCrn11El1 (x 5))) =
      some (.msr .impDefCrn11El1 (x 5)) ∧
    decode? (encode (.msr .impDefCrn15El1 (x 5))) =
      some (.msr .impDefCrn15El1 (x 5)) := by
  decide +kernel

theorem cache_maint_encodings_roundtrip :
    encode (.vFp (.misc (.dcSetWay 3 (x 0)))) = 0xD5087620 ∧
    encode (.vFp (.misc (.dcSetWay 4 (x 0)))) = 0xD50B7A20 ∧
    encode (.vFp (.misc (.dcSetWay 5 (x 0)))) = 0xD50B7B20 ∧
    encode (.vFp (.misc (.dcSetWay 6 (x 0)))) = 0xD50B7E20 ∧
    encode (.vFp (.misc (.dcSetWay 7 (x 0)))) = 0xD50B7C20 ∧
    encode (.vFp (.misc (.dcSetWay 8 (x 0)))) = 0xD50B7D20 ∧
    encode (.vFp (.misc (.dcSetWay 9 (x 0)))) = 0xD50B7520 ∧
    encode (.vFp (.misc (.dcSetWay 10 (x 31)))) = 0xD508751F ∧
    encode (.vFp (.misc (.dcSetWay 11 (x 31)))) = 0xD508711F ∧
    encode (.vFp (.misc (.dcSetWay 4 (x 5)))) = 0xD50B7A25 ∧
    decode? (encode (.vFp (.misc (.dcSetWay 3 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 3 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 4 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 4 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 5 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 5 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 6 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 6 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 7 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 7 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 8 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 8 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 9 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 9 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 10 (x 31))))) =
      some (.vFp (.misc (.dcSetWay 10 (x 31)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 11 (x 31))))) =
      some (.vFp (.misc (.dcSetWay 11 (x 31)))) := by
  decide +kernel

def hcrTidState (el : ExceptionLevel) (hcr sctlr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             sctlrEl1 := sctlr, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tid0_tidcp_matrix :
    sysRegTrapTarget (hcrTidState .el1 hcrTid0Bit 0) .idPfr0El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid0Bit 0) .idPfr0El1 true = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 0 0) .idPfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el0 hcrTid0Bit 0) .idPfr0El1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTidState .el2 hcrTid0Bit 0) .idPfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el3 hcrTid0Bit 0) .idPfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTidcpBit 0) .impDefCrn11El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTidcpBit 0) .impDefCrn11El1 true = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTidcpBit 0) .impDefCrn15El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTidcpBit 0) .impDefCrn15El1 true = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 0 0) .impDefCrn15El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el0 hcrTidcpBit 0) .impDefCrn11El1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTidState .el2 hcrTidcpBit 0) .impDefCrn15El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el3 hcrTidcpBit 0) .impDefCrn15El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid0Bit 0) .impDefCrn11El1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTidcpBit 0) .idPfr0El1 false = .none := by
  decide +kernel

def cacheProgram (insn : Instr) : Memory :=
  (Memory.zero.write32 0x2000 (encode insn)).write32 0x2004 (encode .nop)

def cacheState (el : ExceptionLevel) (hcr sctlr : UInt64) (insn : Instr) : MachineState :=
  { cpu := { pc := 0x2000, mem := cacheProgram insn }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             sctlrEl1 := sctlr, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def cacheStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def dcCvacCode : Instr := .vFp (.misc (.dcSetWay 4 (x 1)))
def dcCvauCode : Instr := .vFp (.misc (.dcSetWay 5 (x 1)))
def dcIvacCode : Instr := .vFp (.misc (.dcSetWay 3 (x 1)))
def icIvauCode : Instr := .vFp (.misc (.dcSetWay 9 (x 1)))
def icIalluCode : Instr := .vFp (.misc (.dcSetWay 10 (x 31)))
def icIalluisCode : Instr := .vFp (.misc (.dcSetWay 11 (x 31)))

theorem hcr_tpcp_el1_el0_trap_matrix :
    let a := cacheStep (cacheState .el1 hcrTpcpBit 0 dcCvacCode)
    let b := cacheStep (cacheState .el0 hcrTpcpBit sctlrUciBit dcCvacCode)
    let c := cacheStep (cacheState .el0 hcrTpcpBit 0 dcCvacCode)
    let d := cacheStep (cacheState .el0 0 sctlrUciBit dcCvacCode)
    let e := cacheStep (cacheState .el1 0 0 dcCvacCode)
    let f := cacheStep (cacheState .el2 hcrTpcpBit 0 dcCvacCode)
    a.sys.currentEl = .el2 ∧ a.cpu.pc = 0x800400 ∧
    a.sys.elrEl2 = 0x2004 ∧
    a.sys.esrEl2 = esrForDcCacheTrap 4 (x 1) ∧
    a.sys.spsrEl2.el = .el1 ∧
    b.sys.currentEl = .el2 ∧ b.cpu.pc = 0x800400 ∧
    b.sys.esrEl2 = esrForDcCacheTrap 4 (x 1) ∧
    b.sys.spsrEl2.el = .el0 ∧
    c.sys.currentEl = .el1 ∧ c.cpu.pc = 0x400400 ∧
    c.sys.elrEl1 = 0x2004 ∧ c.sys.esrEl1 = 0x02000000 ∧
    c.sys.spsrEl1.el = .el0 ∧
    d.sys.currentEl = .el0 ∧ d.cpu.pc = 0x2004 ∧
    e.sys.currentEl = .el1 ∧ e.cpu.pc = 0x2004 ∧
    f.sys.currentEl = .el2 ∧ f.cpu.pc = 0x2004 := by
  native_decide

theorem hcr_tpu_el1_el0_trap_matrix :
    let a := cacheStep (cacheState .el1 hcrTpuBit 0 dcCvauCode)
    let b := cacheStep (cacheState .el1 hcrTpuBit 0 icIvauCode)
    let c := cacheStep (cacheState .el1 hcrTpuBit 0 icIalluCode)
    let d := cacheStep (cacheState .el1 hcrTpuBit 0 icIalluisCode)
    let e := cacheStep (cacheState .el0 hcrTpuBit sctlrUciBit dcCvauCode)
    let f := cacheStep (cacheState .el0 hcrTpuBit 0 dcCvauCode)
    let g := cacheStep (cacheState .el1 hcrTpcpBit 0 dcCvauCode)
    a.sys.currentEl = .el2 ∧ a.sys.esrEl2 = esrForDcCacheTrap 5 (x 1) ∧
    b.sys.currentEl = .el2 ∧ b.sys.esrEl2 = esrForDcCacheTrap 9 (x 1) ∧
    c.sys.currentEl = .el2 ∧ c.sys.esrEl2 = esrForDcCacheTrap 10 (x 31) ∧
    d.sys.currentEl = .el2 ∧ d.sys.esrEl2 = esrForDcCacheTrap 11 (x 31) ∧
    e.sys.currentEl = .el2 ∧ e.sys.esrEl2 = esrForDcCacheTrap 5 (x 1) ∧
    e.sys.spsrEl2.el = .el0 ∧
    f.sys.currentEl = .el1 ∧ f.cpu.pc = 0x400400 ∧ f.sys.esrEl1 = 0x02000000 ∧
    g.sys.currentEl = .el1 ∧ g.cpu.pc = 0x2004 := by
  native_decide

theorem privileged_el0_cache_ops_undefined :
    let a := cacheStep (cacheState .el0 0 sctlrUciBit dcIvacCode)
    let b := cacheStep (cacheState .el0 hcrTpcpBit sctlrUciBit dcIvacCode)
    let c := cacheStep (cacheState .el0 hcrTpuBit sctlrUciBit icIalluCode)
    let d := cacheStep (cacheState .el0 hcrTpuBit sctlrUciBit icIalluisCode)
    a.sys.currentEl = .el1 ∧ a.cpu.pc = 0x400400 ∧ a.sys.esrEl1 = 0x02000000 ∧
    b.sys.currentEl = .el1 ∧ b.cpu.pc = 0x400400 ∧ b.sys.esrEl1 = 0x02000000 ∧
    c.sys.currentEl = .el1 ∧ c.cpu.pc = 0x400400 ∧ c.sys.esrEl1 = 0x02000000 ∧
    d.sys.currentEl = .el1 ∧ d.cpu.pc = 0x400400 ∧ d.sys.esrEl1 = 0x02000000 := by
  native_decide

def sysReadState (el : ExceptionLevel) (hcr : UInt64) (id : SysRegId) : MachineState :=
  { cpu := { pc := 0x2000, mem := cacheProgram (.mrs (x 5) id) }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             idPfr0El1 := 0x1234, impDefCrn11El1 := 0x5678,
             impDefCrn15El1 := 0x9ABC,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def sysWriteState (el : ExceptionLevel) (hcr : UInt64) (id : SysRegId) : MachineState :=
  { cpu := { pc := 0x2000, mem := cacheProgram (.msr id (x 5)) }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             impDefCrn11El1 := 0x5678, impDefCrn15El1 := 0x9ABC,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tid0_execution :
    let trapped := cacheStep (sysReadState .el1 hcrTid0Bit .idPfr0El1)
    let allowed := cacheStep (sysReadState .el1 0 .idPfr0El1)
    trapped.sys.currentEl = .el2 ∧ trapped.cpu.pc = 0x800400 ∧
    trapped.sys.elrEl2 = 0x2004 ∧
    trapped.sys.esrEl2 = esrForSysRegTrap .idPfr0El1 false (x 5) ∧
    trapped.cpu.getReg (x 5) = 0 ∧
    allowed.sys.currentEl = .el1 ∧ allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 5) = 0x1234 ∧
    allowed.sys.esrEl2 = 0 := by
  native_decide

theorem hcr_tidcp_execution :
    let r11 := cacheStep (sysReadState .el1 hcrTidcpBit .impDefCrn11El1)
    let w15 := cacheStep (sysWriteState .el1 hcrTidcpBit .impDefCrn15El1)
    let allowedR := cacheStep (sysReadState .el1 0 .impDefCrn15El1)
    let allowedW := cacheStep (sysWriteState .el1 0 .impDefCrn11El1)
    r11.sys.currentEl = .el2 ∧ r11.cpu.pc = 0x800400 ∧
    r11.sys.elrEl2 = 0x2004 ∧
    r11.sys.esrEl2 = esrForSysRegTrap .impDefCrn11El1 false (x 5) ∧
    r11.cpu.getReg (x 5) = 0 ∧
    w15.sys.currentEl = .el2 ∧ w15.cpu.pc = 0x800400 ∧
    w15.sys.elrEl2 = 0x2004 ∧
    w15.sys.esrEl2 = esrForSysRegTrap .impDefCrn15El1 true (x 5) ∧
    w15.sys.impDefCrn15El1 = 0x9ABC ∧
    allowedR.sys.currentEl = .el1 ∧ allowedR.cpu.pc = 0x2004 ∧
    allowedR.cpu.getReg (x 5) = 0x9ABC ∧
    allowedW.sys.currentEl = .el1 ∧ allowedW.cpu.pc = 0x2004 ∧
    allowedW.sys.impDefCrn11El1 = 0 := by
  native_decide

theorem hcr_tid4_tid5_ticab_bits_and_matrix :
    hcrTid4Bit = 0x2000000000000 ∧
    hcrTid5Bit = 0x400000000000000 ∧
    hcrTicabBit = 0x4000000000000 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .ccsidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .ccsidr2El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .clidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .csselrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .csselrEl1 true = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 0 0) .csselrEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el2 hcrTid4Bit 0) .ccsidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el3 hcrTid4Bit 0) .clidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .gmidEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid5Bit 0) .gmidEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid5Bit 0) .gmidEl1 true = .toEl2 ∧
    sysRegTrapTarget (hcrTidState .el1 0 0) .gmidEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el0 hcrTid5Bit 0) .gmidEl1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTidState .el2 hcrTid5Bit 0) .gmidEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el3 hcrTid5Bit 0) .gmidEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid5Bit 0) .clidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTidState .el1 hcrTid4Bit 0) .gmidEl1 false = .none := by
  native_decide

theorem hcr_tid4_tid5_and_ticab_execution :
    let tid4Read := cacheStep (sysReadState .el1 hcrTid4Bit .ccsidrEl1)
    let tid4Allowed := cacheStep (sysReadState .el1 0 .csselrEl1)
    let tid4Write := cacheStep (sysWriteState .el1 hcrTid4Bit .csselrEl1)
    let tid5Read := cacheStep (sysReadState .el1 hcrTid5Bit .gmidEl1)
    let tid5Allowed := cacheStep (sysReadState .el1 0 .gmidEl1)
    let tid5El0 := cacheStep (sysReadState .el0 hcrTid5Bit .gmidEl1)
    let ticabTrap := cacheStep (cacheState .el1 hcrTicabBit 0 icIalluisCode)
    let ticabAllu := cacheStep (cacheState .el1 hcrTicabBit 0 icIalluCode)
    let ticabEl0 := cacheStep
      (cacheState .el0 hcrTicabBit sctlrUciBit icIalluisCode)
    let ticabEl2 := cacheStep (cacheState .el2 hcrTicabBit 0 icIalluisCode)
    tid4Read.sys.currentEl = .el2 ∧ tid4Read.cpu.pc = 0x800400 ∧
    tid4Read.sys.esrEl2 = esrForSysRegTrap .ccsidrEl1 false (x 5) ∧
    tid4Allowed.sys.currentEl = .el1 ∧ tid4Allowed.cpu.pc = 0x2004 ∧
    tid4Write.sys.currentEl = .el2 ∧ tid4Write.cpu.pc = 0x800400 ∧
    tid4Write.sys.esrEl2 = esrForSysRegTrap .csselrEl1 true (x 5) ∧
    tid5Read.sys.currentEl = .el2 ∧ tid5Read.cpu.pc = 0x800400 ∧
    tid5Read.sys.esrEl2 = esrForSysRegTrap .gmidEl1 false (x 5) ∧
    tid5Read.cpu.getReg (x 5) = 0 ∧
    tid5Allowed.sys.currentEl = .el1 ∧ tid5Allowed.cpu.pc = 0x2004 ∧
    tid5Allowed.cpu.getReg (x 5) = 4 ∧
    tid5El0.sys.currentEl = .el1 ∧ tid5El0.cpu.pc = 0x400400 ∧
    tid5El0.sys.esrEl1 = esrForSysRegTrap .gmidEl1 false (x 5) ∧
    ticabTrap.sys.currentEl = .el2 ∧ ticabTrap.cpu.pc = 0x800400 ∧
    ticabTrap.sys.esrEl2 = esrForDcCacheTrap 11 (x 31) ∧
    ticabAllu.sys.currentEl = .el1 ∧ ticabAllu.cpu.pc = 0x2004 ∧
    ticabEl0.sys.currentEl = .el1 ∧ ticabEl0.cpu.pc = 0x400400 ∧
    ticabEl0.sys.esrEl1 = 0x02000000 ∧
    ticabEl2.sys.currentEl = .el2 ∧ ticabEl2.cpu.pc = 0x2004 := by
  native_decide

theorem hcr_tocu_cache_trap_matrix :
    hcrTocuBit = 0x10000000000000 ∧
    let el1Cvau := cacheStep (cacheState .el1 hcrTocuBit 0 dcCvauCode)
    let el1Ivau := cacheStep (cacheState .el1 hcrTocuBit 0 icIvauCode)
    let el1Allu := cacheStep (cacheState .el1 hcrTocuBit 0 icIalluCode)
    let el1Alluis := cacheStep (cacheState .el1 hcrTocuBit 0 icIalluisCode)
    let el0Cvau := cacheStep
      (cacheState .el0 hcrTocuBit sctlrUciBit dcCvauCode)
    let el0Ivau := cacheStep
      (cacheState .el0 hcrTocuBit sctlrUciBit icIvauCode)
    let el0NoUci := cacheStep (cacheState .el0 hcrTocuBit 0 dcCvauCode)
    let el0Priv := cacheStep
      (cacheState .el0 hcrTocuBit sctlrUciBit icIalluCode)
    let host := cacheStep (cacheState .el0
      (hcrTocuBit ||| hcrE2hBit ||| hcrTgeBit) sctlrUciBit dcCvauCode)
    let el2 := cacheStep (cacheState .el2 hcrTocuBit 0 dcCvauCode)
    el1Cvau.sys.currentEl = .el2 ∧
    el1Cvau.cpu.pc = 0x800400 ∧
    el1Cvau.sys.esrEl2 = esrForDcCacheTrap 5 (x 1) ∧
    el1Ivau.sys.currentEl = .el2 ∧
    el1Ivau.sys.esrEl2 = esrForDcCacheTrap 9 (x 1) ∧
    el1Allu.sys.currentEl = .el2 ∧
    el1Allu.sys.esrEl2 = esrForDcCacheTrap 10 (x 31) ∧
    el1Alluis.sys.currentEl = .el1 ∧ el1Alluis.cpu.pc = 0x2004 ∧
    el0Cvau.sys.currentEl = .el2 ∧
    el0Cvau.sys.esrEl2 = esrForDcCacheTrap 5 (x 1) ∧
    el0Cvau.sys.spsrEl2.el = .el0 ∧
    el0Ivau.sys.currentEl = .el2 ∧
    el0Ivau.sys.esrEl2 = esrForDcCacheTrap 9 (x 1) ∧
    el0NoUci.sys.currentEl = .el1 ∧
    el0NoUci.cpu.pc = 0x400400 ∧ el0NoUci.sys.esrEl1 = 0x02000000 ∧
    el0Priv.sys.currentEl = .el1 ∧
    el0Priv.cpu.pc = 0x400400 ∧ el0Priv.sys.esrEl1 = 0x02000000 ∧
    host.sys.currentEl = .el0 ∧ host.cpu.pc = 0x2004 ∧
    el2.sys.currentEl = .el2 ∧ el2.cpu.pc = 0x2004 := by
  native_decide

theorem scr_pfaren_trap_matrix :
    scrPfarenBit = 0x20000000000000 ∧
    let st (el : ExceptionLevel) (scr : UInt64) : MachineState :=
      { sys := { currentEl := el, pstate := { el := el }, scrEl3 := scr,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 vbarEl3 := 0x600000 } }
    sysRegTrapTarget (st .el1 0) .pfarEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el1 0) .pfarEl1 true = .toEl3 ∧
    sysRegTrapTarget (st .el1 scrPfarenBit) .pfarEl1 false = .none ∧
    sysRegTrapTarget (st .el1 scrPfarenBit) .pfarEl1 true = .none ∧
    sysRegTrapTarget (st .el2 0) .pfarEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el2 scrPfarenBit) .pfarEl1 false = .none ∧
    sysRegTrapTarget (st .el3 0) .pfarEl1 false = .none ∧
    sysRegTrapTarget (st .el0 0) .pfarEl1 false = .toEl1 ∧
    sysRegTrapTarget (st .el1 0) .sctlrEl1 false = .none := by
  decide +kernel

theorem scr_srmasken_and_hcrx_srmasken_traps :
    scrSrmaskenBit = 0x40000000000000 ∧
    hcrxSrmaskenBit = 0x4000000 ∧
    let st (el : ExceptionLevel) (scr hcrx : UInt64) : MachineState :=
      { sys := { currentEl := el, pstate := { el := el }, scrEl3 := scr,
                 hcrxEl2 := hcrx, vbarEl1 := 0x400000,
                 vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }
    let allowScr := scrHxenBit ||| scrSrmaskenBit
    let on := st .el1 allowScr hcrxSrmaskenBit
    let hcrxOff := st .el1 allowScr 0
    let hxOff := st .el1 scrSrmaskenBit hcrxSrmaskenBit
    let scrOff := st .el1
      (scrHxenBit ||| scrPfarenBit) hcrxSrmaskenBit
    let bothOff := st .el1 (scrHxenBit ||| scrPfarenBit) 0
    let el2ScrOff := st .el2 0 0
    let el2Allow := st .el2 scrSrmaskenBit 0
    let el0Off := st .el0 0 0
    let el3Off := st .el3 0 0
    sysRegTrapTarget on .cpacrmaskEl1 false = .none ∧
    sysRegTrapTarget on .sctlrMaskEl1 false = .none ∧
    sysRegTrapTarget on .sctlr2MaskEl1 false = .none ∧
    sysRegTrapTarget on .tcrMaskEl1 true = .none ∧
    sysRegTrapTarget on .tcr2MaskEl1 true = .none ∧
    sysRegTrapTarget on .actlrMaskEl1 false = .none ∧
    sysRegTrapTarget hcrxOff .cpacrmaskEl1 false = .toEl2 ∧
    sysRegTrapTarget hcrxOff .sctlrMaskEl1 false = .toEl2 ∧
    sysRegTrapTarget hcrxOff .sctlr2MaskEl1 true = .toEl2 ∧
    sysRegTrapTarget hcrxOff .tcrMaskEl1 false = .toEl2 ∧
    sysRegTrapTarget hcrxOff .tcr2MaskEl1 true = .toEl2 ∧
    sysRegTrapTarget hcrxOff .actlrMaskEl1 false = .toEl2 ∧
    sysRegTrapTarget hxOff .sctlrMaskEl1 false = .toEl2 ∧
    sysRegTrapTarget on .sctlrMaskEl1 false = .none ∧
    sysRegTrapTarget scrOff .cpacrmaskEl1 false = .toEl3 ∧
    sysRegTrapTarget scrOff .sctlrMaskEl1 false = .toEl3 ∧
    sysRegTrapTarget scrOff .tcr2MaskEl1 true = .toEl3 ∧
    sysRegTrapTarget bothOff .sctlrMaskEl1 false = .toEl2 ∧
    sysRegTrapTarget el2ScrOff .sctlrMaskEl1 false = .toEl3 ∧
    sysRegTrapTarget el2Allow .sctlrMaskEl1 false = .none ∧
    sysRegTrapTarget el0Off .sctlrMaskEl1 false = .toEl1 ∧
    sysRegTrapTarget el3Off .sctlrMaskEl1 false = .none ∧
    sysRegTrapTarget bothOff .cpacrAliasEl1 false = .none ∧
    let m : MachineState :=
      { cpu := { pc := 0x2000
                 mem := Memory.zero.write32 0x2000
                   (encode (.mrs (x 0) .sctlrMaskEl1)) }
        sys := { currentEl := .el2
                 pstate := { el := .el2 }
                 scrEl3 := 0
                 vbarEl1 := 0x400000
                 vbarEl2 := 0x800000
                 vbarEl3 := 0x600000 } }
    let exec :=
      match stepSystemWithSysRegs m with
      | .running r => r
      | _ => {}
    exec.sys.currentEl = .el3 ∧ exec.cpu.pc = 0x600400 ∧
    exec.sys.esrEl3 = esrForSysRegTrap .sctlrMaskEl1 false (x 0) := by
  native_decide

theorem scr_rcwmasken_trap_matrix :
    scrRcwmaskenBit = 0x40000000000 ∧
    let st (el : ExceptionLevel) (scr : UInt64) : MachineState :=
      { sys := { currentEl := el, pstate := { el := el }, scrEl3 := scr,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 vbarEl3 := 0x600000 } }
    sysRegTrapTarget (st .el1 0) .rcwSmaskEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el1 0) .rcwSmaskEl1 true = .toEl3 ∧
    sysRegTrapTarget (st .el1 scrRcwmaskenBit) .rcwSmaskEl1 false = .none ∧
    sysRegTrapTarget (st .el1 scrRcwmaskenBit) .rcwSmaskEl1 true = .none ∧
    sysRegTrapTarget (st .el2 0) .rcwSmaskEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el2 scrRcwmaskenBit) .rcwSmaskEl1 true = .none ∧
    sysRegTrapTarget (st .el3 0) .rcwSmaskEl1 false = .none ∧
    sysRegTrapTarget (st .el0 0) .rcwSmaskEl1 false = .none ∧
    sysRegTrapTarget (st .el0 0) .rcwMaskEl1 false = .none ∧
    sysRegTrapTarget (st .el1 0) .rcwMaskEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el1 scrRcwmaskenBit) .rcwMaskEl1 true = .none ∧
    sysRegTrapTarget (st .el2 0) .rcwMaskEl1 false = .toEl3 ∧
    sysRegTrapTarget (st .el3 0) .rcwMaskEl1 true = .none ∧
    sysRegTrapTarget (st .el1 0) .sctlrEl1 false = .none := by
  decide +kernel
