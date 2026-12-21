-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! CNTP/CNTV EL02 aliases, TVAL views, CNTHCTL_EL2.EL1NVPCT/NVVCT traps and
    NV2 NO_NV1 timer register redirection. -/

def telBase (el : ExceptionLevel) (hcr : UInt64) (cnthctl vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) (pc : UInt64 := 0x2000) (x1 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := pc, mem := mem, regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             cnthctlEl2 := cnthctl, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    timer := { cntpCval := 0x1000 }
    vtimer := { cntpCval := 0x1000 } }

def telRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem timer_tval_and_el02_encodings :
    encode (.mrs (x 0) .cntpTvalEl0) = 0xD53BE200 ∧
    encode (.msr .cntpTvalEl0 (x 1)) = 0xD51BE201 ∧
    encode (.mrs (x 0) .cntvTvalEl0) = 0xD53BE300 ∧
    encode (.msr .cntvTvalEl0 (x 1)) = 0xD51BE301 ∧
    encode (.mrs (x 0) .cntpTvalEl02) = 0xD53DE200 ∧
    encode (.msr .cntpTvalEl02 (x 1)) = 0xD51DE201 ∧
    encode (.mrs (x 0) .cntpCtlEl02) = 0xD53DE220 ∧
    encode (.msr .cntpCtlEl02 (x 1)) = 0xD51DE221 ∧
    encode (.mrs (x 0) .cntpCvalEl02) = 0xD53DE240 ∧
    encode (.msr .cntpCvalEl02 (x 1)) = 0xD51DE241 ∧
    encode (.mrs (x 0) .cntvTvalEl02) = 0xD53DE300 ∧
    encode (.msr .cntvTvalEl02 (x 1)) = 0xD51DE301 ∧
    encode (.mrs (x 0) .cntvCtlEl02) = 0xD53DE320 ∧
    encode (.msr .cntvCtlEl02 (x 1)) = 0xD51DE321 ∧
    encode (.mrs (x 0) .cntvCvalEl02) = 0xD53DE340 ∧
    encode (.msr .cntvCvalEl02 (x 1)) = 0xD51DE341 := by
  decide +kernel

theorem timer_el02_roundtrip :
    decode? (encode (.mrs (x 3) .cntpTvalEl02)) =
      some (.mrs (x 3) .cntpTvalEl02) ∧
    decode? (encode (.msr .cntpCtlEl02 (x 4))) =
      some (.msr .cntpCtlEl02 (x 4)) ∧
    decode? (encode (.mrs (x 5) .cntpCvalEl02)) =
      some (.mrs (x 5) .cntpCvalEl02) ∧
    decode? (encode (.msr .cntvTvalEl02 (x 6))) =
      some (.msr .cntvTvalEl02 (x 6)) ∧
    decode? (encode (.mrs (x 7) .cntvCtlEl02)) =
      some (.mrs (x 7) .cntvCtlEl02) ∧
    decode? (encode (.msr .cntvCvalEl02 (x 8))) =
      some (.msr .cntvCvalEl02 (x 8)) ∧
    decode? (encode (.mrs (x 9) .cntpTvalEl0)) =
      some (.mrs (x 9) .cntpTvalEl0) ∧
    decode? (encode (.msr .cntvTvalEl0 (x 10))) =
      some (.msr .cntvTvalEl0 (x 10)) := by
  decide +kernel

def telTimerState : MachineState :=
  { (telBase .el2 0) with
      timer := { cntpct := 100, cntpCval := 150, cntpCtl := 1 }
      vtimer := { cntpct := 200, cntpCval := 260, cntpCtl := 1 } }

theorem timer_tval_read_write_semantics :
    let m0 := telTimerState
    let pW := writeSysReg m0 .cntpTvalEl02 0xFFFFFFF0
    let pW0 := writeSysReg m0 .cntpTvalEl0 0x10
    let vW := writeSysReg m0 .cntvTvalEl02 0xFFFFFFF0
    let vW0 := writeSysReg m0 .cntvTvalEl0 0x10
    readSysReg m0 .cntpTvalEl02 = 0x32 ∧
    readSysReg m0 .cntpTvalEl0 = 0x32 ∧
    readSysReg m0 .cntvTvalEl02 = 0x3C ∧
    readSysReg m0 .cntvTvalEl0 = 0x3C ∧
    readSysReg m0 .cntpCtlEl02 = 1 ∧
    readSysReg m0 .cntvCvalEl02 = 260 ∧
    pW.timer.cntpCval = 84 ∧
    pW.timer.cntpCtl = 5 ∧
    readSysReg pW .cntpTvalEl02 = 0xFFFFFFF0 ∧
    pW0.timer.cntpCval = 116 ∧
    pW0.timer.cntpCtl = 1 ∧
    readSysReg pW0 .cntpTvalEl02 = 0x10 ∧
    vW.vtimer.cntpCval = 184 ∧
    vW.vtimer.cntpCtl = 5 ∧
    readSysReg vW .cntvTvalEl02 = 0xFFFFFFF0 ∧
    vW0.vtimer.cntpCval = 216 ∧
    vW0.vtimer.cntpCtl = 1 ∧
    readSysReg vW0 .cntvTvalEl02 = 0x10 := by
  native_decide

theorem el02_access_trap_matrix :
    let m (el : ExceptionLevel) (hcr cnthctl : UInt64) := telBase el hcr cnthctl
    sysRegTrapTarget (m .el2 0 0) .cntpCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el2 0 0) .cntpCvalEl02 true = .none ∧
    sysRegTrapTarget (m .el2 0 0) .cntvTvalEl02 false = .none ∧
    sysRegTrapTarget (m .el3 0 0) .cntvCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el0 0 0) .cntpTvalEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 0 0) .cntpCtlEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 hcrNvBit 0) .cntpCtlEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) 0)
      .cntpCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) 0)
      .cntpCvalEl02 true = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) 0)
      .cntvCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) 0)
      .cntvCvalEl02 true = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) 0)
      .cntpTvalEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvpctBit)
      .cntpCtlEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvpctBit)
      .cntpCvalEl02 true = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvpctBit)
      .cntvCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvvctBit)
      .cntvCtlEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvvctBit)
      .cntvCvalEl02 true = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvvctBit)
      .cntpCtlEl02 false = .none ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0)
      .cntpCtlEl02 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0)
      .cntvCvalEl02 true = .toEl2 := by
  decide +kernel

theorem nv2_el02_redirect_matrix :
    let m5 := telBase .el1 (hcrNvBit ||| hcrNv2Bit) 0 0x70000
    let m7 := telBase .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0 0x70000
    let m5p := telBase .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvpctBit 0x70000
    let m5v := telBase .el1 (hcrNvBit ||| hcrNv2Bit) cnthctlEl1NvvctBit 0x70000
    nv2RedirectOffset? m5 .cntpCtlEl02 = some 0x180 ∧
    nv2RedirectOffset? m5 .cntpCvalEl02 = some 0x178 ∧
    nv2RedirectOffset? m5 .cntvCtlEl02 = some 0x170 ∧
    nv2RedirectOffset? m5 .cntvCvalEl02 = some 0x168 ∧
    nv2RedirectOffset? m5 .cntpTvalEl02 = none ∧
    nv2RedirectOffset? m5 .cntpCtlEl0 = none ∧
    nv2RedirectOffset? m5 .cntvCtlEl0 = none ∧
    nv2RedirectAddress? m5 .cntpCtlEl02 = some 0x70180 ∧
    nv2RedirectAddress? m5 .cntvCvalEl02 = some 0x70168 ∧
    nv2RedirectOffset? m7 .cntpCtlEl02 = none ∧
    nv2RedirectOffset? m7 .cntvCvalEl02 = none ∧
    nv2RedirectOffset? m7 .cntpCtlEl0 = some 0x180 ∧
    nv2RedirectOffset? m7 .cntvCvalEl0 = some 0x168 ∧
    nv2RedirectOffset? m5p .cntpCtlEl02 = none ∧
    nv2RedirectOffset? m5p .cntpCvalEl02 = none ∧
    nv2RedirectOffset? m5p .cntvCtlEl02 = some 0x170 ∧
    nv2RedirectOffset? m5p .cntvCvalEl02 = some 0x168 ∧
    nv2RedirectOffset? m5v .cntvCtlEl02 = none ∧
    nv2RedirectOffset? m5v .cntvCvalEl02 = none ∧
    nv2RedirectOffset? m5v .cntpCtlEl02 = some 0x180 := by
  decide +kernel

theorem nv2_el02_memory_redirect_end_to_end :
    let hcr := hcrNvBit ||| hcrNv2Bit
    let wCR := encode (.mrs (x 0) .cntvCtlEl02)
    let memCR := (Memory.zero.write32 0x2000 wCR).write64 0x70170 0x33
    let sCR := telRun (telBase .el1 hcr 0 0x70000 memCR)
    let wCW := encode (.msr .cntpCvalEl02 (x 1))
    let sCW := telRun (telBase .el1 hcr 0 0x70000
      (Memory.zero.write32 0x2000 wCW) 0x2000 0xCAFE)
    let wVR := encode (.mrs (x 0) .cntvCvalEl02)
    let memVR := (Memory.zero.write32 0x2000 wVR).write64 0x70168 0x1234
    let sVR := telRun (telBase .el1 hcr 0 0x70000 memVR)
    sCR.cpu.pc = 0x2004 ∧
    sCR.cpu.getReg (x 0) = 0x33 ∧
    sCR.vtimer.cntpCtl = 0 ∧
    sCR.cpu.mem.read64 0x70170 = 0x33 ∧
    sCW.cpu.pc = 0x2004 ∧
    sCW.cpu.mem.read64 0x70178 = 0xCAFE ∧
    sCW.timer.cntpCval = 0x1000 ∧
    sVR.cpu.pc = 0x2004 ∧
    sVR.cpu.getReg (x 0) = 0x1234 ∧
    sVR.vtimer.cntpCval = 0x1000 ∧
    sVR.cpu.mem.read64 0x70168 = 0x1234 := by
  native_decide

theorem el02_nv2_ctl_tval_el1_traps :
    let hcr := hcrNvBit ||| hcrNv2Bit
    let wTR := encode (.mrs (x 0) .cntpTvalEl02)
    let sTR := telRun (telBase .el1 hcr 0 0x70000
      (Memory.zero.write32 0x2000 wTR))
    let wTW := encode (.msr .cntvTvalEl02 (x 1))
    let sTW := telRun (telBase .el1 hcr 0 0x70000
      (Memory.zero.write32 0x2000 wTW) 0x2000 0x44)
    sTR.sys.currentEl = .el2 ∧
    sTR.cpu.pc = 0x800400 ∧
    sTR.sys.elrEl2 = 0x2004 ∧
    sTR.sys.esrEl2 = esrForSysRegTrap .cntpTvalEl02 false (x 0) ∧
    sTW.sys.currentEl = .el2 ∧
    sTW.cpu.pc = 0x800400 ∧
    sTW.sys.elrEl2 = 0x2004 ∧
    sTW.sys.esrEl2 = esrForSysRegTrap .cntvTvalEl02 true (x 1) ∧
    sTW.vtimer.cntpCval = 0x1000 := by
  native_decide

theorem cnthctl_nv_trap_precedence_end_to_end :
    let hcr := hcrNvBit ||| hcrNv2Bit
    let wVR := encode (.mrs (x 0) .cntvCtlEl02)
    let memVR := (Memory.zero.write32 0x2000 wVR).write64 0x70170 0x77
    let sP := telRun (telBase .el1 hcr cnthctlEl1NvpctBit 0x70000
      (Memory.zero.write32 0x2000 (encode (.mrs (x 0) .cntpCtlEl02))))
    let wPW := encode (.msr .cntpCvalEl02 (x 1))
    let sPV := telRun (telBase .el1 hcr cnthctlEl1NvvctBit 0x70000 memVR)
    let sVW := telRun (telBase .el1 hcr cnthctlEl1NvpctBit 0x70000
      (Memory.zero.write32 0x2000 wPW) 0x2000 0x9999)
    sP.sys.currentEl = .el2 ∧ sP.cpu.pc = 0x800400 ∧
    sP.sys.elrEl2 = 0x2004 ∧
    sP.sys.esrEl2 = esrForSysRegTrap .cntpCtlEl02 false (x 0) ∧
    sP.timer.cntpCtl = 0 ∧
    sPV.sys.currentEl = .el2 ∧ sPV.cpu.pc = 0x800400 ∧
    sPV.sys.elrEl2 = 0x2004 ∧
    sPV.sys.esrEl2 = esrForSysRegTrap .cntvCtlEl02 false (x 0) ∧
    sPV.cpu.getReg (x 0) = 0 ∧
    sPV.cpu.mem.read64 0x70170 = 0x77 ∧
    sVW.sys.currentEl = .el2 ∧ sVW.cpu.pc = 0x800400 ∧
    sVW.sys.elrEl2 = 0x2004 ∧
    sVW.sys.esrEl2 = esrForSysRegTrap .cntpCvalEl02 true (x 1) ∧
    sVW.cpu.mem.read64 0x70178 = 0 := by
  native_decide

theorem el02_el2_direct_and_el1_non_nv_trap :
    let wER := encode (.mrs (x 0) .cntvCtlEl02)
    let wEW := encode (.msr .cntvCvalEl02 (x 1))
    let mE := { (telBase .el2 0) with
      timer := { cntpct := 10, cntpCval := 20, cntpCtl := 1 }
      vtimer := { cntpct := 30, cntpCval := 40, cntpCtl := 1 } }
    let sER := telRun { mE with cpu := { mE.cpu with
      mem := Memory.zero.write32 0x2000 wER } }
    let sEW := telRun { mE with
      cpu := { mE.cpu with
        mem := Memory.zero.write32 0x2000 wEW
        regs := RegFile.zero.set (x 1) 0x500 } }
    let sEL1 := telRun (telBase .el1 0 0 0 (Memory.zero.write32 0x2000 wER))
    sER.cpu.pc = 0x2004 ∧ sER.cpu.getReg (x 0) = 1 ∧
    sER.vtimer.cntpCtl = 1 ∧
    sEW.cpu.pc = 0x2004 ∧ sEW.vtimer.cntpCval = 0x500 ∧
    sEL1.sys.currentEl = .el2 ∧ sEL1.cpu.pc = 0x800400 ∧
    sEL1.sys.elrEl2 = 0x2004 ∧
    sEL1.sys.esrEl2 = esrForSysRegTrap .cntvCtlEl02 false (x 0) ∧
    sEL1.cpu.getReg (x 0) = 0 := by
  native_decide

def tvalEl0State (cntkctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := Memory.zero.write32 0x2000
               (encode (.mrs (x 0) .cntpTvalEl0)) }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, cntkctlEl1 := cntkctl }
    timer := { cntpct := 100, cntpCval := 150, cntpCtl := 1 } }

theorem tval_el0_cntkctl_trap_and_access :
    let denied := telRun (tvalEl0State 0)
    let allowed := telRun (tvalEl0State 0x100)
    sysRegClass .cntpTvalEl0 = .el0Timer ∧
    sysRegTrapTarget (tvalEl0State 0) .cntpTvalEl0 false = .toEl1 ∧
    sysRegTrapTarget (tvalEl0State 0x100) .cntpTvalEl0 false = .none ∧
    denied.sys.currentEl = .el1 ∧ denied.cpu.pc = 0x400400 ∧
    denied.sys.elrEl1 = 0x2004 ∧
    denied.sys.esrEl1 = esrForSysRegTrap .cntpTvalEl0 false (x 0) ∧
    denied.cpu.getReg (x 0) = 0 ∧
    allowed.sys.currentEl = .el0 ∧ allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 0) = 0x32 := by
  native_decide
