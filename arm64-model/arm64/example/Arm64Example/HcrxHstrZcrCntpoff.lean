-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCRX_EL2/HSTR_EL2/ZCR_EL1/CNTPOFF_EL2 semantics: write masks, HXEn/ECVEn
    gating, TMEA virtual SError routing, HSTR coarse trap helper, ZCR_EL1
    effective non-streaming VL, and CNTPOFF physical timer/counter views. -/

def hzBase (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x1000, mem := Memory.zero.write32 0x1000 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcrx_hstr_masks_and_hxen_gate :
    hcrxTmeaBit = 0x1000 ∧
    hcrxEl2ValidMask = 0x5C0DFFF ∧
    hstrEl2ValidMask = 0x3FFFF ∧
    scrHxenBit = 0x4000000000 ∧
    scrEcvenBit = 0x10000000 ∧
    (let m := writeSysReg (hzBase .el2 0) .hcrxEl2 0xFFFFFFFFFFFFFFFF
     m.sys.hcrxEl2 = 0x5C0DFFF ∧ readSysReg m .hcrxEl2 = 0x5C0DFFF) ∧
    (let m := writeSysReg (hzBase .el2 0) .hstrEl2 0xFFFFFFFFFFFFFFFF
     m.sys.hstrEl2 = 0x3FFFF ∧ readSysReg m .hstrEl2 = 0x3FFFF) ∧
    isHcrxEl2Enabled (hzBase .el2 0) = false ∧
    isHcrxEl2Enabled { (hzBase .el2 0) with
      sys := { (hzBase .el2 0).sys with scrEl3 := scrHxenBit } } = true ∧
    (let m := { (hzBase .el2 0) with
        sys := { (hzBase .el2 0).sys with hcrxEl2 := hcrxTmeaBit } }
     effectiveHcrxEl2 m = 0 ∧
     (let on := { m with sys := { m.sys with scrEl3 := scrHxenBit } }
      effectiveHcrxEl2 on = hcrxTmeaBit)) := by
  native_decide

theorem hcrx_tmea_virtual_serror_matrix :
    let base := hzBase .el0 (hcrVmBit ||| hcrVseBit)
    let withTmea := { base with
      sys := { base.sys with
        hcrxEl2 := hcrxTmeaBit, scrEl3 := scrHxenBit,
        pstate := { el := .el0, i := false, f := false, a := false } } }
    let noHxen := { withTmea with
      sys := { withTmea.sys with scrEl3 := 0 } }
    let noTmea := { withTmea with
      sys := { withTmea.sys with hcrxEl2 := 0 } }
    let amoNoHcrx := { base with
      sys := { base.sys with
        hcrEl2 := hcrVmBit ||| hcrAmoBit ||| hcrVseBit
        pstate := { el := .el0, i := false, f := false, a := false } } }
    let masked := { withTmea with
      sys := { withTmea.sys with pstate :=
        { el := .el0, i := false, f := false, a := true } } }
    let fired := tickAndService withTmea 1
    let gated := tickAndService noHxen 1
    let noSrc := tickAndService noTmea 1
    let amoFired := tickAndService amoNoHcrx 1
    let maskedOut := tickAndService masked 1
    virtualSerrorPending withTmea = true ∧
    virtualSerrorPending noHxen = false ∧
    virtualSerrorPending noTmea = false ∧
    virtualSerrorPending amoNoHcrx = true ∧
    fired.sys.currentEl = .el1 ∧ fired.cpu.pc = 0x400580 ∧
    fired.sys.pstate.a = true ∧ fired.sys.elrEl1 = 0x1000 ∧
    gated.sys.currentEl = .el0 ∧ gated.cpu.pc = 0x1000 ∧
    noSrc.sys.currentEl = .el0 ∧ noSrc.cpu.pc = 0x1000 ∧
    amoFired.sys.currentEl = .el1 ∧ amoFired.cpu.pc = 0x400580 ∧
    maskedOut.sys.currentEl = .el0 ∧ maskedOut.cpu.pc = 0x1000 := by
  native_decide

theorem hstr_el2_coarse_trap_matrix :
    let hstr : UInt64 := ((1 : UInt64) <<< 0) ||| ((1 : UInt64) <<< 1) |||
      ((1 : UInt64) <<< 3) ||| ((1 : UInt64) <<< 4) |||
      ((1 : UInt64) <<< 14) ||| ((1 : UInt64) <<< 15)
    let m := { (hzBase .el2 0) with
      sys := { (hzBase .el2 0).sys with hstrEl2 := hstr } }
    hstrEl2Traps m 0 5 1 = true ∧
    hstrEl2Traps m 1 7 1 = true ∧
    hstrEl2Traps m 2 2 1 = false ∧
    hstrEl2Traps m 3 2 1 = true ∧
    hstrEl2Traps m 7 1 2 = true ∧
    hstrEl2Traps m 15 0 1 = true ∧
    hstrEl2Traps m 0 15 2 = true ∧
    hstrEl2Traps m 4 4 1 = false ∧
    hstrEl2Traps m 4 4 2 = false ∧
    hstrEl2Traps m 14 1 1 = false ∧
    hstrEl2Traps m 1 14 2 = false ∧
    hstrEl2Traps m 5 5 1 = false := by
  decide +kernel

def zcrState (el : ExceptionLevel) (hcr zcr : UInt64) (baseVl : Nat := 512) :
    MachineState :=
  let m := hzBase el hcr
  { m with
      cpu := { m.cpu with sve := { vl := baseVl } }
      sys := { m.sys with zcrEl1 := zcr } }

theorem zcr_el1_effective_vl_matrix :
    zcrLenField 0 = 0 ∧
    zcrLenField 0xFFFFFFFF = 15 ∧
    (writeSysReg (hzBase .el2 0) .zcrEl1 0xFFFFFFFF).sys.zcrEl1 = 0xF ∧
    effectiveNonStreamingVl (zcrState .el1 0 1) = 256 ∧
    effectiveNonStreamingVl (zcrState .el1 0 0) = 128 ∧
    effectiveNonStreamingVl (zcrState .el1 0 3) = 512 ∧
    effectiveNonStreamingVl (zcrState .el1 0 0xF) = 512 ∧
    effectiveNonStreamingVl (zcrState .el1 0 3 256) = 256 ∧
    effectiveNonStreamingVl (zcrState .el0 0 1) = 256 ∧
    effectiveNonStreamingVl (zcrState .el0 (hcrE2hBit ||| hcrTgeBit) 0) = 512 ∧
    effectiveNonStreamingVl (zcrState .el2 0 0) = 512 ∧
    effectiveNonStreamingVl (zcrState .el3 0 0) = 512 := by
  decide +kernel

def zcrExecState (el : ExceptionLevel) (hcr zcr : UInt64) (baseVl : Nat := 512) :
    MachineState :=
  let m := zcrState el hcr zcr baseVl
  { m with
      cpu := { m.cpu with
        pc := 0x2000
        mem := Memory.zero.write32 0x2000
          (encode (.vFp (.misc (.sveRdvl (x 5) 1)))) }
      sys := { m.sys with
        cpacrEl1 := 0x03330000
        cptrEl2 := 0x03330000
        cptrEl3 := 0x1100 } }

def zcrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem zcr_el1_rdvl_uses_effective_vl :
    let s1 := zcrRun (zcrExecState .el1 0 1)
    let s0 := zcrRun (zcrExecState .el1 0 0)
    let s3 := zcrRun (zcrExecState .el1 0 3)
    let s2 := zcrRun (zcrExecState .el2 0 0)
    let sh := zcrRun (zcrExecState .el0 (hcrE2hBit ||| hcrTgeBit) 0)
    s1.cpu.getReg (x 5) = 32 ∧ s1.cpu.sve.vl = 512 ∧ s1.cpu.pc = 0x2004 ∧
    s0.cpu.getReg (x 5) = 16 ∧ s0.cpu.sve.vl = 512 ∧
    s3.cpu.getReg (x 5) = 64 ∧ s3.cpu.sve.vl = 512 ∧
    s2.cpu.getReg (x 5) = 64 ∧ s2.cpu.sve.vl = 512 ∧
    sh.cpu.getReg (x 5) = 64 ∧ sh.cpu.sve.vl = 512 := by
  native_decide

def cntpoffState (el : ExceptionLevel) (hcr cnthctl scr cntpoff : UInt64)
    (cntpct cval : UInt64) (ctl : UInt64 := 1) : MachineState :=
  let m := hzBase el hcr
  { m with
      timer := { cntpct := cntpct, cntpCval := cval, cntpCtl := ctl }
      sys := { m.sys with
        cnthctlEl2 := cnthctl, scrEl3 := scr, cntpoffEl2 := cntpoff,
        pstate := { el := el, i := false, f := false, a := false } } }

theorem cntpoff_el2_offset_conditions :
    let ecvState := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50
    physicalTimerOffset (cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50) = 60 ∧
    physicalTimerOffset (cntpoffState .el1 0 0 scrEcvenBit 60 100 50) = 0 ∧
    physicalTimerOffset (cntpoffState .el1 0 cnthctlEcvBit 0 60 100 50) = 0 ∧
    physicalTimerOffset
      (cntpoffState .el0 (hcrE2hBit ||| hcrTgeBit)
        cnthctlEcvBit scrEcvenBit 60 100 50) = 0 ∧
    physicalTimerOffset (cntpoffState .el2 0 cnthctlEcvBit scrEcvenBit 60 100 50) = 60 ∧
    physicalTimerOffset ecvState = 60 := by
  decide +kernel

theorem cntpoff_el2_timer_condition_and_counter_views :
    let ecvLow := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50
    let ecvHigh := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 30
    let noEcv := cntpoffState .el1 0 0 scrEcvenBit 60 100 50
    physicalTimerStatusMet ecvLow = false ∧
    physicalTimerPending ecvLow = false ∧
    physicalTimerPending ecvHigh = true ∧
    physicalTimerPending noEcv = true ∧
    readSysReg ecvLow .cntpctEl0 = 40 ∧
    readSysReg (cntpoffState .el2 0 cnthctlEcvBit scrEcvenBit 60 100 50)
      .cntpctEl0 = 100 ∧
    readSysReg ecvLow .cntpTvalEl0 = 10 ∧
    (let m := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 30 100 100
     let w := writeSysReg m .cntpTvalEl0 20
     w.timer.cntpCval = (100 - 30) + 20) ∧
    (let m := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50
     let w := writeSysReg m .cntpCtlEl0 1
     w.timer.cntpCtl = 1 ∧ physicalTimerPending w = false) ∧
    (let m := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50
     let w := writeSysReg m .cntpoffEl2 0
     w.sys.cntpoffEl2 = 0 ∧ physicalTimerPending w = true ∧
     (w.timer.cntpCtl &&& GenericTimer.istatusBit) != 0) := by
  native_decide

theorem cntpoff_el2_tick_routing :
    let noEcv := cntpoffState .el1 0 0 scrEcvenBit 60 100 50
    let withEcvLow := cntpoffState .el1 0 cnthctlEcvBit scrEcvenBit 60 100 50
    let noEcvTick := tickAndService noEcv 1
    let ecvTick := tickAndService withEcvLow 1
    noEcvTick.gic.active &&& gicBit 30 ≠ 0 ∧
    noEcvTick.sys.currentEl = .el1 ∧
    noEcvTick.sys.pstate.i = true ∧
    ecvTick.gic.active = 0 ∧
    ecvTick.gic.pending = 0 ∧
    ecvTick.sys.currentEl = .el1 ∧
    ecvTick.sys.pstate.i = false ∧
    ecvTick.cpu.pc = 0x1000 := by
  native_decide
