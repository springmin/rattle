-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_ECV counter scale/frequency registers CNTSCALE_EL2,
    CNTISCALE_EL2 and CNTVFRQ_EL2: encodings, class, full-width storage,
    independence from CNTPOFF_EL2, MSR/MRS execution and EL0/EL1 traps. -/

def cntScaleBase (el : ExceptionLevel) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 (encode .nop)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000 } }

theorem cnt_scale_frequency_encodings :
    encode (.mrs (x 0) .cntscaleEl2) = 0xD53CE080 ∧
    encode (.msr .cntscaleEl2 (x 1)) = 0xD51CE081 ∧
    encode (.mrs (x 0) .cntiscaleEl2) = 0xD53CE0A0 ∧
    encode (.msr .cntiscaleEl2 (x 1)) = 0xD51CE0A1 ∧
    encode (.mrs (x 0) .cntvfrqEl2) = 0xD53CE0E0 ∧
    encode (.msr .cntvfrqEl2 (x 1)) = 0xD51CE0E1 ∧
    decode? 0xD53CE080 = some (.mrs (x 0) .cntscaleEl2) ∧
    decode? 0xD51CE081 = some (.msr .cntscaleEl2 (x 1)) ∧
    decode? 0xD53CE0A0 = some (.mrs (x 0) .cntiscaleEl2) ∧
    decode? 0xD51CE0A1 = some (.msr .cntiscaleEl2 (x 1)) ∧
    decode? 0xD53CE0E0 = some (.mrs (x 0) .cntvfrqEl2) ∧
    decode? 0xD51CE0E1 = some (.msr .cntvfrqEl2 (x 1)) ∧
    decode? (encode (.mrs (x 5) .cntscaleEl2)) =
      some (.mrs (x 5) .cntscaleEl2) ∧
    decode? (encode (.msr .cntiscaleEl2 (x 7))) =
      some (.msr .cntiscaleEl2 (x 7)) ∧
    decode? (encode (.mrs (x 30) .cntvfrqEl2)) =
      some (.mrs (x 30) .cntvfrqEl2) ∧
    sysRegClass .cntscaleEl2 = .el2 ∧
    sysRegClass .cntiscaleEl2 = .el2 ∧
    sysRegClass .cntvfrqEl2 = .el2 ∧
    cntscaleEl2Mask = 0xFFFFFFFFFFFFFFFF ∧
    cntiscaleEl2Mask = 0xFFFFFFFFFFFFFFFF ∧
    cntvfrqEl2Mask = 0xFFFFFFFFFFFFFFFF := by
  decide +kernel

theorem cnt_scale_frequency_read_write :
    let m0 := cntScaleBase .el2
    let a := writeSysReg m0 .cntscaleEl2 0x1111111111111111
    let b := writeSysReg a .cntiscaleEl2 0x2222222222222222
    let c := writeSysReg b .cntvfrqEl2 0x3333333333333333
    let all := writeSysReg m0 .cntscaleEl2 0xFFFFFFFFFFFFFFFF
    let poff := writeSysReg c .cntpoffEl2 0x4444444444444444
    readSysReg m0 .cntscaleEl2 = 0 ∧
    readSysReg m0 .cntiscaleEl2 = 0 ∧
    readSysReg m0 .cntvfrqEl2 = 0 ∧
    readSysReg a .cntscaleEl2 = 0x1111111111111111 ∧
    readSysReg a .cntiscaleEl2 = 0 ∧
    readSysReg a .cntvfrqEl2 = 0 ∧
    readSysReg b .cntscaleEl2 = 0x1111111111111111 ∧
    readSysReg b .cntiscaleEl2 = 0x2222222222222222 ∧
    readSysReg b .cntvfrqEl2 = 0 ∧
    readSysReg c .cntscaleEl2 = 0x1111111111111111 ∧
    readSysReg c .cntiscaleEl2 = 0x2222222222222222 ∧
    readSysReg c .cntvfrqEl2 = 0x3333333333333333 ∧
    readSysReg all .cntscaleEl2 = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg all .cntiscaleEl2 = 0 ∧
    readSysReg all .cntvfrqEl2 = 0 ∧
    readSysReg poff .cntscaleEl2 = 0x1111111111111111 ∧
    readSysReg poff .cntiscaleEl2 = 0x2222222222222222 ∧
    readSysReg poff .cntvfrqEl2 = 0x3333333333333333 ∧
    readSysReg poff .cntpoffEl2 = 0x4444444444444444 := by
  decide +kernel

theorem cnt_scale_frequency_access_matrix :
    let m (el : ExceptionLevel) (_hcr : UInt64) := cntScaleBase el
    sysRegTrapTarget (m .el0 0) .cntscaleEl2 false = .toEl2 ∧
    sysRegTrapTarget (m .el0 0) .cntiscaleEl2 true = .toEl2 ∧
    sysRegTrapTarget (m .el0 0) .cntvfrqEl2 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 0) .cntscaleEl2 false = .toEl2 ∧
    sysRegTrapTarget (m .el1 0) .cntiscaleEl2 true = .toEl2 ∧
    sysRegTrapTarget (m .el1 0) .cntvfrqEl2 true = .toEl2 ∧
    sysRegTrapTarget (m .el2 0) .cntscaleEl2 false = .none ∧
    sysRegTrapTarget (m .el2 0) .cntiscaleEl2 true = .none ∧
    sysRegTrapTarget (m .el2 0) .cntvfrqEl2 false = .none ∧
    sysRegTrapTarget (m .el3 0) .cntscaleEl2 false = .none ∧
    sysRegTrapTarget (m .el3 0) .cntiscaleEl2 true = .none ∧
    sysRegTrapTarget (m .el3 0) .cntvfrqEl2 false = .none := by
  decide +kernel

def cntScaleProgram : Memory :=
  let m := Memory.zero.write32 0x2000
    (encode (.msr .cntscaleEl2 (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 2) .cntscaleEl2))
  let m := m.write32 0x2008 (encode (.msr .cntiscaleEl2 (x 3)))
  let m := m.write32 0x200C (encode (.mrs (x 4) .cntiscaleEl2))
  let m := m.write32 0x2010 (encode (.msr .cntvfrqEl2 (x 5)))
  m.write32 0x2014 (encode (.mrs (x 6) .cntvfrqEl2))

def cntScaleSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => cntScaleSteps n m'
      | _ => m

def cntScaleExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := cntScaleProgram,
             regs := (((RegFile.zero.set (x 1) 0x123456789ABCDEF0).set
               (x 3) 0xFEDCBA9876543210).set (x 5) 0x0F0F0F0F0F0F0F0F) }
    sys := { currentEl := .el2, pstate := { el := .el2, i := true } } }

def cntScaleSingleStep (el : ExceptionLevel) (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop),
             regs := RegFile.zero.set (x 1) 0x55 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000 } }

def cntScaleRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem cnt_scale_frequency_execution_and_traps :
    let r := cntScaleSteps 6 cntScaleExecState
    let el1Wr := cntScaleRun (cntScaleSingleStep .el1 (.msr .cntscaleEl2 (x 1)))
    let el1Rd := cntScaleRun (cntScaleSingleStep .el1 (.mrs (x 2) .cntvfrqEl2))
    let el0Rd := cntScaleRun (cntScaleSingleStep .el0 (.mrs (x 2) .cntiscaleEl2))
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 2) = 0x123456789ABCDEF0 ∧
    r.cpu.getReg (x 4) = 0xFEDCBA9876543210 ∧
    r.cpu.getReg (x 6) = 0x0F0F0F0F0F0F0F0F ∧
    r.timer.cntscaleEl2 = 0x123456789ABCDEF0 ∧
    r.timer.cntiscaleEl2 = 0xFEDCBA9876543210 ∧
    r.timer.cntvfrqEl2 = 0x0F0F0F0F0F0F0F0F ∧
    el1Wr.sys.currentEl = .el2 ∧ el1Wr.cpu.pc = 0x800400 ∧
    el1Wr.sys.esrEl2 = esrForSysRegTrap .cntscaleEl2 true (x 1) ∧
    el1Rd.sys.currentEl = .el2 ∧ el1Rd.cpu.pc = 0x800400 ∧
    el1Rd.sys.esrEl2 = esrForSysRegTrap .cntvfrqEl2 false (x 2) ∧
    el0Rd.sys.currentEl = .el2 ∧ el0Rd.cpu.pc = 0x800400 ∧
    el0Rd.sys.esrEl2 = esrForSysRegTrap .cntiscaleEl2 false (x 2) := by
  native_decide
