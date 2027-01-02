-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! GICv3 EL2/EL3 CPU-interface system registers ICC_SRE_EL2,
    ICC_SRE_EL3, ICC_CTLR_EL3 and ICC_IGRPEN1_EL3: encodings, decode/encode
    round trips, writable masks, reset values, MSR/MRS execution and
    EL0/EL1/EL2 access traps to EL2/EL3. -/

def gicEl23RunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def gicEl23State (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem gic_el23_encodings_and_masks :
    SysRegId.code .iccSreEl2 = 0xD53CC9A0 ∧
    SysRegId.code .iccCtlrEl3 = 0xD53ECC80 ∧
    SysRegId.code .iccSreEl3 = 0xD53ECCA0 ∧
    SysRegId.code .iccIgrpen1El3 = 0xD53ECCE0 ∧
    encode (.mrs (x 0) .iccSreEl2) = 0xD53CC9A0 ∧
    encode (.mrs (x 0) .iccCtlrEl3) = 0xD53ECC80 ∧
    encode (.mrs (x 0) .iccSreEl3) = 0xD53ECCA0 ∧
    encode (.mrs (x 0) .iccIgrpen1El3) = 0xD53ECCE0 ∧
    decode? 0xD53CC9A0 = some (.mrs (x 0) .iccSreEl2) ∧
    decode? 0xD53ECC80 = some (.mrs (x 0) .iccCtlrEl3) ∧
    decode? 0xD53ECCA0 = some (.mrs (x 0) .iccSreEl3) ∧
    decode? 0xD53ECCE0 = some (.mrs (x 0) .iccIgrpen1El3) ∧
    encode (.msr .iccSreEl2 (x 1)) = 0xD51CC9A1 ∧
    decode? 0xD51CC9A1 = some (.msr .iccSreEl2 (x 1)) ∧
    encode (.msr .iccCtlrEl3 (x 1)) = 0xD51ECC81 ∧
    decode? 0xD51ECC81 = some (.msr .iccCtlrEl3 (x 1)) ∧
    encode (.msr .iccSreEl3 (x 1)) = 0xD51ECCA1 ∧
    decode? 0xD51ECCA1 = some (.msr .iccSreEl3 (x 1)) ∧
    encode (.msr .iccIgrpen1El3 (x 1)) = 0xD51ECCE1 ∧
    decode? 0xD51ECCE1 = some (.msr .iccIgrpen1El3 (x 1)) ∧
    sysRegClass .iccSreEl2 = .el2 ∧
    sysRegClass .iccCtlrEl3 = .el3 ∧
    sysRegClass .iccSreEl3 = .el3 ∧
    sysRegClass .iccIgrpen1El3 = .el3 ∧
    iccSreWritableMask = 0xF ∧
    iccCtlrEl3WritableMask = 0x0002C07F ∧
    iccIgrpen1El3WritableMask = 0x3 ∧
    iccSreEnableBit = 0x8 ∧
    iccIgrpen1El3EnableG1nsBit = 0x1 ∧
    iccIgrpen1El3EnableG1sBit = 0x2 := by
  decide +kernel

theorem gic_el23_storage_masks_and_reset :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .iccSreEl2 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m1 .iccSreEl3 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m2 .iccCtlrEl3 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m3 .iccIgrpen1El3 0xFFFFFFFFFFFFFFFF
    readSysReg m0 .iccSreEl2 = 0xF ∧
    readSysReg m0 .iccSreEl3 = 0xF ∧
    readSysReg m0 .iccCtlrEl3 = 0 ∧
    readSysReg m0 .iccIgrpen1El3 = 0 ∧
    readSysReg m1 .iccSreEl2 = 0xF ∧
    readSysReg m2 .iccSreEl3 = 0xF ∧
    readSysReg m3 .iccCtlrEl3 = 0x0002C07F ∧
    readSysReg m4 .iccIgrpen1El3 = 0x3 := by
  native_decide

def gicEl23Program : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .iccSreEl3 (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 3) .iccSreEl3))
  let m := m.write32 0x2008 (encode (.msr .iccCtlrEl3 (x 1)))
  let m := m.write32 0x200C (encode (.mrs (x 4) .iccCtlrEl3))
  let m := m.write32 0x2010 (encode (.msr .iccIgrpen1El3 (x 1)))
  let m := m.write32 0x2014 (encode (.mrs (x 5) .iccIgrpen1El3))
  m.write32 0x2018 (encode .nop)

def gicEl23Steps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => gicEl23Steps n m'
      | _ => m

def gicEl23El3State : MachineState :=
  { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF,
             mem := gicEl23Program }
    sys := { currentEl := .el3, pstate := { el := .el3, spSel := true, i := true } } }

def gicEl23El2State : MachineState :=
  { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF,
             mem := (Memory.zero.write32 0x2000
               (encode (.msr .iccSreEl2 (x 1)))).write32 0x2004
               (encode (.mrs (x 0) .iccSreEl2)) }
    sys := { currentEl := .el2, pstate := { el := .el2, spSel := true, i := true } } }

theorem gic_el23_msr_mrs_execution :
    let rEl3 := gicEl23Steps 6 gicEl23El3State
    let rEl2 := gicEl23Steps 2 gicEl23El2State
    rEl3.cpu.pc = 0x2018 ∧
    rEl3.cpu.getReg (x 3) = 0xF ∧
    rEl3.cpu.getReg (x 4) = 0x0002C07F ∧
    rEl3.cpu.getReg (x 5) = 0x3 ∧
    rEl3.gic.iccSreEl3 = 0xF ∧
    rEl3.gic.iccCtlrEl3 = 0x0002C07F ∧
    rEl3.gic.iccIgrpen1El3 = 0x3 ∧
    rEl2.cpu.pc = 0x2008 ∧
    rEl2.cpu.getReg (x 0) = 0xF ∧
    rEl2.gic.iccSreEl2 = 0xF := by
  native_decide

theorem gic_el23_access_traps :
    let rEl1Sre2 := gicEl23RunWord
      (gicEl23State .el1 (.mrs (x 0) .iccSreEl2))
    let rEl1Sre2Wr := gicEl23RunWord
      (gicEl23State .el1 (.msr .iccSreEl2 (x 1)) 0x55)
    let rEl0Sre2 := gicEl23RunWord
      (gicEl23State .el0 (.mrs (x 0) .iccSreEl2))
    let rEl1Ctlr3 := gicEl23RunWord
      (gicEl23State .el1 (.mrs (x 0) .iccCtlrEl3))
    let rEl2Igrpen3 := gicEl23RunWord
      (gicEl23State .el2 (.mrs (x 0) .iccIgrpen1El3))
    let rEl0Sre3 := gicEl23RunWord
      (gicEl23State .el0 (.mrs (x 0) .iccSreEl3))
    let rEl3Sre2 := gicEl23RunWord
      (gicEl23State .el3 (.mrs (x 0) .iccSreEl2))
    rEl1Sre2.sys.currentEl = .el2 ∧ rEl1Sre2.cpu.pc = 0x800400 ∧
    rEl1Sre2.sys.esrEl2 = esrForSysRegTrap .iccSreEl2 false (x 0) ∧
    rEl1Sre2Wr.sys.currentEl = .el2 ∧ rEl1Sre2Wr.cpu.pc = 0x800400 ∧
    rEl1Sre2Wr.sys.esrEl2 = esrForSysRegTrap .iccSreEl2 true (x 1) ∧
    rEl0Sre2.sys.currentEl = .el2 ∧ rEl0Sre2.cpu.pc = 0x800400 ∧
    rEl0Sre2.sys.esrEl2 = esrForSysRegTrap .iccSreEl2 false (x 0) ∧
    rEl1Ctlr3.sys.currentEl = .el3 ∧ rEl1Ctlr3.cpu.pc = 0x600400 ∧
    rEl1Ctlr3.sys.esrEl3 = esrForSysRegTrap .iccCtlrEl3 false (x 0) ∧
    rEl2Igrpen3.sys.currentEl = .el3 ∧ rEl2Igrpen3.cpu.pc = 0x600400 ∧
    rEl2Igrpen3.sys.esrEl3 = esrForSysRegTrap .iccIgrpen1El3 false (x 0) ∧
    rEl0Sre3.sys.currentEl = .el3 ∧ rEl0Sre3.cpu.pc = 0x600400 ∧
    rEl0Sre3.sys.esrEl3 = esrForSysRegTrap .iccSreEl3 false (x 0) ∧
    rEl3Sre2.sys.currentEl = .el3 ∧ rEl3Sre2.cpu.pc = 0x2004 ∧
    rEl3Sre2.cpu.getReg (x 0) = 0xF := by
  native_decide
