-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AArch32 compatibility registers: encodings/decoding, EL2/EL3 RES0
    SPSR_abt/fiq/irq/und behavior, NVx EL1 traps, and UNDEFINED behavior
    for absent AArch32-only registers and unsupported levels. -/

def a32CompatState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def a32CompatRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def a32CompatSamples : List (SysRegId × UInt32) :=
  [     (.spsrIrq, 0xD53C4300),
    (.spsrAbt, 0xD53C4320),
    (.spsrUnd, 0xD53C4340),
    (.spsrFiq, 0xD53C4360),
    (.dacr32El2, 0xD53C3000),
    (.fpexc32El2, 0xD53C5300),
    (.ifsr32El2, 0xD53C5020),
    (.sder32El2, 0xD53C1320),
    (.sder32El3, 0xD53E1120) ]

theorem aarch32_compat_encodings :
    (a32CompatSamples.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (sysRegClass p.1 = .el2)) = true) ∧
    isA32BankedSpsr .spsrAbt = true ∧
    isA32BankedSpsr .dacr32El2 = false ∧
    isA32AbsentCompatReg .dacr32El2 = true ∧
    isA32AbsentCompatReg .spsrAbt = false ∧
    isA32CompatReg .sder32El3 = true := by
  native_decide

theorem aarch32_banked_spsr_access :
    let hcrNv := hcrNvBit
    let rEl2Rd := a32CompatRun
      (a32CompatState .el2 (.mrs (x 0) .spsrAbt))
    let rEl2Wr := a32CompatRun
      (a32CompatState .el2 (.msr .spsrFiq (x 1)) 0x55)
    let rEl3Rd := a32CompatRun
      (a32CompatState .el3 (.mrs (x 0) .spsrUnd))
    let rEl3Wr := a32CompatRun
      (a32CompatState .el3 (.msr .spsrIrq (x 1)) 0x55)
    let rEl1NoNv := a32CompatRun
      (a32CompatState .el1 (.mrs (x 0) .spsrAbt))
    let rEl1Nv := a32CompatRun
      (a32CompatState .el1 (.mrs (x 0) .spsrAbt) 0 hcrNv)
    let rEl1NvWr := a32CompatRun
      (a32CompatState .el1 (.msr .spsrFiq (x 1)) 0x55 hcrNv)
    let rEl0 := a32CompatRun
      (a32CompatState .el0 (.mrs (x 0) .spsrAbt))
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Rd.cpu.getReg (x 0) = 0 ∧
    rEl2Wr.sys.currentEl = .el2 ∧ rEl2Wr.cpu.pc = 0x2004 ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Rd.cpu.getReg (x 0) = 0 ∧
    rEl3Wr.sys.currentEl = .el3 ∧ rEl3Wr.cpu.pc = 0x2004 ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Nv.sys.currentEl = .el2 ∧ rEl1Nv.cpu.pc = 0x800400 ∧
    rEl1Nv.sys.esrEl2 = esrForSysRegTrap .spsrAbt false (x 0) ∧
    rEl1NvWr.sys.currentEl = .el2 ∧ rEl1NvWr.cpu.pc = 0x800400 ∧
    rEl1NvWr.sys.esrEl2 = esrForSysRegTrap .spsrFiq true (x 1) ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide

theorem aarch32_absent_compat_registers_undefined :
    let rEl0 := a32CompatRun
      (a32CompatState .el0 (.mrs (x 0) .dacr32El2))
    let rEl1 := a32CompatRun
      (a32CompatState .el1 (.mrs (x 0) .fpexc32El2))
    let rEl2 := a32CompatRun
      (a32CompatState .el2 (.msr .ifsr32El2 (x 1)) 0x55)
    let rEl3a := a32CompatRun
      (a32CompatState .el3 (.mrs (x 0) .sder32El2))
    let rEl3b := a32CompatRun
      (a32CompatState .el3 (.msr .sder32El3 (x 1)) 0x55)
    let rEl2Spsr := a32CompatRun
      (a32CompatState .el2 (.msr .spsrUnd (x 1)) 0x55)
    rEl0.sys.currentEl = .el1 ∧ rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1.sys.currentEl = .el1 ∧ rEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3a.sys.currentEl = .el3 ∧ rEl3a.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3b.sys.currentEl = .el3 ∧ rEl3b.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl2Spsr.sys.currentEl = .el2 ∧ rEl2Spsr.cpu.pc = 0x2004 ∧
    readSysReg (a32CompatState .el2 .nop) .spsrAbt = 0 ∧
    readSysReg (writeSysReg (a32CompatState .el2 .nop) .spsrAbt 0x44)
      .spsrAbt = 0 := by
  native_decide
