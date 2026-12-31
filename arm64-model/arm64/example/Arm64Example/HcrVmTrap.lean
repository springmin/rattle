-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TVM/TRVM traps for EL1 virtual-memory control registers. -/

def hcrVmState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tvm_trvm_bits :
    hcrTvmBit = 0x4000000 ∧ hcrTrvmBit = 0x40000000 := by
  decide +kernel

theorem hcr_vm_trap_pure_matrix :
    let tvm := hcrVmState .el1 hcrTvmBit
    let trvm := hcrVmState .el1 hcrTrvmBit
    let both := hcrVmState .el1 (hcrTvmBit ||| hcrTrvmBit)
    let el0 := hcrVmState .el0 (hcrTvmBit ||| hcrTrvmBit)
    let tvmEl0 := hcrVmState .el0 hcrTvmBit
    let trvmEl0 := hcrVmState .el0 hcrTrvmBit
    let hostEl0 := hcrVmState .el0
      (hcrTvmBit ||| hcrTrvmBit ||| hcrE2hBit ||| hcrTgeBit)
    sysRegTrapTarget tvm .sctlrEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .ttbr0El1 true = .toEl2 ∧
    sysRegTrapTarget tvm .ttbr1El1 true = .toEl2 ∧
    sysRegTrapTarget tvm .tcrEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .mairEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .sctlrEl1 false = .none ∧
    sysRegTrapTarget trvm .sctlrEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .ttbr0El1 false = .toEl2 ∧
    sysRegTrapTarget trvm .ttbr1El1 false = .toEl2 ∧
    sysRegTrapTarget trvm .tcrEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .mairEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .sctlrEl1 true = .none ∧
    sysRegTrapTarget both .sctlrEl1 true = .toEl2 ∧
    sysRegTrapTarget both .sctlrEl1 false = .toEl2 ∧
    sysRegTrapTarget tvm .vbarEl1 true = .none ∧
    sysRegTrapTarget tvm .cntkctlEl1 true = .none ∧
    sysRegTrapTarget trvm .vbarEl1 false = .none ∧
    sysRegTrapTarget tvm .esrEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .farEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .afsr0El1 true = .toEl2 ∧
    sysRegTrapTarget tvm .afsr1El1 true = .toEl2 ∧
    sysRegTrapTarget tvm .amairEl1 true = .toEl2 ∧
    sysRegTrapTarget tvm .contextidrEl1 true = .toEl2 ∧
    sysRegTrapTarget trvm .esrEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .farEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .afsr0El1 false = .toEl2 ∧
    sysRegTrapTarget trvm .afsr1El1 false = .toEl2 ∧
    sysRegTrapTarget trvm .amairEl1 false = .toEl2 ∧
    sysRegTrapTarget trvm .contextidrEl1 false = .toEl2 ∧
    sysRegTrapTarget tvm .contextidrEl1 false = .none ∧
    sysRegTrapTarget trvm .farEl1 true = .none ∧
    sysRegTrapTarget tvmEl0 .porEl0 true = .toEl2 ∧
    sysRegTrapTarget trvmEl0 .porEl0 false = .toEl2 ∧
    sysRegTrapTarget tvmEl0 .porEl0 false = .toEl1 ∧
    sysRegTrapTarget hostEl0 .porEl0 true = .none ∧
    sysRegTrapTarget hostEl0 .porEl0 false = .none ∧
    sysRegTrapTarget tvm .s2porEl1 true = .toEl2 ∧
    sysRegTrapTarget trvm .s2porEl1 false = .toEl2 ∧
    sysRegTrapTarget tvm .s2porEl1 false = .toEl3 ∧
    sysRegTrapTarget el0 .sctlrEl1 true = .toEl1 ∧
    sysRegTrapTarget el0 .ttbr0El1 false = .toEl1 ∧
    sysRegTrapTarget (hcrVmState .el2 hcrTvmBit) .sctlrEl1 true = .none ∧
    sysRegTrapTarget (hcrVmState .el3 hcrTvmBit) .sctlrEl1 true = .none := by
  decide +kernel

def hcrTrapStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def hcrSctlrWriteProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .sctlrEl1 (x 1)))
  mem.write32 0x2004 (encode .nop)

def hcrSctlrWriteState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrSctlrWriteProgram,
             regs := (RegFile.zero.set (x 1) 0x1234) }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tvm_sctlr_write_traps_el2 :
    let r := hcrTrapStep (hcrSctlrWriteState hcrTvmBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .sctlrEl1 true (x 1) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true ∧
    r.sys.sctlrEl1 = 0 := by
  native_decide

theorem hcr_trvm_only_allows_sctlr_write :
    let r := hcrTrapStep (hcrSctlrWriteState hcrTrvmBit)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.sys.sctlrEl1 = 0x1234 := by
  native_decide

def hcrTtbrReadProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .ttbr0El1))
  mem.write32 0x2004 (encode .nop)

def hcrTtbrReadState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrTtbrReadProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             ttbr0El1 := 0xABCD, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_trvm_ttbr_read_traps_el2 :
    let r := hcrTrapStep (hcrTtbrReadState hcrTrvmBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .ttbr0El1 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

theorem hcr_tvm_only_allows_ttbr_read :
    let r := hcrTrapStep (hcrTtbrReadState hcrTvmBit)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.getReg (x 0) = 0xABCD := by
  native_decide

def hcrEl0VbarReadProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .ttbr0El1))

def hcrEl0VbarReadState : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrEl0VbarReadProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             hcrEl2 := hcrTvmBit ||| hcrTrvmBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_vm_el0_still_traps_el1 :
    let r := hcrTrapStep hcrEl0VbarReadState
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForSysRegTrap .ttbr0El1 false (x 0) := by
  native_decide


def hcrContextReadProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .contextidrEl1))
  mem.write32 0x2004 (encode .nop)

def hcrContextReadState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrContextReadProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             contextidrEl1 := 0xCAFE1234, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_trvm_contextidr_read_traps_el2 :
    let r := hcrTrapStep (hcrContextReadState hcrTrvmBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.esrEl2 = esrForSysRegTrap .contextidrEl1 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

def hcrAmairWriteProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .amairEl1 (x 1)))
  mem.write32 0x2004 (encode .nop)

def hcrAmairWriteState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrAmairWriteProgram,
             regs := (RegFile.zero.set (x 1) 0x55AA55AA) }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tvm_amair_write_traps_el2 :
    let r := hcrTrapStep (hcrAmairWriteState hcrTvmBit)
    r.sys.currentEl = .el2 ∧
    r.sys.esrEl2 = esrForSysRegTrap .amairEl1 true (x 1) ∧
    r.sys.amairEl1 = 0 := by
  native_decide
