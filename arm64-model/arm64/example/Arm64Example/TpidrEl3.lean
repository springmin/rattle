-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! TPIDR_EL3: EL3-only thread identifier system register, MRS/MSR
    encodings, read/write state and higher-EL trap routing to EL3. -/

theorem tpidr_el3_encodings :
    encode (.mrs (x 0) .tpidrEl3) = 0xD53ED040 ∧
    encode (.msr .tpidrEl3 (x 1)) = 0xD51ED041 ∧
    decode? 0xD53ED040 = some (.mrs (x 0) .tpidrEl3) ∧
    decode? 0xD51ED041 = some (.msr .tpidrEl3 (x 1)) ∧
    decode? (encode (.mrs (x 7) .tpidrEl3)) =
      some (.mrs (x 7) .tpidrEl3) ∧
    sysRegClass .tpidrEl3 = .el3 := by
  decide +kernel

def tpidr3State (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tpidr3Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem tpidr_el3_rw_and_traps :
    let prog := (Memory.zero.write32 0x2000
        (encode (.msr .tpidrEl3 (x 1)))).write32 0x2004
        (encode (.mrs (x 0) .tpidrEl3))
    let base := tpidr3State .el3 0 0xCAFEBABE12345678
    let s0 := { base with cpu := { base.cpu with mem := prog } }
    let s1 := tpidr3Run s0
    let s2 := tpidr3Run s1
    let el2Read := tpidr3Run (tpidr3State .el2
      (encode (.mrs (x 0) .tpidrEl3)))
    let el1Write := tpidr3Run (tpidr3State .el1
      (encode (.msr .tpidrEl3 (x 1))) 0x55)
    let el0Read := tpidr3Run (tpidr3State .el0
      (encode (.mrs (x 0) .tpidrEl3)))
    s1.sys.fgt2.tpidrEl3 = 0xCAFEBABE12345678 ∧
    s1.cpu.pc = 0x2004 ∧
    s2.cpu.getReg (x 0) = 0xCAFEBABE12345678 ∧
    s2.cpu.pc = 0x2008 ∧
    readSysReg s1 .tpidrEl3 = 0xCAFEBABE12345678 ∧
    el2Read.sys.currentEl = .el3 ∧
    el2Read.cpu.pc = 0x600400 ∧
    el2Read.sys.esrEl3 = esrForSysRegTrap .tpidrEl3 false (x 0) ∧
    el1Write.sys.currentEl = .el3 ∧
    el1Write.cpu.pc = 0x600400 ∧
    el1Write.sys.esrEl3 = esrForSysRegTrap .tpidrEl3 true (x 1) ∧
    el1Write.sys.fgt2.tpidrEl3 = 0 ∧
    el0Read.sys.currentEl = .el3 ∧
    el0Read.cpu.pc = 0x600400 ∧
    el0Read.sys.esrEl3 = esrForSysRegTrap .tpidrEl3 false (x 0) := by
  native_decide
