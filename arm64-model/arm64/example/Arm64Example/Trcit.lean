-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_ITE TRCIT trace instrumentation SYS alias: encodings for regular
    and zero registers, decode/encode round trips, and architectural no-op
    execution preserving registers, flags, and SP. -/

abbrev trcitInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.trcit rt)))

theorem trcit_encodings :
    encode (trcitInstr (x 0)) = 0xD50B72E0 ∧
    decode? 0xD50B72E0 = some (trcitInstr (x 0)) ∧
    encode (trcitInstr (x 5)) = 0xD50B72E5 ∧
    decode? 0xD50B72E5 = some (trcitInstr (x 5)) ∧
    encode (trcitInstr (x 30)) = 0xD50B72FE ∧
    decode? 0xD50B72FE = some (trcitInstr (x 30)) ∧
    encode (trcitInstr (x 31)) = 0xD50B72FF ∧
    decode? 0xD50B72FF = some (trcitInstr (x 31)) ∧
    decode? 0xD50B72DF = none := by
  decide +kernel

def trcitRun (s : State) (w : UInt32) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 w }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem trcit_pure_noop :
    let s0 : State :=
      { pc := 0x2000, sp := 0x12345678,
        flags := { n := true, z := false, c := true, v := false },
        regs := (RegFile.zero.set (x 5) 0xCAFEBABE).set (x 2) 0x1234 }
    let r := trcitRun s0 0xD50B72E5
    r.pc = 0x2004 ∧
    r.sp = 0x12345678 ∧
    r.flags = s0.flags ∧
    r.getReg (x 5) = 0xCAFEBABE ∧
    r.getReg (x 2) = 0x1234 := by
  native_decide

def trcitMachine (el : ExceptionLevel) (w : UInt32) : MachineState :=
  { cpu := { pc := 0x2000,
             regs := (RegFile.zero.set (x 5) 0xDEADBEEF).set (x 2) 0x99,
             mem := Memory.write32 Memory.zero 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def trcitRunM (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem trcit_system_noop_el0_el1 :
    let el0 := trcitRunM (trcitMachine .el0 0xD50B72E5)
    let el1 := trcitRunM (trcitMachine .el1 0xD50B72FF)
    el0.sys.currentEl = .el0 ∧ el0.cpu.pc = 0x2004 ∧
    el0.cpu.getReg (x 5) = 0xDEADBEEF ∧
    el0.cpu.getReg (x 2) = 0x99 ∧
    el1.sys.currentEl = .el1 ∧ el1.cpu.pc = 0x2004 ∧
    el1.cpu.getReg (x 5) = 0xDEADBEEF := by
  native_decide
