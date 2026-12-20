-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- EL0 program: SVC #0 at 0x1000. EL1 vector at 0x400400: ERET. -/
def systemExecMemory : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.svc 0))
  mem.write32 0x400400 (encode .eret)

def systemExecStart : MachineState :=
  { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := systemExecMemory,
             flags := { n := true, z := false, c := true, v := false } }
    sys := { currentEl := .el0, pstate := { el := .el0, spSel := false }, vbarEl1 := 0x400000 } }

def systemExecStep1 : MachineState :=
  match stepSystem systemExecStart with
  | .running m => m
  | _ => {}

def systemExecStep2 : MachineState :=
  match stepSystem systemExecStep1 with
  | .running m => m
  | _ => {}

theorem svc_enters_el1_vector :
    systemExecStep1.cpu.pc = 0x400400 ∧
    systemExecStep1.sys.currentEl = .el1 ∧
    systemExecStep1.sys.elrEl1 = 0x1004 ∧
    systemExecStep1.sys.esrEl1 = 0x56000000 := by
  decide +kernel

theorem svc_masks_daif_and_saves_flags :
    systemExecStep1.sys.pstate.d = true ∧
    systemExecStep1.sys.pstate.i = true ∧
    systemExecStep1.sys.spsrEl1.n = true ∧
    systemExecStep1.sys.spsrEl1.el = .el0 := by
  decide +kernel

theorem eret_returns_to_el0 :
    systemExecStep2.cpu.pc = 0x1004 ∧
    systemExecStep2.sys.currentEl = .el0 ∧
    systemExecStep2.sys.pstate.el = .el0 ∧
    systemExecStep2.cpu.flags.n = true ∧
    systemExecStep2.cpu.flags.c = true := by
  decide +kernel

#eval systemExecStep1.cpu.pc
#eval systemExecStep2.cpu.pc
