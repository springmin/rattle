-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def exceptionExampleState : MachineState :=
  { cpu := { pc := 0x40_0040, sp := 0x7FFF_F000,
             flags := { n := true, z := false, c := true, v := false } }
    sys := { currentEl := .el0, pstate := { el := .el0, spSel := false }, vbarEl1 := 0x40_1000 } }

theorem svc_vector_target :
    (svcException exceptionExampleState).cpu.pc = 0x40_1400 := by
  decide +kernel

theorem svc_saves_elr :
    (svcException exceptionExampleState).sys.elrEl1 = 0x40_0040 := by
  decide +kernel

theorem svc_saves_spsr_flags :
    (svcException exceptionExampleState).sys.spsrEl1.n = true ∧
    (svcException exceptionExampleState).sys.spsrEl1.c = true ∧
    (svcException exceptionExampleState).sys.spsrEl1.z = false := by
  decide +kernel

theorem svc_eret_roundtrip :
    (eret (svcException exceptionExampleState)).cpu.pc = 0x40_0040 ∧
    (eret (svcException exceptionExampleState)).sys.currentEl = .el0 := by
  decide +kernel

#eval (exceptionTarget 0x40_1000 .irq .currentSPx)
