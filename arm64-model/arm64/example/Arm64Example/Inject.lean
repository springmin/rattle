-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def injectBase : MachineState :=
  { cpu := { pc := 0x1000 }, sys := { vbarEl1 := 0x400000 } }

def injectSpxBase : MachineState :=
  { cpu := { pc := 0x1000 },
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true }, vbarEl1 := 0x400000 } }

theorem inject_fiq_target :
    (injectFiqVector injectBase .lowerA64).cpu.pc = 0x400500 := by decide

theorem inject_irq_current_spx_target :
    (injectIrqVector injectSpxBase .currentSPx).cpu.pc = 0x400280 := by decide

theorem inject_se_error_current_spx_target :
    (injectSErrorVector injectSpxBase .currentSPx).cpu.pc = 0x400380 := by decide

