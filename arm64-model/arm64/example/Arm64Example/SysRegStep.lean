-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def sysStepMemory : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.msr .ttbr0El1 (x 1)))
  let mem := mem.write32 0x1004 (encode (.mrs (x 2) .ttbr0El1))
  let mem := mem.write32 0x1008 (encode (.msr .cntpCvalEl0 (x 1)))
  mem.write32 0x100C (encode (.mrs (x 3) .cntpCvalEl0))

def sysStepStart : MachineState :=
  { cpu := { pc := 0x1000, mem := sysStepMemory,
             regs := RegFile.zero.set (x 1) 0x2000 }
    sys := { currentEl := .el1, pstate := { el := .el1 }, ttbr0El1 := 0x1000 }
    tlb := ({} : TlbState).insert 0x1234 0x8000 0x403 }

def sysStepOk (o : SystemOutcome) : MachineState :=
  match o with
  | .running m => m
  | _ => {}

def sysStep1 := sysStepOk (stepSystemWithSysRegs sysStepStart)
def sysStep2 := sysStepOk (stepSystemWithSysRegs sysStep1)
def sysStep3 := sysStepOk (stepSystemWithSysRegs sysStep2)
def sysStep4 := sysStepOk (stepSystemWithSysRegs sysStep3)

theorem msr_ttbr0_writes_and_invalidates_tlb :
    sysStep1.sys.ttbr0El1 = 0x2000 ∧
    sysStep1.tlb.entries.length = 0 ∧
    sysStep1.cpu.pc = 0x1004 := by
  decide +kernel

theorem mrs_ttbr0_reads_value :
    sysStep2.cpu.getReg (x 2) = 0x2000 ∧
    sysStep2.cpu.pc = 0x1008 := by
  decide +kernel

theorem msr_timer_cval :
    sysStep3.timer.cntpCval = 0x2000 ∧ sysStep3.cpu.pc = 0x100C := by
  decide +kernel

theorem mrs_timer_cval :
    sysStep4.cpu.getReg (x 3) = 0x2000 ∧ sysStep4.cpu.pc = 0x1010 := by
  decide +kernel

