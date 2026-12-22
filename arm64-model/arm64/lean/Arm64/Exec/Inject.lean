-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.El2
import Arm64.Exec.SystemStep

namespace Arm64

/-- Inject an exception of any class/source into EL1. -/
def injectException (m : MachineState) (kind : ExceptionKind) (source : ExceptionSource)
    (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  takeException m kind source esr far

def injectIrqVector (m : MachineState) (source : ExceptionSource) : MachineState :=
  injectException m .irq source

def injectFiqVector (m : MachineState) (source : ExceptionSource) : MachineState :=
  injectException m .fiq source

def injectSErrorVector (m : MachineState) (source : ExceptionSource) : MachineState :=
  injectException m .serror source

/-- Latch an asynchronous physical SError pending, for later delivery at an
    instruction boundary when PSTATE.A permits. -/
def injectAsyncSerror (m : MachineState) : MachineState :=
  setAsyncSerrorPending m

/-- Deliver a pending asynchronous physical SError according to SCR_EL3.EA /
    HCR_EL2.AMO routing and PSTATE.A masking. -/
def servicePendingSerror (m : MachineState) : MachineState :=
  deliverPendingPhysicalSerror m

/-- Inject a synchronous external abort using SyncExternalAbortTarget routing. -/
def injectSyncExternalAbort (m : MachineState)
    (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  takeSynchronousExternalAbort m esr far

/-- Inject an exception directly into EL2 using its vector table. -/
def injectEl2Exception (m : MachineState) (el2 : El2State) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) :
    MachineState × El2State :=
  trapToEl2With m el2 kind source esr far

theorem inj_fiq_lower_a64 :
    let m : MachineState := { cpu := { pc := 0x1000 }, sys := { vbarEl1 := 0x400000 } }
    (injectFiqVector m .lowerA64).cpu.pc = 0x400500 := by decide

theorem inj_serror_current_spx :
    let m : MachineState :=
      { cpu := { pc := 0x1000 },
        sys := { currentEl := .el1, pstate := { el := .el1, spSel := true }, vbarEl1 := 0x400000 } }
    (injectSErrorVector m .currentSPx).cpu.pc = 0x400380 := by decide

theorem inj_irq_saves_elr_far :
    let m : MachineState := { cpu := { pc := 0x2000 }, sys := { vbarEl1 := 0x400000 } }
    let m' := injectException m .synchronous .lowerA64 0x90000004 0x3000
    m'.sys.elrEl1 = 0x2000 ∧ m'.sys.farEl1 = 0x3000 ∧ m'.sys.esrEl1 = 0x90000004 ∧
      m'.cpu.pc = 0x400400 := by decide

theorem inj_el2_fiq_vector :
    let m : MachineState := { cpu := { pc := 0x2000 } }
    let el2 : El2State := { vbarEl2 := 0x800000 }
    let (m', e') := injectEl2Exception m el2 .fiq .lowerA64 0x22 0x4444
    m'.sys.currentEl = .el2 ∧ m'.cpu.pc = 0x800500 ∧ e'.farEl2 = 0x4444 := by
  decide

end Arm64
