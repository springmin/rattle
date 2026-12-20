-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.Step
import Arm64.State.System

namespace Arm64

inductive SystemOutcome where
  | running (m : MachineState)
  | halted (code : Int)
  | fault (reason : String)
  | svc (m : MachineState) (imm : UInt32)

/-- Raise an IRQ in the GIC and deliver it through the EL1 IRQ vector when unmasked. -/
def deliverPendingIrq (m : MachineState) : MachineState :=
  if m.sys.pstate.i then m
  else
    match m.gic.pendingIrq? with
    | none => m
    | some _ =>
        let (_, gic') := m.gic.acknowledge
        let src := svcSource m.sys.pstate
        let m' := { m with gic := gic' }
        takeException m' .irq src

def injectIrq (m : MachineState) (irq : Nat) : MachineState :=
  deliverPendingIrq { m with gic := m.gic.raiseIrq irq }

/-- Advance the generic timer by one tick and deliver its PPI (IRQ 30) if due. -/
def tickAndService (m : MachineState) (delta : UInt64 := 1) : MachineState :=
  let timer' := m.timer.advance delta
  let gic' := if timer'.pendingIrq then m.gic.raiseIrq 30 else m.gic
  deliverPendingIrq { m with timer := timer', gic := gic' }

/-- Execute one instruction in the machine+system-register state. SVC enters EL1,
    ERET returns, and timer/GIC interrupts are serviced after the instruction. -/
def stepSystem (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  let advance := fun m' => tickAndService m' 1
  match step m.cpu with
  | .running s => .running (advance { m with cpu := s })
  | .halted c => .halted c
  | .fault r => .fault r
  | .eret s => .running (advance (eret { m with cpu := s }))
  | .sysRead _ _ _ => .fault "MRS requires the extended system step"
  | .sysWrite _ _ _ => .fault "MSR requires the extended system step"
  | .svc s imm =>
      let m' := { m with cpu := s }
      if takeSvc then
        .running (advance (takeException m' .synchronous (svcSource m'.sys.pstate) (esrForSvc imm)))
      else
        .svc m' imm
  | .hvc s imm =>
      let m' := { m with cpu := s }
      .running (advance (hvcException m' imm))
  | .smc s imm =>
      let m' := { m with cpu := s }
      .running (advance (smcException m' imm))

/-- Run the system-level interpreter for a bounded number of steps. -/
def runSystem? (m : MachineState) (fuel : Nat := 100000) : SystemOutcome :=
  match fuel with
  | 0 => .fault "out of fuel"
  | n + 1 =>
      match stepSystem m with
      | .running m' => runSystem? m' n
      | other => other

end Arm64
