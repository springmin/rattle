-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.Mmu
import Arm64.State.System

namespace Arm64

/-- Minimal EL2 virtualization state: HCR/VTCR/VTTBR, EL2 exception regs and guest flag. -/
structure El2State where
  hcrEl2 : UInt64 := 0
  vttbrEl2 : UInt64 := 0
  vncrEl2 : UInt64 := 0
  vtcrEl2 : UInt64 := 0
  vbarEl2 : UInt64 := 0
  elrEl2 : UInt64 := 0
  spsrEl2 : PState := {}
  esrEl2 : UInt32 := 0
  farEl2 : UInt64 := 0
  spEl2 : UInt64 := 0
  inGuest : Bool := false
deriving DecidableEq, Repr, Inhabited

def el2ToSysRegs (e : El2State) (sys : SystemRegs) : SystemRegs :=
  { sys with
      hcrEl2 := e.hcrEl2, vttbrEl2 := e.vttbrEl2, vncrEl2 := e.vncrEl2, vtcrEl2 := e.vtcrEl2,
      vbarEl2 := e.vbarEl2, elrEl2 := e.elrEl2, spsrEl2 := e.spsrEl2,
      esrEl2 := e.esrEl2, farEl2 := e.farEl2, spEl2 := e.spEl2 }

def sysRegsToEl2 (sys : SystemRegs) (e : El2State) : El2State :=
  { e with
      hcrEl2 := sys.hcrEl2, vttbrEl2 := sys.vttbrEl2, vncrEl2 := sys.vncrEl2, vtcrEl2 := sys.vtcrEl2,
      vbarEl2 := sys.vbarEl2, elrEl2 := sys.elrEl2, spsrEl2 := sys.spsrEl2,
      esrEl2 := sys.esrEl2, farEl2 := sys.farEl2, spEl2 := sys.spEl2 }

def el2VmEnabled (hcr : UInt64) : Bool := (hcr &&& 1) != 0

def hcrViBit : UInt64 := (1 : UInt64) <<< 7
def hcrVfBit : UInt64 := (1 : UInt64) <<< 6
def hcrVseBit : UInt64 := (1 : UInt64) <<< 8

def El2State.forceVirtualIrq (e : El2State) : El2State :=
  { e with hcrEl2 := e.hcrEl2 ||| hcrViBit }

def El2State.forceVirtualFiq (e : El2State) : El2State :=
  { e with hcrEl2 := e.hcrEl2 ||| hcrVfBit }

def El2State.hasForcedVirtualIrq (e : El2State) : Bool :=
  (e.hcrEl2 &&& hcrViBit) != 0

def El2State.hasForcedVirtualFiq (e : El2State) : Bool :=
  (e.hcrEl2 &&& hcrVfBit) != 0

def El2State.forceVirtualSerror (e : El2State) : El2State :=
  { e with hcrEl2 := e.hcrEl2 ||| hcrVseBit }

def El2State.hasForcedVirtualSerror (e : El2State) : Bool :=
  (e.hcrEl2 &&& hcrVseBit) != 0

/-- Set up the guest resume state in ELR_EL2/SPSR_EL2. -/
def configureGuestEntry (el2 : El2State) (guestPc : UInt64) (guestPstate : PState) : El2State :=
  { el2 with elrEl2 := guestPc, spsrEl2 := guestPstate }

/-- Perform the EL2 -> guest transition (ERET from EL2) when HCR_EL2.VM is set. -/
def eretFromEl2 (m : MachineState) (el2 : El2State) : MachineState × El2State :=
  if !el2VmEnabled el2.hcrEl2 then (m, el2)
  else
    let spsr := el2.spsrEl2
    let pstate := PState.ofFlags spsr.toFlags spsr
    let cpu := { m.cpu with pc := el2.elrEl2, flags := pstate.toFlags }
    let sys := el2ToSysRegs el2 { m.sys with currentEl := spsr.el, pstate := pstate }
    ({ m with cpu := cpu, sys := sys }, { el2 with inGuest := true })

/-- Enter the guest world at `guestPc` with `guestPstate`. -/
def enterGuest (m : MachineState) (el2 : El2State) (guestPc : UInt64)
    (guestPstate : PState) : MachineState × El2State :=
  eretFromEl2 m (configureGuestEntry el2 guestPc guestPstate)

/-- Trap from a guest (or host) to EL2 using the given vector group and exception class. -/
def trapToEl2With (m : MachineState) (el2 : El2State) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) :
    MachineState × El2State :=
  let saved := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState := { saved with d := true, a := true, i := true, f := true, el := .el2 }
  let el2' :=
    { el2 with
        inGuest := false
        elrEl2 := m.cpu.pc
        spsrEl2 := saved
        esrEl2 := esr
        farEl2 := far }
  let target := exceptionTarget el2.vbarEl2 kind source
  let cpu := { m.cpu with pc := target }
  let sys := el2ToSysRegs el2' { m.sys with currentEl := .el2, pstate := pstate }
  ({ m with cpu := cpu, sys := sys }, el2')

/-- Take a synchronous exception from a guest into EL2's vector table. -/
def trapToEl2 (m : MachineState) (el2 : El2State) (esr : UInt32 := 0)
    (far : UInt64 := 0) : MachineState × El2State :=
  trapToEl2With m el2 .synchronous .lowerA64 esr far

/-- Take a virtual IRQ from a guest into EL2's lower-A64 IRQ vector. -/
def trapIrqToEl2 (m : MachineState) (el2 : El2State) : MachineState × El2State :=
  trapToEl2With m el2 .irq .lowerA64

/-- Stage-2 guest-physical to physical translation through VTTBR_EL2. -/
def translateGuestPhysical (el2 : El2State) (mem : Memory) (gpa : UInt64) : TranslationResult :=
  translate4k el2.vttbrEl2 mem gpa

theorem el2_disabled_stays_in_host :
    let (m, e) := enterGuest {} {} 0x1000 { el := .el0 }
    m.sys.currentEl = .el1 ∧ e.inGuest = false := by
  decide +kernel

theorem enter_guest_needs_vm :
    let e0 : El2State := { hcrEl2 := 1, vbarEl2 := 0x800000 }
    let (m, e) := enterGuest {} e0 0x2000 { el := .el0 }
    m.cpu.pc = 0x2000 ∧ m.sys.currentEl = .el0 ∧ e.inGuest = true ∧ e.elrEl2 = 0x2000 := by
  decide +kernel

theorem world_switch_roundtrip :
    let e0 : El2State := { hcrEl2 := 1, vbarEl2 := 0x800000 }
    let (m1, e1) := enterGuest { cpu := { pc := 0x800000 } } e0 0x2000 { el := .el0 }
    let (m2, e2) := trapIrqToEl2 m1 e1
    m2.sys.currentEl = .el2 ∧ m2.cpu.pc = 0x800480 ∧ e2.inGuest = false ∧
      e2.elrEl2 = 0x2000 := by
  decide +kernel

theorem trap_to_el2_vectors :
    let e0 : El2State := { hcrEl2 := 1, vbarEl2 := 0x800000 }
    let (m, e) := trapToEl2 { cpu := { pc := 0x2000 } } e0 0x1234 0x3000
    m.sys.currentEl = .el2 ∧ m.cpu.pc = 0x800400 ∧ e.elrEl2 = 0x2000 ∧
      e.esrEl2 = 0x1234 ∧ e.farEl2 = 0x3000 ∧ e.inGuest = false := by
  decide +kernel

def el2PageTableMemory : Memory :=
  let l0 : UInt64 := 0x1000
  let l1 : UInt64 := 0x2000
  let l2 : UInt64 := 0x3000
  let l3 : UInt64 := 0x4000
  let mem := Memory.zero.write64 l0 ((l1 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l1 ((l2 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l2 ((l3 &&& 0x0000FFFFFFFFF000) ||| 3)
  mem.write64 (l3 + 8) ((0xA000 : UInt64) ||| 0x400 ||| 3)

theorem stage2_identity_example :
    translateGuestPhysical { vttbrEl2 := 0x1000 } el2PageTableMemory 0x1000 =
      .ok 0xA000 0x403 := by
  decide +kernel

end Arm64
