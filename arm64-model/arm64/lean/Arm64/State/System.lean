-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State
import Arm64.State.Timer
import Arm64.State.Gic
import Arm64.State.Tlb

namespace Arm64

/-- AArch64 exception levels, from user EL0 up to secure EL3. -/
inductive ExceptionLevel where
  | el0 | el1 | el2 | el3
deriving DecidableEq, Repr, Inhabited

/-- The four architected asynchronous/synchronous exception classes. -/
inductive ExceptionKind where
  | synchronous | irq | fiq | serror
deriving DecidableEq, Repr, Inhabited

/-- Which of the four vector-table groups an exception uses. -/
inductive ExceptionSource where
  | currentSP0 | currentSPx | lowerA64 | lowerA32
deriving DecidableEq, Repr, Inhabited

/-- AArch64 security states for EL0-EL2/EL3 routing. -/
inductive SecurityState where
  | secure | nonSecure | root
deriving DecidableEq, Repr, Inhabited

/-- PSTATE fields currently modelled for exception entry/return. -/
structure PState where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  d : Bool := false
  a : Bool := false
  i : Bool := false
  f : Bool := false
  el : ExceptionLevel := .el1
  spSel : Bool := false
deriving DecidableEq, Repr, Inhabited

def PState.ofFlags (f : Flags) (p : PState := {}) : PState :=
  { p with n := f.n, z := f.z, c := f.c, v := f.v }

def PState.toFlags (p : PState) : Flags :=
  { n := p.n, z := p.z, c := p.c, v := p.v }

/-- System registers needed by the initial EL1 exception/MMU model. -/
structure SystemRegs where
  currentEl : ExceptionLevel := .el1
  pstate : PState := {}
  spEl0 : UInt64 := 0
  spEl1 : UInt64 := 0
  spEl2 : UInt64 := 0
  spEl3 : UInt64 := 0
  cntvoffEl2 : UInt64 := 0
  cnthctlEl2 : UInt64 := 0
  sctlrEl2 : UInt64 := 0
  ttbr0El2 : UInt64 := 0
  tcrEl2 : UInt64 := 0
  mairEl2 : UInt64 := 0
  vpidrEl2 : UInt64 := 0
  ichHcrEl2 : UInt64 := 0
  ichVmcrEl2 : UInt64 := 0
  elrEl1 : UInt64 := 0
  spsrEl1 : PState := {}
  esrEl1 : UInt32 := 0
  farEl1 : UInt64 := 0
  vbarEl1 : UInt64 := 0
  sctlrEl1 : UInt64 := 0
  ttbr0El1 : UInt64 := 0
  ttbr1El1 : UInt64 := 0
  mairEl1 : UInt64 := 0
  tcrEl1 : UInt64 := 0
  hcrEl2 : UInt64 := 0
  vttbrEl2 : UInt64 := 0
  vtcrEl2 : UInt64 := 0
  vbarEl2 : UInt64 := 0
  elrEl2 : UInt64 := 0
  spsrEl2 : PState := {}
  esrEl2 : UInt32 := 0
  farEl2 : UInt64 := 0
  scrEl3 : UInt64 := 0
  vbarEl3 : UInt64 := 0
  elrEl3 : UInt64 := 0
  spsrEl3 : PState := {}
  esrEl3 : UInt32 := 0
  farEl3 : UInt64 := 0
  sctlrEl3 : UInt64 := 0
  ttbr0El3 : UInt64 := 0
  tcrEl3 : UInt64 := 0
  mairEl3 : UInt64 := 0
  security : SecurityState := .secure
  tpidrEl0 : UInt64 := 0
  tpidrEl1 : UInt64 := 0
  tpidrroEl0 : UInt64 := 0
  cntkctlEl1 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A processor core state paired with its EL1 system-register state and local devices. -/
structure MachineState where
  cpu : State := {}
  sys : SystemRegs := {}
  timer : GenericTimer := {}
  vtimer : GenericTimer := {}
  gic : GicState := {}
  tlb : TlbState := {}
deriving Inhabited

/-- SCR_EL3 routing bits modelled by the secure exception path. -/
def scrNsBit : UInt64 := 1
def scrIrqBit : UInt64 := 2
def scrFiqBit : UInt64 := 4
def scrEaBit : UInt64 := 8

def SystemRegs.lowerSecurity (sys : SystemRegs) : SecurityState :=
  if (sys.scrEl3 &&& scrNsBit) != 0 then .nonSecure else .secure

/-- Exceptions routed to EL3: all exceptions taken from EL3, plus lower-EL
    IRQ/FIQ/SError when the corresponding SCR_EL3 routing bit is set. -/
def exceptionTargetsEl3 (m : MachineState) (kind : ExceptionKind) : Bool :=
  m.sys.currentEl == .el3 ||
  match kind with
  | .irq => (m.sys.scrEl3 &&& scrIrqBit) != 0
  | .fiq => (m.sys.scrEl3 &&& scrFiqBit) != 0
  | .serror => (m.sys.scrEl3 &&& scrEaBit) != 0
  | .synchronous => false

/-- Vector tables are aligned to 2 KiB; hardware ignores the low 11 bits of VBAR. -/
def vectorBase (vbar : UInt64) : UInt64 := vbar &&& ~~~(0x7FF : UInt64)

def vectorOffset (kind : ExceptionKind) (source : ExceptionSource) : UInt64 :=
  let group :=
    match source with
    | .currentSP0 => (0x000 : UInt64)
    | .currentSPx => (0x200 : UInt64)
    | .lowerA64 => (0x400 : UInt64)
    | .lowerA32 => (0x600 : UInt64)
  let entry :=
    match kind with
    | .synchronous => (0x000 : UInt64)
    | .irq => (0x080 : UInt64)
    | .fiq => (0x100 : UInt64)
    | .serror => (0x180 : UInt64)
  group + entry

def exceptionTarget (vbar : UInt64) (kind : ExceptionKind) (source : ExceptionSource) : UInt64 :=
  vectorBase vbar + vectorOffset kind source

/-- Enter the selected target exception level, saving ELR/SPSR/ESR and masking DAIF. -/
def takeException (m : MachineState) (kind : ExceptionKind) (source : ExceptionSource)
    (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  if exceptionTargetsEl3 m kind then
    let pstate : PState :=
      { savedPstate with d := true, a := true, i := true, f := true, el := .el3 }
    let sys :=
      { m.sys with
          currentEl := .el3
          pstate := pstate
          elrEl3 := m.cpu.pc
          spsrEl3 := savedPstate
          esrEl3 := esr
          farEl3 := far
          security := .secure }
    let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl3 kind source }
    { m with cpu := cpu, sys := sys }
  else
    let pstate : PState :=
      { savedPstate with d := true, a := true, i := true, f := true, el := .el1 }
    let sys :=
      { m.sys with
          currentEl := .el1
          pstate := pstate
          elrEl1 := m.cpu.pc
          spsrEl1 := savedPstate
          esrEl1 := esr
          farEl1 := far }
    let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl1 kind source }
    { m with cpu := cpu, sys := sys }

/-- Take an exception directly into EL3, saving the EL3 bank and forcing Secure state. -/
def takeExceptionToEl3 (m : MachineState) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState :=
    { savedPstate with d := true, a := true, i := true, f := true, el := .el3 }
  let sys :=
    { m.sys with
        currentEl := .el3
        pstate := pstate
        elrEl3 := m.cpu.pc
        spsrEl3 := savedPstate
        esrEl3 := esr
        farEl3 := far
        security := .secure }
  let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl3 kind source }
  { m with cpu := cpu, sys := sys }

/-- Take an exception directly into EL2, saving the EL2 bank. -/
def takeExceptionToEl2 (m : MachineState) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState :=
    { savedPstate with d := true, a := true, i := true, f := true, el := .el2 }
  let sys :=
    { m.sys with
        currentEl := .el2
        pstate := pstate
        elrEl2 := m.cpu.pc
        spsrEl2 := savedPstate
        esrEl2 := esr
        farEl2 := far }
  let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl2 kind source }
  { m with cpu := cpu, sys := sys }

/-- Return from exception: restore PC, PSTATE/NZCV/EL from EL3/EL2/EL1 banked state. -/
def eret (m : MachineState) : MachineState :=
  if m.sys.currentEl == .el3 then
    let spsr := m.sys.spsrEl3
    let cpu := { m.cpu with pc := m.sys.elrEl3, flags := spsr.toFlags }
    let security :=
      if spsr.el == .el3 then .secure else m.sys.lowerSecurity
    let sys :=
      { m.sys with currentEl := spsr.el, pstate := spsr, security := security }
    { m with cpu := cpu, sys := sys }
  else if m.sys.currentEl == .el2 then
    let spsr := m.sys.spsrEl2
    let cpu := { m.cpu with pc := m.sys.elrEl2, flags := spsr.toFlags }
    let sys := { m.sys with currentEl := spsr.el, pstate := spsr }
    { m with cpu := cpu, sys := sys }
  else
    let spsr := m.sys.spsrEl1
    let cpu := { m.cpu with pc := m.sys.elrEl1, flags := spsr.toFlags }
    let sys := { m.sys with currentEl := spsr.el, pstate := spsr }
    { m with cpu := cpu, sys := sys }

/-- Source group used by an SVC from the current exception level. -/
def svcSource (p : PState) : ExceptionSource :=
  match p.el with
  | .el0 => .lowerA64
  | _ => if p.spSel then .currentSPx else .currentSP0

/-- ESR value for an AArch64 SVC exception: EC=0x15, IL=1, ISS=imm16. -/
def esrForSvc (imm : UInt32) : UInt32 :=
  (0x56000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- ESR value for an AArch64 HVC exception: EC=0x16, IL=1, ISS=imm16. -/
def esrForHvc (imm : UInt32) : UInt32 :=
  (0x5A000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- ESR value for an AArch64 SMC exception: EC=0x17, IL=1, ISS=imm16. -/
def esrForSmc (imm : UInt32) : UInt32 :=
  (0x5E000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- Whether a system register is only accessible from EL3. -/
def isEl3OnlySysReg : SysRegId → Bool
  | .scrEl3 | .vbarEl3 | .elrEl3 | .spsrEl3 | .esrEl3 | .farEl3
  | .sctlrEl3 | .ttbr0El3 | .tcrEl3 | .mairEl3 => true
  | _ => false

/-- Take the synchronous exception caused by an EL0 `SVC #imm16`. -/
def svcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  takeException m .synchronous (svcSource m.sys.pstate) (esrForSvc imm)

/-- Take the synchronous exception caused by `HVC #imm16`, entering EL2. -/
def hvcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  let source :=
    if m.sys.currentEl == .el2 then svcSource m.sys.pstate else .lowerA64
  takeExceptionToEl2 m .synchronous source (esrForHvc imm)

/-- Take the synchronous exception caused by `SMC #imm16`, entering EL3. -/
def smcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  let source :=
    if m.sys.currentEl == .el3 then svcSource m.sys.pstate else .lowerA64
  takeExceptionToEl3 m .synchronous source (esrForSmc imm)

theorem vector_offsets :
    vectorOffset .synchronous .lowerA64 = 0x400 ∧
    vectorOffset .irq .currentSPx = 0x280 ∧
    vectorOffset .fiq .currentSP0 = 0x100 ∧
    vectorOffset .serror .lowerA32 = 0x780 := by
  decide

theorem exception_enters_el1 (m : MachineState)
    (h : exceptionTargetsEl3 m .synchronous = false) :
    (takeException m .synchronous .lowerA64 0x54000000).sys.currentEl = .el1 := by
  simp [takeException, h]

theorem exception_saves_pc (m : MachineState)
    (h : exceptionTargetsEl3 m .synchronous = false) :
    (takeException m .synchronous .lowerA64).sys.elrEl1 = m.cpu.pc := by
  simp [takeException, h]

theorem exception_masks_daif (m : MachineState) :
    let r := takeException m .synchronous .lowerA64
    r.sys.pstate.d && r.sys.pstate.a && r.sys.pstate.i && r.sys.pstate.f := by
  unfold takeException
  split <;> rfl

theorem eret_restores_pc (m : MachineState) :
    (eret (takeException m .irq .lowerA64)).cpu.pc = m.cpu.pc := by
  by_cases h : exceptionTargetsEl3 m .irq
  · simp [eret, takeException, h]
  · simp [eret, takeException, h]

theorem eret_restores_el (m : MachineState) :
    (eret (takeException m .irq .lowerA64)).sys.currentEl = m.sys.pstate.el := by
  by_cases h : exceptionTargetsEl3 m .irq
  · simp [eret, takeException, h, PState.ofFlags]
  · simp [eret, takeException, h, PState.ofFlags]

end Arm64
