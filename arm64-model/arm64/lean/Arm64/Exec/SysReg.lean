-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.MemoryAccess

namespace Arm64

/-- Write TTBR0_EL1 and invalidate the stage-1 TLB. -/
def writeTtbr0El1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with ttbr0El1 := v }, tlb := m.tlb.invalidateAll }

def writeTtbr1El1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with ttbr1El1 := v }, tlb := m.tlb.invalidateAll }

/-- Write SCTLR_EL1; changing M or control bits invalidates the TLB. -/
def writeSctlrEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with sctlrEl1 := v }, tlb := m.tlb.invalidateAll }

def writeTcrEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with tcrEl1 := v }, tlb := m.tlb.invalidateAll }

def writeMairEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with mairEl1 := v } }

def writeVbarEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with vbarEl1 := v } }

def writeElrEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with elrEl1 := v } }

def writeFarEl1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with farEl1 := v } }

/-- Explicit `TLBI ASIDE1`-style ASID invalidation. -/
def tlbiAside1 (m : MachineState) (asid : UInt64) : MachineState :=
  { m with tlb := m.tlb.invalidateAsid asid }

/-- Explicit `TLBI VMALLE1`-style invalidation. -/
def tlbiVmalle1 (m : MachineState) : MachineState :=
  { m with tlb := m.tlb.invalidateAll }

/-- Explicit `TLBI VAE1`-style single-page invalidation. -/
def tlbiVae1 (m : MachineState) (va : UInt64) : MachineState :=
  { m with tlb := m.tlb.invalidatePage va }

theorem ttbr0_write_invalidates_tlb (m : MachineState) (v : UInt64) :
    (writeTtbr0El1 m v).tlb.entries = [] := by rfl

theorem vbar_write_preserves_tlb (m : MachineState) (v : UInt64) :
    (writeVbarEl1 m v).tlb = m.tlb := by rfl

end Arm64
