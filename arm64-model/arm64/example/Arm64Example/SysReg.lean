-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def sysregTlbMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x8000 0x1111
  mem.write64 0xA000 0x2222

def sysregState : MachineState :=
  { cpu := { pc := 0x1234, mem := sysregTlbMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl1 := 0x400000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def sysregAfterLoad : MachineState :=
  match mmuLoad64Cached sysregState 0x1234 with
  | .ok _ m => m
  | .fault _ _ => {}

def sysregLoadValue (m : MachineState) : UInt64 :=
  match mmuLoad64Cached m 0x1000 with
  | .ok v _ => v
  | .fault _ _ => 0

theorem tlb_caches_initial_mapping :
    sysregAfterLoad.tlb.entries.length = 1 ∧
    sysregLoadValue sysregAfterLoad = 0x1111 := by
  decide

theorem ttbr_write_invalidates_and_remaps :
    let m1 := sysregAfterLoad
    -- Change leaf descriptor to map VA 0x1000 -> PA 0xA000 and invalidate via TTBR0 write.
    let mem' := m1.cpu.mem.write64 0x4008 0xA403
    let m2 := writeTtbr0El1 { m1 with cpu := { m1.cpu with mem := mem' } } 0x1000
    m2.tlb.entries.length = 0 ∧ sysregLoadValue m2 = 0x2222 := by
  decide

theorem mmu_on_write_invalidates :
    (writeSctlrEl1 sysregAfterLoad 0).tlb.entries = [] := by
  decide

theorem tlbi_single_page :
    (tlbiVae1 sysregAfterLoad 0x1000).tlb.entries = [] := by
  decide

theorem vbar_keeps_tlb :
    (writeVbarEl1 sysregAfterLoad 0x500000).tlb.entries.length = 1 := by
  decide

