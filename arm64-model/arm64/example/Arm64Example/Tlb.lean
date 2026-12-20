-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def tlbMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  mem.write64 0x8000 0xCAFEBABE

def tlbStart : MachineState :=
  { cpu := { pc := 0x1234, mem := tlbMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl1 := 0x400000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def tlbAfterLoad : MachineState :=
  match mmuLoad64Cached tlbStart 0x1234 with
  | .ok _ m => m
  | .fault _ _ => {}

def tlbReadVal (m : MachineState) : UInt64 :=
  match mmuLoad64Cached m 0x1000 with
  | .ok v _ => v
  | .fault _ _ => 0

theorem tlb_caches_translation :
    tlbAfterLoad.tlb.entries.length = 1 ∧
    tlbAfterLoad.cpu.pc = 0x1234 ∧
    tlbAfterLoad.cpu.mem.read64 0x8000 = 0xCAFEBABE := by
  decide

theorem tlb_hit_still_reads_correctly :
    tlbReadVal tlbAfterLoad = 0xCAFEBABE := by decide

def tlbWriteReadValue : UInt64 :=
  let m :=
    match mmuStore64Cached tlbStart 0x1000 0x1122334455667788 with
    | .ok _ m => m
    | .fault _ _ => {}
  match mmuLoad64Cached m 0x1000 with
  | .ok v _ => v
  | .fault _ _ => 0

theorem tlb_cached_write_then_read :
    tlbWriteReadValue = 0x1122334455667788 := by decide

