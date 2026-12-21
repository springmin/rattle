-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Shared CLONE_VM address-space identity, VM state synchronization and execve unsharing. -/

def cloneVmParentProc : Process :=
  { machine := { cpu := { mem := Memory.zero.write32 0x1000 0x1111 } },
    brkCurrent := 0x10000000, mmapNext := 0x20000000 }

def cloneVmTableSetup : ProcessTable × UInt64 :=
  let (t1, parent) := ({} : ProcessTable).spawn cloneVmParentProc
  (t1, parent)

def cloneVmShareCheck : Bool :=
  let (t1, parent) := cloneVmTableSetup
  let (t2, child) := t1.applySyscall parent (.clone (cloneVm ||| 17) 0x7FFF_E000 0 0 0)
  child != parent &&
  (t2.find? parent).map (fun p => p.vmId) == some (parent : UInt64) &&
  (t2.find? child).map (fun c => c.vmId) == some (parent : UInt64) &&
  (t2.find? child).map (fun c => c.parentPid) == some (parent : UInt64)

theorem clone_vm_process_shares_vm_id :
    cloneVmShareCheck = true := by
  native_decide

def cloneVmPrivateForkCheck : Bool :=
  let (t1, parent) := cloneVmTableSetup
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      (t2.find? parent).map (fun p => p.vmId) == some (parent : UInt64) &&
      (t2.find? child).map (fun c => c.vmId) == some child &&
      (t2.find? child).map (fun c => c.vmId != parent) == some true

theorem fork_process_has_private_vm_id :
    cloneVmPrivateForkCheck = true := by
  native_decide

def cloneVmSyncCheck : Bool :=
  let (t1, parent) := cloneVmTableSetup
  let (t2, child) := t1.applySyscall parent (.clone (cloneVm ||| 17) 0x7FFF_E000 0 0 0)
  match t2.find? child with
  | none => false
  | some c =>
      let cw : Process :=
        { c with
          brkCurrent := 0x12340000,
          mmapNext := 0x23450000,
          machine := { c.machine with
            cpu := { c.machine.cpu with
              mem := Memory.zero.write32 0x1000 0x2222 } } }
      let entries' := t2.entries.map (fun e => if e.1 == child then (e.1, cw) else e)
      let t3 := { t2 with entries := entries' }
      let t4 := t3.syncVmFrom child
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read32 0x1000) == some (0x2222 : UInt32) &&
      (t4.find? parent).map (fun p => p.brkCurrent) == some (0x12340000 : UInt64) &&
      (t4.find? parent).map (fun p => p.mmapNext) == some (0x23450000 : UInt64) &&
      (t4.find? child).map (fun x => x.machine.cpu.mem.read32 0x1000) == some (0x2222 : UInt32)

theorem clone_vm_sync_propagates_shared_memory :
    cloneVmSyncCheck = true := by
  native_decide

def cloneVmPrivateSyncCheck : Bool :=
  let (t1, parent) := cloneVmTableSetup
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      match t2.find? child with
      | none => false
      | some c =>
          let cw : Process :=
            { c with
              machine := { c.machine with
                cpu := { c.machine.cpu with
                  mem := Memory.zero.write32 0x1000 0x3333 } } }
          let entries' := t2.entries.map (fun e => if e.1 == child then (e.1, cw) else e)
          let t3 := { t2 with entries := entries' }
          let t4 := t3.syncVmFrom child
          (t4.find? parent).map (fun p => p.machine.cpu.mem.read32 0x1000) == some (0x1111 : UInt32)

theorem private_vm_sync_does_not_touch_peer :
    cloneVmPrivateSyncCheck = true := by
  native_decide

def cloneVmExecveImage : Arm64User.Elf.Image :=
  { entry := 0x400000, sp := 0x7FFF_F000,
    mem := Memory.zero.write32 0x400000 (encode (.movz (x 0) 1 0)) }

def cloneVmExecveUnshareCheck : Bool :=
  let (t1, parent) := cloneVmTableSetup
  let (t2, child) := t1.applySyscall parent (.clone (cloneVm ||| 17) 0x7FFF_E000 0 0 0)
  match t2.execve child cloneVmExecveImage ["x"] [] with
  | none => false
  | some t3 =>
      (t3.find? child).map (fun c => c.vmId) == some (0 : UInt64) &&
      (t3.find? parent).map (fun p => p.vmId) == some (parent : UInt64) &&
      (t3.find? child).map (fun c => c.machine.cpu.pc) == some (0x400000 : UInt64) &&
      (t3.find? parent).map (fun p => p.machine.cpu.mem.read32 0x400000) == some (0 : UInt32)

theorem execve_unshares_clone_vm_process :
    cloneVmExecveUnshareCheck = true := by
  native_decide
