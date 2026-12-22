-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MTE_STORE_ONLY: SCTLR_ELx.TCSO/TCSO0 store-only tag checking.
    Loads are tag unchecked when enabled, stores continue to fault or
    asynchronously accumulate TFSR status, and host-EL0/EL1/EL2/EL3
    selection follows StoreOnlyTagCheckingEnabled. -/

theorem mte_store_only_control_bits :
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1
      (sctlrTcsoBit ||| sctlrTcso0Bit)) .sctlrEl1 =
      (sctlrTcsoBit ||| sctlrTcso0Bit) ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl2
      (sctlrTcsoBit ||| sctlrTcso0Bit)) .sctlrEl2 =
      (sctlrTcsoBit ||| sctlrTcso0Bit) ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl3
      (sctlrTcsoBit ||| sctlrTcso0Bit)) .sctlrEl3 =
      (sctlrTcsoBit ||| sctlrTcso0Bit) ∧
    sctlrTcso0Bit = ((1 : UInt64) <<< 58) ∧
    sctlrTcsoBit = ((1 : UInt64) <<< 59) := by
  decide +kernel

abbrev mteStoreCtrlSys (el : ExceptionLevel) (hcr s1 s2 s3 : UInt64) :
    MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, sctlrEl1 := s1,
             sctlrEl2 := s2, sctlrEl3 := s3 } }

theorem mte_store_only_enable_matrix :
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el0 0 sctlrTcso0Bit 0 0) = true ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el0 0 sctlrTcsoBit 0 0) = false ∧
    mteStoreOnlyEnabledAt
      (mteStoreCtrlSys .el0 (hcrE2hBit ||| hcrTgeBit) 0 sctlrTcso0Bit 0) =
      true ∧
    mteStoreOnlyEnabledAt
      (mteStoreCtrlSys .el0 (hcrE2hBit ||| hcrTgeBit) sctlrTcso0Bit 0 0) =
      false ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el1 0 sctlrTcsoBit 0 0) = true ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el1 0 sctlrTcso0Bit 0 0) = false ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el2 0 0 sctlrTcsoBit 0) = true ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el2 0 0 sctlrTcso0Bit 0) = false ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el3 0 0 0 sctlrTcsoBit) = true ∧
    mteStoreOnlyEnabledAt (mteStoreCtrlSys .el3 0 0 0 sctlrTcso0Bit) = false := by
  decide +kernel

abbrev mteStoreProg (el : ExceptionLevel) (isWrite : Bool)
    (sctlr1 sctlr2 : UInt64) (scr hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (if isWrite then .str64 (x 0) (x 1) 0
                 else .ldr64 (x 0) (x 1) 0))
             regs := ((RegFile.zero.set (x 1) 0x0500000000001000).set
               (x 0) 0x99)
             mtetags := fun _ => 4 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000,
             scrEl3 := scr, hcrEl2 := hcr,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2 } }

def mteStoreRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem mte_store_only_sync_checks :
    let mLoad := mteStoreProg .el1 false
      (sctlrAtaBit ||| sctlrTcfSyncMode ||| sctlrTcsoBit) 0
      scrAtaBit hcrAtaBit
    let mStore := mteStoreProg .el1 true
      (sctlrAtaBit ||| sctlrTcfSyncMode ||| sctlrTcsoBit) 0
      scrAtaBit hcrAtaBit
    let mLoadOff := mteStoreProg .el1 false
      (sctlrAtaBit ||| sctlrTcfSyncMode) 0 scrAtaBit hcrAtaBit
    let rLoad := mteStoreRun mLoad
    let rStore := mteStoreRun mStore
    let rLoadOff := mteStoreRun mLoadOff
    rLoad.sys.esrEl1 = 0 ∧ rLoad.cpu.pc = 0x2004 ∧
    rLoad.cpu.getReg (x 0) = 0 ∧ rLoad.sys.mte.tfsrEl1 = 0 ∧
    rStore.sys.esrEl1 = esrForTagCheckFault true ∧
    rStore.sys.farEl1 = 0x0500000000001000 ∧
    rStore.cpu.pc = 0x400000 ∧
    rLoadOff.sys.esrEl1 = esrForTagCheckFault false ∧
    rLoadOff.cpu.pc = 0x400000 := by
  native_decide

theorem mte_store_only_async_and_el0 :
    let mLoad := mteStoreProg .el1 false
      (sctlrAtaBit ||| sctlrTcfAsyncMode ||| sctlrTcsoBit) 0
      scrAtaBit hcrAtaBit
    let mStore := mteStoreProg .el1 true
      (sctlrAtaBit ||| sctlrTcfAsyncMode ||| sctlrTcsoBit) 0
      scrAtaBit hcrAtaBit
    let mEl0Load := mteStoreProg .el0 false
      (sctlrAta0Bit ||| sctlrTcf0SyncMode ||| sctlrTcso0Bit) 0
      scrAtaBit hcrAtaBit
    let mEl0Store := mteStoreProg .el0 true
      (sctlrAta0Bit ||| sctlrTcf0SyncMode ||| sctlrTcso0Bit) 0
      scrAtaBit hcrAtaBit
    let mHostLoad := mteStoreProg .el0 false 0
      (sctlrAta0Bit ||| sctlrTcf0SyncMode ||| sctlrTcso0Bit)
      scrAtaBit (hcrAtaBit ||| hcrE2hBit ||| hcrTgeBit)
    let mHostNoTcso := mteStoreProg .el0 false
      (sctlrAta0Bit ||| sctlrTcf0SyncMode ||| sctlrTcso0Bit)
      (sctlrAta0Bit ||| sctlrTcf0SyncMode)
      scrAtaBit (hcrAtaBit ||| hcrE2hBit ||| hcrTgeBit)
    let rLoad := mteStoreRun mLoad
    let rStore := mteStoreRun mStore
    let rEl0Load := mteStoreRun mEl0Load
    let rEl0Store := mteStoreRun mEl0Store
    let rHostLoad := mteStoreRun mHostLoad
    let rHostNo := mteStoreRun mHostNoTcso
    rLoad.sys.mte.tfsrEl1 = 0 ∧ rLoad.cpu.pc = 0x2004 ∧
    rLoad.sys.esrEl1 = 0 ∧
    rStore.sys.mte.tfsrEl1 = 1 ∧ rStore.cpu.pc = 0x2004 ∧
    rStore.sys.esrEl1 = 0 ∧
    rEl0Load.sys.esrEl1 = 0 ∧ rEl0Load.cpu.pc = 0x2004 ∧
    rEl0Load.sys.mte.tfsrEl0 = 0 ∧
    rEl0Store.sys.esrEl1 = esrForTagCheckFault true ∧
    rEl0Store.cpu.pc = 0x400400 ∧
    rHostLoad.sys.esrEl1 = 0 ∧ rHostLoad.cpu.pc = 0x2004 ∧
    rHostNo.sys.currentEl = .el2 ∧
    rHostNo.sys.esrEl2 = esrForTagCheckFault false ∧
    rHostNo.cpu.pc = 0x400400 := by
  native_decide
