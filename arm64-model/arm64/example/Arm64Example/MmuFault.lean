-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def mmuFaultMemory : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x8403
  let mem := mem.write64 0x9000 0x123456789ABCDEF0
  let mem := mem.write64 0x8000 0x1122334455667788
  mem.write32 0x400400 (encode .nop)

def mmuFaultState : MachineState :=
  { cpu := { pc := 0x1234, sp := 0x7FFF_F000, mem := mmuFaultMemory }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x400000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def loadValue (m : MachineState) (va : UInt64) : UInt64 :=
  match mmuLoad64 m va with
  | .ok value _ => value
  | .fault _ _ => 0

def loadFaultPc (m : MachineState) (va : UInt64) : UInt64 :=
  match mmuLoad64 m va with
  | .fault m' _ => m'.cpu.pc
  | .ok _ _ => 0

def loadFaultFar (m : MachineState) (va : UInt64) : UInt64 :=
  match mmuLoad64 m va with
  | .fault m' _ => m'.sys.farEl1
  | .ok _ _ => 0

def loadFaultElr (m : MachineState) (va : UInt64) : UInt64 :=
  match mmuLoad64 m va with
  | .fault m' _ => m'.sys.elrEl1
  | .ok _ _ => 0

def loadFaultEsr (m : MachineState) (va : UInt64) : UInt32 :=
  match mmuLoad64 m va with
  | .fault m' _ => m'.sys.esrEl1
  | .ok _ _ => 0

def loadFaultKind (m : MachineState) (va : UInt64) : Bool :=
  match mmuLoad64 m va with
  | .fault _ f => f == .invalidDescriptor
  | .ok _ _ => false

def storeReadBack (m : MachineState) (va value : UInt64) : UInt64 :=
  match mmuStore64 m va value with
  | .ok _ m' => m'.cpu.mem.read64 0x8000
  | .fault _ _ => 0

theorem mmu_load_uses_translation :
    loadValue mmuFaultState 0x1000 = 0x1122334455667788 := by decide

theorem mmu_fault_enters_vector :
    loadFaultPc mmuFaultState 0x9000 = 0x400200 ∧
    loadFaultFar mmuFaultState 0x9000 = 0x9000 ∧
    loadFaultElr mmuFaultState 0x9000 = 0x1234 ∧
    loadFaultEsr mmuFaultState 0x9000 = 0x90000004 ∧
    loadFaultKind mmuFaultState 0x9000 = true := by
  decide

theorem mmu_off_bypasses_translation :
    let m0 := { mmuFaultState with sys := { mmuFaultState.sys with sctlrEl1 := 0 } }
    loadValue m0 0x9000 = 0x123456789ABCDEF0 := by
  decide

theorem mmu_store_translated :
    storeReadBack mmuFaultState 0x1000 0xDEADBEEF = 0xDEADBEEF := by
  decide

#eval (match mmuLoad64 mmuFaultState 0x9000 with
  | .fault m f => (m.cpu.pc, f)
  | .ok v _ => (v, TranslationFault.accessFlag))
