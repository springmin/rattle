-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MPAM MPAMVPM0_EL2..MPAMVPM7_EL2 virtual PARTID mapping registers:
    codes and encodings, MPAMIDR VPMR_MAX=7 / 32-bit MPAMVPMV valid mask,
    per-register storage, 32-entry virtual-to-physical PARTID mapping,
    EL0/EL1/EL2/EL3 access rules, NVx trap-to-EL2/EL3 and NV2 NVMem
    redirection offsets 0x938/0x940..0x978. -/

def mpamVpmCodes : List (UInt32 × UInt32) :=
  [ (0, 0xD53CA600), (1, 0xD53CA620), (2, 0xD53CA640),
    (3, 0xD53CA660), (4, 0xD53CA680), (5, 0xD53CA6A0),
    (6, 0xD53CA6C0), (7, 0xD53CA6E0) ]

theorem mpam_vpm_encodings_and_id :
    mpamVpmCodes.all (fun p =>
      decide (SysRegId.code (.mpamVpm p.1) = p.2) &&
      decide (encode (.mrs (x 0) (.mpamVpm p.1)) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) (.mpamVpm p.1)))) = true ∧
    mpamIdrValue = 0x000000FF001EFFFF ∧
    mpamVpmrMaxValue = 7 ∧
    mpamVpmvWritableMask = 0xFFFFFFFF ∧
    encode (.msr (.mpamVpm 3) (x 1)) = 0xD51CA661 ∧
    decode? 0xD51CA661 = some (.msr (.mpamVpm 3) (x 1)) ∧
    sysRegClass (.mpamVpm 0) = .el2 ∧
    sysRegClass (.mpamVpm 7) = .el2 := by
  decide +kernel

def mpamVpmPattern (n : UInt32) : UInt64 :=
  let base := n * 4
  let f (k : UInt32) : UInt64 := UInt64.ofNat (base + k + 1).toNat
  (f 3 <<< 48) ||| (f 2 <<< 32) ||| (f 1 <<< 16) ||| f 0

def mpamVpmStorageState : MachineState :=
  let rec go : Nat → MachineState → MachineState
    | 0, m => m
    | n + 1, m =>
        let idx := n.toUInt32
        go n (writeSysReg m (.mpamVpm idx) (mpamVpmPattern idx))
  go 8 ({} : MachineState)

theorem mpam_vpm_storage_and_mapping :
    let m := mpamVpmStorageState
    let v := writeSysReg m .mpamVpmvEl2 0xFFFFFFFF
    let case (n : UInt32) :=
      (mpamMapVpartid v (UInt64.ofNat (n * 4).toNat),
       mpamMapVpartid v (UInt64.ofNat (n * 4 + 3).toNat))
    readSysReg m (.mpamVpm 0) = mpamVpmPattern 0 ∧
    readSysReg m (.mpamVpm 1) = mpamVpmPattern 1 ∧
    readSysReg m (.mpamVpm 4) = mpamVpmPattern 4 ∧
    readSysReg m (.mpamVpm 7) = mpamVpmPattern 7 ∧
    readSysReg v .mpamVpmvEl2 = 0xFFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpamVpmvEl2
      0xFFFFFFFFFFFFFFFF) .mpamVpmvEl2 = 0xFFFFFFFF ∧
    mpamMapVpartid v 0 = (1, false) ∧
    mpamMapVpartid v 3 = (4, false) ∧
    mpamMapVpartid v 4 = (5, false) ∧
    mpamMapVpartid v 19 = (20, false) ∧
    mpamMapVpartid v 31 = (32, false) ∧
    mpamMapVpartid v 32 = (1, false) := by
  native_decide

def mpamVpmRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def mpamVpmSysState (el : ExceptionLevel) (hcr : UInt64 := 0) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr } }

-- Build memory with program words plus optional NVMem payload.
def mpamVpmMem (instr : Instr) (nvAddr : UInt64) (nvValue : UInt64) : Memory :=
  let m := (Memory.zero.write32 0x2000 (encode instr)).write32 0x2004 (encode .nop)
  if nvValue == 0 then m else m.write64 nvAddr nvValue

def mpamVpmRun (el : ExceptionLevel) (instr : Instr)
    (x1 : UInt64 := 0) (hcr : UInt64 := 0) (mpam3 : UInt64 := 0)
    (vncr : UInt64 := 0) (nvAddr : UInt64 := 0) (nvValue : UInt64 := 0) :
    MachineState :=
  let mem := mpamVpmMem instr nvAddr nvValue
  let m : MachineState :=
    { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 1) x1, mem := mem }
      sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
               hcrEl2 := hcr, vncrEl2 := vncr,
               vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
               fgt2 := { mpam3El3 := mpam3 } } }
  mpamVpmRunWord m

theorem mpam_vpm_access_and_nv2 :
    let rEl0 := mpamVpmRun .el0 (.mrs (x 0) (.mpamVpm 3))
    let rNoNv := mpamVpmRun .el1 (.mrs (x 0) (.mpamVpm 3))
    let rTrap2 := mpamVpmRun .el1 (.mrs (x 0) (.mpamVpm 3)) 0 hcrNvBit
    let rTrap3 := mpamVpmRun .el1 (.mrs (x 0) (.mpamVpm 3)) 0 hcrNvBit
      mpam3TrapLowerBit
    let rEl2 := mpamVpmRun .el2 (.mrs (x 0) (.mpamVpm 3))
    let rEl2Trap3 := mpamVpmRun .el2 (.mrs (x 0) (.mpamVpm 3)) 0 0
      mpam3TrapLowerBit
    let rNvRead := mpamVpmRun .el1 (.mrs (x 0) (.mpamVpm 3)) 0
      (hcrNvBit ||| hcrNv2Bit) 0 0x100000 0x100958 0x1122334455667788
    let rNvWrite := mpamVpmRun .el1 (.msr (.mpamVpm 5) (x 1))
      0x8877665544332211 (hcrNvBit ||| hcrNv2Bit) 0 0x100000 0 0
    rEl0.sys.currentEl = .el1 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rNoNv.sys.currentEl = .el1 ∧
    rNoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rTrap2.sys.currentEl = .el2 ∧
    rTrap2.sys.esrEl2 =
      esrForSysRegTrap (.mpamVpm 3) false (x 0) ∧
    rTrap3.sys.currentEl = .el3 ∧
    rTrap3.sys.esrEl3 =
      esrForSysRegTrap (.mpamVpm 3) false (x 0) ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x2004 ∧
    rEl2Trap3.sys.currentEl = .el3 ∧
    rEl2Trap3.sys.esrEl3 =
      esrForSysRegTrap (.mpamVpm 3) false (x 0) ∧
    rNvRead.sys.currentEl = .el1 ∧ rNvRead.cpu.pc = 0x2004 ∧
    rNvRead.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rNvWrite.sys.currentEl = .el1 ∧ rNvWrite.cpu.pc = 0x2004 ∧
    rNvWrite.cpu.mem.read64 0x100968 = 0x8877665544332211 ∧
    nv2RedirectOffset? (mpamVpmSysState .el1
      (hcr := hcrNvBit ||| hcrNv2Bit)) .mpamVpmvEl2 = some 0x938 ∧
    nv2RedirectOffset? (mpamVpmSysState .el1
      (hcr := hcrNvBit ||| hcrNv2Bit)) (.mpamVpm 0) = some 0x940 ∧
    nv2RedirectOffset? (mpamVpmSysState .el1
      (hcr := hcrNvBit ||| hcrNv2Bit)) (.mpamVpm 7) = some 0x978 := by
  native_decide
