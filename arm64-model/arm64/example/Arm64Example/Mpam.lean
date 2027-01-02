-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MPAM v1.0 subset: MPAMIDR_EL1, MPAMHCR_EL2, MPAM0/1_EL1, MPAM2_EL2,
    MPAM3_EL3, MPAMSM_EL1, MPAMVPMV_EL2 and MPAMVPM0_EL2 encodings,
    ID_AA64PFR0_EL1.MPAM reporting, field masks, MPAMEN aliasing, reset
    TRAPLOWER trapping and MPAM2/MPAMHCR fine-grained EL1 traps. -/

theorem mpam_register_encodings :
    SysRegId.code .mpamidrEl1 = 0xD538A480 ∧
    SysRegId.code .mpam0El1 = 0xD538A520 ∧
    SysRegId.code .mpam1El1 = 0xD538A500 ∧
    SysRegId.code .mpamSmEl1 = 0xD538A560 ∧
    SysRegId.code .mpam2El2 = 0xD53CA500 ∧
    SysRegId.code .mpam3El3 = 0xD53EA500 ∧
    SysRegId.code .mpamHcrEl2 = 0xD53CA400 ∧
    SysRegId.code (.mpamVpm 0) = 0xD53CA600 ∧
    SysRegId.code .mpamVpmvEl2 = 0xD53CA420 ∧
    encode (.mrs (x 0) .mpamidrEl1) = 0xD538A480 ∧
    encode (.mrs (x 0) .mpam3El3) = 0xD53EA500 ∧
    encode (.msr .mpam3El3 (x 1)) = 0xD51EA501 ∧
    decode? 0xD538A480 = some (.mrs (x 0) .mpamidrEl1) ∧
    decode? 0xD538A520 = some (.mrs (x 0) .mpam0El1) ∧
    decode? 0xD538A500 = some (.mrs (x 0) .mpam1El1) ∧
    decode? 0xD538A560 = some (.mrs (x 0) .mpamSmEl1) ∧
    decode? 0xD53CA500 = some (.mrs (x 0) .mpam2El2) ∧
    decode? 0xD53EA500 = some (.mrs (x 0) .mpam3El3) ∧
    decode? 0xD53CA400 = some (.mrs (x 0) .mpamHcrEl2) ∧
    decode? 0xD53CA600 = some (.mrs (x 0) (.mpamVpm 0)) ∧
    decode? 0xD53CA420 = some (.mrs (x 0) .mpamVpmvEl2) ∧
    decode? (encode (.msr .mpam3El3 (x 1))) =
      some (.msr .mpam3El3 (x 1)) := by
  decide +kernel

theorem mpam_id_profile :
    Chip.neoverseN2.idAa64Pfr0El1 = 0x0030210101111111 ∧
    ((Chip.neoverseN2.idAa64Pfr0El1 >>> 40) &&& 0xF) = 1 ∧
    ((Chip.cortexA53.idAa64Pfr0El1 >>> 40) &&& 0xF) = 0 ∧
    ((Chip.neoverseN2.idAa64Pfr0El1 >>> 44) &&& 0xF) = 2 ∧
    Chip.neoverseN2.hasFeature .mpam ∧
    !Chip.cortexA53.hasFeature .mpam ∧
    Chip.neoverseN2.readSysReg? .idAa64Pfr0El1 =
      some 0x0030210101111111 := by
  native_decide

theorem mpam_register_masks_and_aliases :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .mpam3El3 0x8000000012345678
    let m2 := writeSysReg m1 .mpam1El1 0x0000123456789ABC
    let m3 := writeSysReg m2 .mpam0El1 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m3 .mpam2El2 0xFFFFFFFFFFFFFFFF
    let m5 := writeSysReg m4 .mpamSmEl1 0xFFFFFFFFFFFFFFFF
    let m6 := writeSysReg m5 .mpamHcrEl2 0xFFFFFFFFFFFFFFFF
    let m7 := writeSysReg m6 .mpamVpmvEl2 0xFFFFFFFFFFFFFFFF
    let m8 := writeSysReg m7 (.mpamVpm 0) 0x123456789ABCDEF0
    let m9 := writeSysReg m8 .mpamidrEl1 0
    let mNoEn := writeSysReg m0 .mpam1El1 0x8000000000001111
    readSysReg m0 .mpam3El3 = 0x4000000000000000 ∧
    readSysReg (writeSysReg m0 .mpam3El3 0xFFFFFFFFFFFFFFFF) .mpam3El3 =
      0xC000FFFFFFFFFFFF ∧
    readSysReg m1 .mpam3El3 = 0x8000000012345678 ∧
    readSysReg m1 .mpam1El1 = 0x8000000000000000 ∧
    readSysReg m2 .mpam1El1 = 0x8000123456789ABC ∧
    readSysReg m3 .mpam0El1 = 0x0000FFFFFFFFFFFF ∧
    readSysReg m4 .mpam2El2 = 0x8007FFFFFFFFFFFF ∧
    readSysReg m5 .mpamSmEl1 = 0x0000FF00FFFF0000 ∧
    readSysReg m6 .mpamHcrEl2 = 0x80000103 ∧
    readSysReg m7 .mpamVpmvEl2 = 0xFFFFFFFF ∧
    readSysReg m8 (.mpamVpm 0) = 0x123456789ABCDEF0 ∧
    readSysReg m9 .mpamidrEl1 = 0x000000FF001EFFFF ∧
    readSysReg mNoEn .mpam1El1 = 0x0000000000001111 ∧
    readSysReg mNoEn .mpam2El2 = 0 ∧
    readSysReg m0 .mpamHcrEl2 = 0 := by
  native_decide

def mpamProgram (instr : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode instr)
  m.write32 0x2004 (encode .nop)

def mpamState (el : ExceptionLevel) (instr : Instr)
    (mpam3 : UInt64 := (1 : UInt64) <<< 62)
    (mpam2 : UInt64 := 0) (mpamHcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := mpamProgram instr }
    sys := { currentEl := el
             pstate := { el := el }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000
             fgt2 := { mpam3El3 := mpam3, mpam2El2 := mpam2,
                       mpamHcrEl2 := mpamHcr } } }

def mpamStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem mpam_traplower_and_access_rules :
    let trapEl3 := mpamStep (mpamState .el1 (.mrs (x 1) .mpamidrEl1))
    let el2TrapEl3 :=
      mpamStep (mpamState .el2 (.mrs (x 1) .mpamHcrEl2))
    let allowedEl1 :=
      mpamStep (mpamState .el1 (.mrs (x 1) .mpamidrEl1) 0)
    let trapMpam0 := mpamStep (mpamState .el1 (.mrs (x 1) .mpam0El1) 0
      mpam2TrapMpam0Bit)
    let trapMpam1 := mpamStep (mpamState .el1 (.mrs (x 1) .mpam1El1) 0
      mpam2TrapMpam1Bit)
    let trapIdr := mpamStep (mpamState .el1 (.mrs (x 1) .mpamidrEl1) 0
      0 mpamHcrTrapIdrBit)
    let trapSm := mpamStep (mpamState .el1 (.mrs (x 1) .mpamSmEl1) 0)
    let allowedSm := mpamStep (mpamState .el1 (.mrs (x 1) .mpamSmEl1) 0
      mpam2EnMpamSmBit)
    let undefEl0 := mpamStep (mpamState .el0 (.mrs (x 1) .mpam0El1) 0)
    let undefEl1Mpam2 :=
      mpamStep (mpamState .el1 (.mrs (x 1) .mpam2El2) 0)
    let undefEl2Mpam3 :=
      mpamStep (mpamState .el2 (.mrs (x 1) .mpam3El3) 0)
    let undefWriteIdr :=
      mpamStep (mpamState .el3 (.msr .mpamidrEl1 (x 0)) 0)
    trapEl3.sys.currentEl = .el3 ∧
    trapEl3.sys.esrEl3 = esrForSysRegTrap .mpamidrEl1 false (x 1) ∧
    el2TrapEl3.sys.currentEl = .el3 ∧
    el2TrapEl3.sys.esrEl3 = esrForSysRegTrap .mpamHcrEl2 false (x 1) ∧
    allowedEl1.sys.currentEl = .el1 ∧ allowedEl1.cpu.pc = 0x2004 ∧
    allowedEl1.cpu.getReg (x 1) = 0x000000FF001EFFFF ∧
    trapMpam0.sys.currentEl = .el2 ∧
    trapMpam0.sys.esrEl2 = esrForSysRegTrap .mpam0El1 false (x 1) ∧
    trapMpam1.sys.currentEl = .el2 ∧
    trapMpam1.sys.esrEl2 = esrForSysRegTrap .mpam1El1 false (x 1) ∧
    trapIdr.sys.currentEl = .el2 ∧
    trapIdr.sys.esrEl2 = esrForSysRegTrap .mpamidrEl1 false (x 1) ∧
    trapSm.sys.currentEl = .el2 ∧
    trapSm.sys.esrEl2 = esrForSysRegTrap .mpamSmEl1 false (x 1) ∧
    allowedSm.sys.currentEl = .el1 ∧ allowedSm.cpu.pc = 0x2004 ∧
    undefEl0.sys.currentEl = .el1 ∧
    undefEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefEl1Mpam2.sys.currentEl = .el1 ∧
    undefEl1Mpam2.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefEl2Mpam3.sys.currentEl = .el2 ∧
    undefEl2Mpam3.sys.esrEl2 = esrForUndefinedInstruction ∧
    undefWriteIdr.sys.currentEl = .el3 ∧
    undefWriteIdr.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide

def mpamExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .mpam3El3 (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 2) .mpam3El3))
  let m := m.write32 0x2008 (encode (.mrs (x 3) .mpam1El1))
  m.write32 0x200C (encode .nop)

def mpamExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := mpamExecMem,
             regs := (RegFile.zero.set (x 1) 0x8000000012345678) }
    sys := { currentEl := .el3, pstate := { el := .el3 } } }

def mpamExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => mpamExecSteps n m'
      | _ => m

theorem mpam_exec_msr_mrs_aliases :
    let r := mpamExecSteps 3 mpamExecState
    r.cpu.pc = 0x200C ∧
    r.cpu.getReg (x 2) = 0x8000000012345678 ∧
    r.cpu.getReg (x 3) = 0x8000000000000000 ∧
    (readSysReg r .mpam3El3 &&& mpam3TrapLowerBit) = 0 := by
  native_decide

/-! MPAM PE-side access labeling: PARTID/PMG selection, instruction/data
    fields, MPAMSM streaming labels, GSTAPP_PLK, PARTID space reporting,
    virtualization through MPAMVPMV/VPM0, and integration with execution. -/

def mpamLabelState (el : ExceptionLevel) (security : SecurityState := .secure) :
    MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el }
             security := security
             hcrEl2 := 0
             fgt2 := {} } }

def mpam3LabelValue : UInt64 := 0x8000443322221111
def mpam1LabelValue : UInt64 := 0x000056BC1234789A
def mpam0LabelValue : UInt64 := 0x00001B1A0B0B0A0A
def mpam2LabelValue : UInt64 := 0x00002B2A0D0D0C0C
def mpamSmLabelValue : UInt64 := 0x0000770033330000

theorem mpam_access_label_generation :
    let base3 := writeSysReg (mpamLabelState .el3) .mpam3El3 mpam3LabelValue
    let base1 := writeSysReg
      (writeSysReg (mpamLabelState .el1) .mpam3El3 mpam3LabelValue)
      .mpam1El1 mpam1LabelValue
    let base0 := writeSysReg
      (writeSysReg
        (writeSysReg (mpamLabelState .el0) .mpam3El3 mpam3LabelValue)
        .mpam0El1 mpam0LabelValue)
      .mpam1El1 mpam1LabelValue
    let base2 := writeSysReg
      (writeSysReg (mpamLabelState .el2) .mpam3El3 mpam3LabelValue)
      .mpam2El2 mpam2LabelValue
    let disabled := writeSysReg (mpamLabelState .el1) .mpam3El3 0
    let nsState := writeSysReg
      (writeSysReg (mpamLabelState .el1 .nonSecure) .mpam3El3 mpam3LabelValue)
      .mpam1El1 mpam1LabelValue
    let lock0 := writeSysReg
      (writeSysReg
        (writeSysReg
          (writeSysReg (mpamLabelState .el0) .mpam3El3 mpam3LabelValue)
          .mpam0El1 mpam0LabelValue)
        .mpam1El1 mpam1LabelValue)
      .mpamHcrEl2 mpamHcrGstappPlkBit
    let lock0Tge := { lock0 with sys := { lock0.sys with hcrEl2 := hcrTgeBit } }
    let smState := writeSysReg
      (writeSysReg (mpamLabelState .el1) .mpam3El3 mpam3LabelValue)
      .mpamSmEl1 mpamSmLabelValue
    let vBase :=
      let m := writeSysReg (mpamLabelState .el1 .nonSecure) .mpam3El3 mpam3LabelValue
      let m := writeSysReg m .mpam1El1 0x0000995566660002
      let m := writeSysReg m .mpamHcrEl2 mpamHcrEl1VpmenBit
      let m := writeSysReg m .mpamVpmvEl2 0x5F
      let m := writeSysReg m (.mpamVpm 0) 0x0008000700060005
      writeSysReg m (.mpamVpm 1) 0x0000000700000000
    let vDefault :=
      let m := writeSysReg (mpamLabelState .el1 .nonSecure) .mpam3El3 mpam3LabelValue
      let m := writeSysReg m .mpam1El1 0x0000995566660002
      let m := writeSysReg m .mpamHcrEl2 mpamHcrEl1VpmenBit
      let m := writeSysReg m .mpamVpmvEl2 0x1
      writeSysReg m (.mpamVpm 0) 0x0008000700060005
    let vNone :=
      let m := writeSysReg (mpamLabelState .el1 .nonSecure) .mpam3El3 mpam3LabelValue
      let m := writeSysReg m .mpam1El1 0x0000995566660002
      let m := writeSysReg m .mpamHcrEl2 mpamHcrEl1VpmenBit
      writeSysReg m .mpamVpmvEl2 0
    mpamDataLabel base3 = { partid := 0x2222, pmg := 0x44, space := .secure } ∧
    mpamInstructionLabel base3 = { partid := 0x1111, pmg := 0x33, space := .secure } ∧
    mpamDataLabel base1 = { partid := 0x1234, pmg := 0x56, space := .secure } ∧
    mpamInstructionLabel base1 = { partid := 0x789A, pmg := 0xBC, space := .secure } ∧
    mpamDataLabel base0 = { partid := 0x0B0B, pmg := 0x1B, space := .secure } ∧
    mpamInstructionLabel base0 = { partid := 0x0A0A, pmg := 0x1A, space := .secure } ∧
    mpamDataLabel base2 = { partid := 0x0D0D, pmg := 0x2B, space := .secure } ∧
    mpamInstructionLabel base2 = { partid := 0x0C0C, pmg := 0x2A, space := .secure } ∧
    mpamDataLabel disabled = { partid := 0, pmg := 0, space := .secure } ∧
    mpamDataLabel nsState = { partid := 0x1234, pmg := 0x56, space := .nonSecure } ∧
    mpamDataLabel lock0 = { partid := 0x1234, pmg := 0x56, space := .secure } ∧
    mpamDataLabel lock0Tge = { partid := 0x0B0B, pmg := 0x1B, space := .secure } ∧
    mpamStreamingLabel smState = { partid := 0x3333, pmg := 0x77, space := .secure } ∧
    mpamDataLabel smState = { partid := 0, pmg := 0, space := .secure } ∧
    mpamDataLabel vBase = { partid := 0x0007, pmg := 0x99, space := .nonSecure } ∧
    mpamInstructionLabel vBase = { partid := 0x0007, pmg := 0x55, space := .nonSecure } ∧
    mpamDataLabel vDefault = { partid := 0x0005, pmg := 0x99, space := .nonSecure } ∧
    mpamDataLabel vNone = { partid := 0, pmg := 0, space := .nonSecure } := by
  native_decide

def mpamStepMem : Memory :=
  (Memory.zero.write32 0x2000 (encode (.str64 (x 1) (x 0) 0))).write32 0x2004
    (encode .nop)

def mpamStepState : MachineState :=
  let m := writeSysReg (mpamLabelState .el1) .mpam3El3 mpam3LabelValue
  let m := writeSysReg m .mpam1El1 mpam1LabelValue
  { m with cpu := { pc := 0x2000, mem := mpamStepMem,
                    regs := RegFile.set
                      (RegFile.set RegFile.zero (x 0) 0x3000) (x 1)
                      0x1122334455667788 } }

def mpamStepNorm (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem mpam_execution_records_access_labels :
    let r := mpamStepNorm mpamStepState
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0x1122334455667788 ∧
    r.mpamLastInstr = { partid := 0x789A, pmg := 0xBC, space := .secure } ∧
    r.mpamLastData = { partid := 0x1234, pmg := 0x56, space := .secure } := by
  native_decide
