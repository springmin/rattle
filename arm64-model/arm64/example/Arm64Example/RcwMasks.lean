-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_THE RCWMASK_EL1 and RCWSMASK_EL1: encodings, writable masks,
    EL0 undefined access, SCR_EL3.RCWMASKEn EL3 traps, FGT HFGRTR_EL2/
    HFGWTR_EL2 bit 56 trapping RCWMASK_EL1, FGT2 HFGRTR2_EL2/HFGWTR2_EL2
    bit 2 active-low trapping RCWSMASK_EL1, and trap priority. -/

def rcwState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (hfgrtr2 : UInt64 := 0) (hfgwtr2 : UInt64 := 0)
    (maskVal : UInt64 := 0) (smaskVal : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             hfgrtr2El2 := hfgrtr2, hfgwtr2El2 := hfgwtr2,
             fgt2 := { rcwSmaskEl1 := smaskVal },
             mte := { rcwMaskEl1 := maskVal },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def rcwRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem rcw_mask_encodings_storage_and_trap_bits :
    rcwMaskWritableMask = 0xFFEC00000003FFFE ∧
    rcwSmaskWritableMask = 0xFFFC00000003FFFE ∧
    encode (.mrs (x 0) .rcwMaskEl1) = 0xD538D0C0 ∧
    encode (.msr .rcwMaskEl1 (x 1)) = 0xD518D0C1 ∧
    encode (.mrs (x 0) .rcwSmaskEl1) = 0xD538D060 ∧
    encode (.msr .rcwSmaskEl1 (x 1)) = 0xD518D061 ∧
    decode? 0xD538D0C0 = some (.mrs (x 0) .rcwMaskEl1) ∧
    decode? 0xD538D060 = some (.mrs (x 0) .rcwSmaskEl1) ∧
    decode? 0xD518D0C1 = some (.msr .rcwMaskEl1 (x 1)) ∧
    decode? 0xD518D061 = some (.msr .rcwSmaskEl1 (x 1)) ∧
    sysRegClass .rcwMaskEl1 = .el1 ∧
    sysRegClass .rcwSmaskEl1 = .el1 ∧
    fgtReadBit? .rcwMaskEl1 = some 56 ∧
    fgtWriteBit? .rcwMaskEl1 = some 56 ∧
    fgt2ReadBit? .rcwSmaskEl1 = some 2 ∧
    fgt2WriteBit? .rcwSmaskEl1 = some 2 ∧
    fgtReadBit? .rcwSmaskEl1 = none ∧
    fgt2ReadBit? .rcwMaskEl1 = none ∧
    readSysReg ({} : MachineState) .rcwMaskEl1 = 0 ∧
    readSysReg ({} : MachineState) .rcwSmaskEl1 = 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .rcwMaskEl1
      0xFFFFFFFFFFFFFFFF) .rcwMaskEl1 = 0xFFEC00000003FFFE ∧
    readSysReg (writeSysReg ({} : MachineState) .rcwSmaskEl1
      0xFFFFFFFFFFFFFFFF) .rcwSmaskEl1 = 0xFFFC00000003FFFE := by
  native_decide

private def rcwEn : UInt64 := scrRcwmaskenBit
private def rcwFgten : UInt64 := scrFgtenBit
private def rcwFgten2 : UInt64 := scrFgten2Bit
private def rcwBit56 : UInt64 := (1 : UInt64) <<< 56
private def rcwBit2 : UInt64 := (1 : UInt64) <<< 2
private def rcwMVal : UInt64 := 0xFFEC00000003FFFE
private def rcwSVal : UInt64 := 0xFFFC00000003FFFE

private def rcwEl0Mask : MachineState :=
  rcwRunWord (rcwState .el0 (.mrs (x 0) .rcwMaskEl1))

private def rcwEl0Smask : MachineState :=
  rcwRunWord (rcwState .el0 (.msr .rcwSmaskEl1 (x 1)) 0x55)

private def rcwEl1MaskNoEn : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1))

private def rcwEl1MaskWrNoEn : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwMaskEl1 (x 1)) 0x55)

private def rcwEl2MaskNoEn : MachineState :=
  rcwRunWord (rcwState .el2 (.mrs (x 0) .rcwMaskEl1))

private def rcwEl2MaskWrNoEn : MachineState :=
  rcwRunWord (rcwState .el2 (.msr .rcwMaskEl1 (x 1)) 0x55)

private def rcwEl1SmaskNoEn : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwSmaskEl1 (x 1)) 0x55)

private def rcwEl2SmaskNoEn : MachineState :=
  rcwRunWord (rcwState .el2 (.mrs (x 0) .rcwSmaskEl1))

private def rcwEl1MaskRdOk : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1) (scr := rcwEn)
    (maskVal := rcwMVal) (smaskVal := rcwSVal))

private def rcwEl1SmaskRdOk : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1) (scr := rcwEn)
    (maskVal := rcwMVal) (smaskVal := rcwSVal))

private def rcwEl1MaskWr : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwMaskEl1 (x 1))
    0xFFFFFFFFFFFFFFFF (scr := rcwEn))

private def rcwEl1SmaskWr : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwSmaskEl1 (x 1))
    0xFFFFFFFFFFFFFFFF (scr := rcwEn))

private def rcwEl3MaskWr : MachineState :=
  rcwRunWord (rcwState .el3 (.msr .rcwMaskEl1 (x 1))
    0xFFFFFFFFFFFFFFFF)

private def rcwEl3SmaskWr : MachineState :=
  rcwRunWord (rcwState .el3 (.msr .rcwSmaskEl1 (x 1))
    0xFFFFFFFFFFFFFFFF)

private def rcwSmaskFgt2Allow : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1)
    (scr := rcwEn ||| rcwFgten2) (hfgrtr2 := rcwBit2)
    (smaskVal := rcwSVal))

private def rcwSmaskFgt2ReadTrap : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1)
    (scr := rcwEn ||| rcwFgten2) (hfgrtr2 := 0))

private def rcwSmaskFgt2WriteTrap : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwSmaskEl1 (x 1)) 0x55
    (scr := rcwEn ||| rcwFgten2) (hfgwtr2 := 0))

private def rcwSmaskFgt2ScrOffOverride : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1)
    (scr := rcwFgten2) (hfgrtr2 := 0))

private def rcwSmaskFgt2NoEn : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1)
    (scr := rcwEn) (hfgrtr2 := 0))

private def rcwMaskFgt2Indep : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwEn ||| rcwFgten2) (hfgrtr2 := 0))

private def rcwMaskFgtReadTrap : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwEn ||| rcwFgten) (hfgrtr := rcwBit56))

private def rcwMaskFgtWriteTrap : MachineState :=
  rcwRunWord (rcwState .el1 (.msr .rcwMaskEl1 (x 1)) 0x55
    (scr := rcwEn ||| rcwFgten) (hfgwtr := rcwBit56))

private def rcwMaskFgtAllow : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwEn ||| rcwFgten) (hfgrtr := 0))

private def rcwMaskFgtOverrideScrOff : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwFgten) (hfgrtr := rcwBit56))

private def rcwMaskFgtScrOffNoFgt : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwFgten) (hfgrtr := 0))

private def rcwSmaskFgtIndep : MachineState :=
  rcwRunWord (rcwState .el1 (.mrs (x 0) .rcwSmaskEl1)
    (scr := rcwEn ||| rcwFgten) (hfgrtr := rcwBit56))

private def rcwEl2MaskFgtOk : MachineState :=
  rcwRunWord (rcwState .el2 (.mrs (x 0) .rcwMaskEl1)
    (scr := rcwEn ||| rcwFgten) (hfgrtr := rcwBit56))

theorem rcw_mask_el0_and_scr_traps :
    rcwEl0Mask.sys.currentEl = .el1 ∧ rcwEl0Mask.cpu.pc = 0x400400 ∧
    rcwEl0Mask.sys.esrEl1 = esrForUndefinedInstruction ∧
    rcwEl0Smask.sys.currentEl = .el1 ∧
    rcwEl0Smask.cpu.pc = 0x400400 ∧
    rcwEl0Smask.sys.esrEl1 = esrForUndefinedInstruction ∧
    rcwEl1MaskNoEn.sys.currentEl = .el3 ∧
    rcwEl1MaskNoEn.cpu.pc = 0x600400 ∧
    rcwEl1MaskNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwMaskEl1 false (x 0) ∧
    rcwEl1MaskWrNoEn.sys.currentEl = .el3 ∧
    rcwEl1MaskWrNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwMaskEl1 true (x 1) ∧
    rcwEl2MaskNoEn.sys.currentEl = .el3 ∧
    rcwEl2MaskNoEn.cpu.pc = 0x600400 ∧
    rcwEl2MaskNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwMaskEl1 false (x 0) ∧
    rcwEl2MaskWrNoEn.sys.currentEl = .el3 ∧
    rcwEl2MaskWrNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwMaskEl1 true (x 1) ∧
    rcwEl1SmaskNoEn.sys.currentEl = .el3 ∧
    rcwEl1SmaskNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwSmaskEl1 true (x 1) ∧
    rcwEl2SmaskNoEn.sys.currentEl = .el3 ∧
    rcwEl2SmaskNoEn.sys.esrEl3 =
      esrForSysRegTrap .rcwSmaskEl1 false (x 0) := by
  native_decide

theorem rcw_mask_storage_reads_writes :
    rcwEl1MaskRdOk.sys.currentEl = .el1 ∧
    rcwEl1MaskRdOk.cpu.pc = 0x2004 ∧
    rcwEl1MaskRdOk.cpu.getReg (x 0) = 0xFFEC00000003FFFE ∧
    rcwEl1SmaskRdOk.sys.currentEl = .el1 ∧
    rcwEl1SmaskRdOk.cpu.pc = 0x2004 ∧
    rcwEl1SmaskRdOk.cpu.getReg (x 0) = 0xFFFC00000003FFFE ∧
    rcwEl1MaskWr.sys.currentEl = .el1 ∧
    rcwEl1MaskWr.cpu.pc = 0x2004 ∧
    rcwEl1MaskWr.sys.mte.rcwMaskEl1 = 0xFFEC00000003FFFE ∧
    rcwEl1SmaskWr.sys.currentEl = .el1 ∧
    rcwEl1SmaskWr.cpu.pc = 0x2004 ∧
    rcwEl1SmaskWr.sys.fgt2.rcwSmaskEl1 = 0xFFFC00000003FFFE ∧
    rcwEl3MaskWr.sys.currentEl = .el3 ∧
    rcwEl3MaskWr.cpu.pc = 0x2004 ∧
    rcwEl3MaskWr.sys.mte.rcwMaskEl1 = 0xFFEC00000003FFFE ∧
    rcwEl3SmaskWr.sys.currentEl = .el3 ∧
    rcwEl3SmaskWr.cpu.pc = 0x2004 ∧
    rcwEl3SmaskWr.sys.fgt2.rcwSmaskEl1 = 0xFFFC00000003FFFE := by
  native_decide

theorem rcw_smask_fgt2_traps :
    rcwSmaskFgt2Allow.sys.currentEl = .el1 ∧
    rcwSmaskFgt2Allow.cpu.pc = 0x2004 ∧
    rcwSmaskFgt2Allow.cpu.getReg (x 0) = 0xFFFC00000003FFFE ∧
    rcwSmaskFgt2ReadTrap.sys.currentEl = .el2 ∧
    rcwSmaskFgt2ReadTrap.cpu.pc = 0x800400 ∧
    rcwSmaskFgt2ReadTrap.sys.esrEl2 =
      esrForSysRegTrap .rcwSmaskEl1 false (x 0) ∧
    rcwSmaskFgt2WriteTrap.sys.currentEl = .el2 ∧
    rcwSmaskFgt2WriteTrap.sys.esrEl2 =
      esrForSysRegTrap .rcwSmaskEl1 true (x 1) ∧
    rcwSmaskFgt2ScrOffOverride.sys.currentEl = .el2 ∧
    rcwSmaskFgt2ScrOffOverride.sys.esrEl2 =
      esrForSysRegTrap .rcwSmaskEl1 false (x 0) ∧
    rcwSmaskFgt2NoEn.sys.currentEl = .el1 ∧
    rcwSmaskFgt2NoEn.cpu.pc = 0x2004 ∧
    rcwMaskFgt2Indep.sys.currentEl = .el1 ∧
    rcwMaskFgt2Indep.cpu.pc = 0x2004 := by
  native_decide

theorem rcw_mask_fgt_traps :
    rcwMaskFgtReadTrap.sys.currentEl = .el2 ∧
    rcwMaskFgtReadTrap.cpu.pc = 0x800400 ∧
    rcwMaskFgtReadTrap.sys.esrEl2 =
      esrForSysRegTrap .rcwMaskEl1 false (x 0) ∧
    rcwMaskFgtWriteTrap.sys.currentEl = .el2 ∧
    rcwMaskFgtWriteTrap.sys.esrEl2 =
      esrForSysRegTrap .rcwMaskEl1 true (x 1) ∧
    rcwMaskFgtAllow.sys.currentEl = .el1 ∧
    rcwMaskFgtAllow.cpu.pc = 0x2004 ∧
    rcwMaskFgtOverrideScrOff.sys.currentEl = .el2 ∧
    rcwMaskFgtOverrideScrOff.sys.esrEl2 =
      esrForSysRegTrap .rcwMaskEl1 false (x 0) ∧
    rcwMaskFgtScrOffNoFgt.sys.currentEl = .el3 ∧
    rcwMaskFgtScrOffNoFgt.cpu.pc = 0x600400 ∧
    rcwMaskFgtScrOffNoFgt.sys.esrEl3 =
      esrForSysRegTrap .rcwMaskEl1 false (x 0) ∧
    rcwSmaskFgtIndep.sys.currentEl = .el1 ∧
    rcwSmaskFgtIndep.cpu.pc = 0x2004 ∧
    rcwEl2MaskFgtOk.sys.currentEl = .el2 ∧
    rcwEl2MaskFgtOk.cpu.pc = 0x2004 := by
  native_decide
