-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_RNG: MRS reads of RNDR/RNDRRS (S3_3_C2_C4_0/1), success calling
    convention PSTATE.NZCV=0b0100, feature presence in ID_AA64ISAR0_EL1.RNDR,
    SCR_EL3.TRNDR trap-to-EL3 and UNDEFINED on writes or absent feature. -/

theorem rng_encodings :
    encode (.mrs (x 0) .rndr) = 0xD53B2400 ∧
    encode (.mrs (x 1) .rndrrs) = 0xD53B2421 ∧
    encode (.msr .rndr (x 1)) = 0xD51B2401 ∧
    decode? 0xD53B2400 = some (.mrs (x 0) .rndr) ∧
    decode? 0xD53B2421 = some (.mrs (x 1) .rndrrs) ∧
    decode? 0xD51B2401 = some (.msr .rndr (x 1)) ∧
    sysRegClass .rndr = .el0 ∧ sysRegClass .rndrrs = .el0 := by
  decide +kernel

def rngState (el : ExceptionLevel) (w : UInt32) (isar0 scr : UInt64)
    (spSel : Bool := true) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := spSel, i := true },
             idAa64Isar0El1 := isar0, scrEl3 := scr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def rngRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def featRngId : UInt64 := 0x1000011110111110
def noRngId : UInt64 := 0x0000011110111110

theorem rndr_success_flags_and_values :
    let rndrEl0 := rngRun (rngState .el0 (encode (.mrs (x 0) .rndr))
      featRngId 0 (spSel := false))
    let rndrrsEl1 := rngRun (rngState .el1 (encode (.mrs (x 1) .rndrrs))
      featRngId 0)
    let rndrRepeated := rngRun (rngState .el1 (encode (.mrs (x 2) .rndr))
      featRngId 0)
    let rndrEl3TrapDisabled := rngRun (rngState .el3
      (encode (.mrs (x 3) .rndr)) featRngId scrTrndrBit)
    rndrEl0.cpu.getReg (x 0) = rndrValue ∧
    rndrEl0.cpu.pc = 0x2004 ∧
    rndrEl0.cpu.flags.n = false ∧ rndrEl0.cpu.flags.z = true ∧
    rndrEl0.cpu.flags.c = false ∧ rndrEl0.cpu.flags.v = false ∧
    rndrrsEl1.cpu.getReg (x 1) = rndrrsValue ∧
    rndrrsEl1.cpu.pc = 0x2004 ∧
    rndrrsEl1.cpu.flags.z = true ∧ rndrrsEl1.cpu.flags.n = false ∧
    rndrRepeated.cpu.getReg (x 2) = rndrValue ∧
    rndrRepeated.cpu.flags.z = true ∧
    rndrEl3TrapDisabled.cpu.getReg (x 3) = rndrValue ∧
    rndrEl3TrapDisabled.cpu.pc = 0x2004 ∧
    rndrEl3TrapDisabled.sys.currentEl = .el3 := by
  native_decide

theorem rndr_feature_absent_undefined :
    let el1Absent := rngRun (rngState .el1 (encode (.mrs (x 0) .rndr))
      noRngId 0)
    let el0Absent := rngRun (rngState .el0 (encode (.mrs (x 1) .rndrrs))
      noRngId 0 (spSel := false))
    let msrWrite := rngRun (rngState .el1 (encode (.msr .rndr (x 1)))
      featRngId 0)
    el1Absent.sys.currentEl = .el1 ∧
    el1Absent.cpu.pc = 0x400200 ∧
    el1Absent.sys.elrEl1 = 0x2004 ∧
    el1Absent.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0Absent.sys.currentEl = .el1 ∧
    el0Absent.cpu.pc = 0x400400 ∧
    el0Absent.sys.elrEl1 = 0x2004 ∧
    el0Absent.sys.esrEl1 = esrForUndefinedInstruction ∧
    msrWrite.sys.currentEl = .el1 ∧
    msrWrite.cpu.pc = 0x400200 ∧
    msrWrite.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide

theorem rndr_scr_trndr_trap_to_el3 :
    let el1Trap := rngRun (rngState .el1 (encode (.mrs (x 0) .rndr))
      featRngId scrTrndrBit)
    let el2TrapAbsent := rngRun (rngState .el2 (encode (.mrs (x 0) .rndr))
      noRngId scrTrndrBit)
    el1Trap.sys.currentEl = .el3 ∧
    el1Trap.cpu.pc = 0x600400 ∧
    el1Trap.sys.elrEl3 = 0x2004 ∧
    el1Trap.sys.esrEl3 = esrForSysRegTrap .rndr false (x 0) ∧
    el2TrapAbsent.sys.currentEl = .el3 ∧
    el2TrapAbsent.cpu.pc = 0x600400 ∧
    el2TrapAbsent.sys.esrEl3 = esrForSysRegTrap .rndr false (x 0) := by
  native_decide
