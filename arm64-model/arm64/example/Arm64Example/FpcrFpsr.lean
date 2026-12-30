-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FPCR and FPSR user/system registers: encoding, EL0 access with FP
    enable/disable traps, writable field masks, and execution. -/

theorem fpcr_fpsr_encodings :
    encode (.mrs (x 0) .fpcr) = 0xD53B4400 ∧
    encode (.msr .fpcr (x 1)) = 0xD51B4401 ∧
    encode (.mrs (x 0) .fpsr) = 0xD53B4420 ∧
    encode (.msr .fpsr (x 1)) = 0xD51B4421 ∧
    decode? 0xD53B4400 = some (.mrs (x 0) .fpcr) ∧
    decode? 0xD51B4401 = some (.msr .fpcr (x 1)) ∧
    decode? 0xD53B4420 = some (.mrs (x 0) .fpsr) ∧
    decode? 0xD51B4421 = some (.msr .fpsr (x 1)) ∧
    sysRegClass .fpcr = .el0 ∧
    sysRegClass .fpsr = .el0 ∧
    fpcrWritableMask = 0x07C8BF07 ∧
    fpsrWritableMask = 0xF800009F := by
  decide +kernel

def fpState (el : ExceptionLevel) (w : UInt32) (cpacr : UInt64 := 0x03330000)
    (x1 : UInt64 := 0) (fpcr : UInt64 := 0) (fpsr : UInt32 := 0) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop),
             fp := { fpcr := fpcr, fpsr := fpsr },
             regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el, pstate := { el := el }, cpacrEl1 := cpacr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fpRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem fpcr_fpsr_direct_access :
    readSysReg { (fpState .el1 0) with cpu := { (fpState .el1 0).cpu with
      fp := { fpcr := 0xFFFFFFFFFFFFFFFF, fpsr := 0xFFFFFFFF } } } .fpcr =
      0x07C8BF07 ∧
    readSysReg { (fpState .el1 0) with cpu := { (fpState .el1 0).cpu with
      fp := { fpcr := 0xFFFFFFFFFFFFFFFF, fpsr := 0xFFFFFFFF } } } .fpsr =
      0xF800009F ∧
    (writeSysReg (fpState .el1 0) .fpcr 0xFFFFFFFFFFFFFFFF).cpu.fp.fpcr =
      0x07C8BF07 ∧
    (writeSysReg (fpState .el1 0) .fpsr 0xFFFFFFFFFFFFFFFF).cpu.fp.fpsr =
      0xF800009F := by
  native_decide

theorem fpcr_fpsr_execution :
    let rdCr := fpRun (fpState .el0 (encode (.mrs (x 0) .fpcr))
      (fpcr := 0x04000000))
    let wrCr := fpRun (fpState .el0 (encode (.msr .fpcr (x 1)))
      (x1 := 0xFFFFFFFFFFFFFFFF))
    let rdSr := fpRun (fpState .el0 (encode (.mrs (x 0) .fpsr))
      (fpsr := 0x0800009F))
    let wrSr := fpRun (fpState .el0 (encode (.msr .fpsr (x 1)))
      (x1 := 0xFFFFFFFFFFFFFFFF))
    let trapRd := fpRun (fpState .el0 (encode (.mrs (x 0) .fpcr)) (cpacr := 0))
    let trapWr := fpRun (fpState .el0 (encode (.msr .fpsr (x 1))) (cpacr := 0))
    rdCr.cpu.getReg (x 0) = 0x04000000 ∧ rdCr.cpu.pc = 0x2004 ∧
    wrCr.cpu.fp.fpcr = 0x07C8BF07 ∧ wrCr.cpu.pc = 0x2004 ∧
    rdSr.cpu.getReg (x 0) = 0x0800009F ∧ rdSr.cpu.pc = 0x2004 ∧
    wrSr.cpu.fp.fpsr = 0xF800009F ∧ wrSr.cpu.pc = 0x2004 ∧
    trapRd.sys.currentEl = .el1 ∧ trapRd.cpu.pc = 0x400400 ∧
    trapRd.sys.esrEl1 = esrForFpAccessTrap ∧
    trapWr.sys.currentEl = .el1 ∧ trapWr.cpu.pc = 0x400400 ∧
    trapWr.sys.esrEl1 = esrForFpAccessTrap := by
  native_decide
