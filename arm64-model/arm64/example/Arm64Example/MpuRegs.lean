-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! PMSAv8 MPU system registers MPUIR_EL1/EL2, PRENR_EL1/EL2,
    PRSELR_EL1/EL2, PRBAR_EL1/EL2 and PRLAR_EL1/EL2: encodings,
    constant MPUIR values, 16-region select/read/write storage, PRENR
    bit-per-region enable aliasing of PRLAR bit 0, MSR/MRS execution and
    EL0/EL2/HCR_EL2.TVM/TRVM access traps. -/

def mpuRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def mpuState (el : ExceptionLevel) (instr : Instr)
    (x1 x2 x3 : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 1) x1).set (x 2) x2).set (x 3) x3
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem mpu_register_encodings_and_values :
    SysRegId.code .mpuirEl1 = 0xD5380080 ∧
    SysRegId.code .mpuirEl2 = 0xD53C0080 ∧
    SysRegId.code .prenrEl1 = 0xD5386120 ∧
    SysRegId.code .prenrEl2 = 0xD53C6120 ∧
    SysRegId.code .prselrEl1 = 0xD5386220 ∧
    SysRegId.code .prselrEl2 = 0xD53C6220 ∧
    SysRegId.code .prbarEl1 = 0xD5386800 ∧
    SysRegId.code .prbarEl2 = 0xD53C6800 ∧
    SysRegId.code .prlarEl1 = 0xD5386820 ∧
    SysRegId.code .prlarEl2 = 0xD53C6820 ∧
    encode (.mrs (x 0) .mpuirEl1) = 0xD5380080 ∧
    decode? 0xD5380080 = some (.mrs (x 0) .mpuirEl1) ∧
    encode (.mrs (x 0) .prselrEl2) = 0xD53C6220 ∧
    decode? 0xD53C6220 = some (.mrs (x 0) .prselrEl2) ∧
    encode (.msr .prbarEl1 (x 1)) = 0xD5186801 ∧
    decode? 0xD5186801 = some (.msr .prbarEl1 (x 1)) ∧
    encode (.mrs (x 0) .prlarEl2) = 0xD53C6820 ∧
    decode? 0xD53C6820 = some (.mrs (x 0) .prlarEl2) ∧
    sysRegClass .mpuirEl1 = .el1 ∧
    sysRegClass .mpuirEl2 = .el2 ∧
    sysRegClass .prenrEl1 = .el1 ∧
    sysRegClass .prselrEl1 = .el1 ∧
    sysRegClass .prbarEl1 = .el1 ∧
    sysRegClass .prlarEl1 = .el1 ∧
    sysRegClass .prenrEl2 = .el2 ∧
    sysRegClass .prselrEl2 = .el2 ∧
    sysRegClass .prbarEl2 = .el2 ∧
    sysRegClass .prlarEl2 = .el2 ∧
    mpuNumRegions = 16 ∧
    mpuirEl1Value = 0x1000 ∧
    mpuirEl2Value = 0x10 := by
  decide +kernel

theorem mpu_region_storage_and_prenr :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .mpuirEl1 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m1 .prselrEl1 5
    let m3 := writeSysReg m2 .prbarEl1 0x0000000012345000
    let m4 := writeSysReg m3 .prlarEl1 0x00000000ABCD0001
    let m5 := writeSysReg m4 .prenrEl1 0x0000000000008005
    let m6 := writeSysReg m5 .prselrEl1 16
    let m7 := writeSysReg m6 .prselrEl2 2
    let m8 := writeSysReg m7 .prbarEl2 0x0000000020000000
    let m9 := writeSysReg m8 .prlarEl2 0x0000000030000001
    let m10 := writeSysReg m9 .prenrEl2 0x4
    readSysReg m0 .mpuirEl1 = 0x1000 ∧
    readSysReg m0 .mpuirEl2 = 0x10 ∧
    readSysReg m1 .mpuirEl1 = 0x1000 ∧
    readSysReg m2 .prselrEl1 = 5 ∧
    readSysReg m4 .prbarEl1 = 0x12345000 ∧
    readSysReg m4 .prlarEl1 = 0xABCD0001 ∧
    readSysReg m4 .prenrEl1 = 0x20 ∧
    readSysReg m5 .prenrEl1 = 0x8005 ∧
    readSysReg m5 .prlarEl1 = 0xABCD0000 ∧
    readSysReg m5 .prbarEl1 = 0x12345000 ∧
    readSysReg m6 .prselrEl1 = 5 ∧ (readSysReg m6 .prselrEl1).toNat < mpuNumRegions ∧
    readSysReg m8 .prselrEl2 = 2 ∧
    readSysReg m8 .prbarEl2 = 0x20000000 ∧
    readSysReg m9 .prlarEl2 = 0x30000001 ∧
    readSysReg m9 .prenrEl2 = 0x4 ∧
    readSysReg m10 .prlarEl2 = 0x30000001 ∧
    readSysReg m10 .prenrEl2 = 0x4 ∧
    (m4.mpu.prlarEl1.getD 5 0) = 0xABCD0001 ∧
    (m5.mpu.prlarEl1.getD 5 0) = 0xABCD0000 := by
  native_decide

def mpuProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .prselrEl1 (x 1)))
  let m := m.write32 0x2004 (encode (.msr .prbarEl1 (x 2)))
  let m := m.write32 0x2008 (encode (.msr .prlarEl1 (x 3)))
  let m := m.write32 0x200C (encode (.mrs (x 5) .prbarEl1))
  let m := m.write32 0x2010 (encode (.mrs (x 6) .prlarEl1))
  let m := m.write32 0x2014 (encode (.mrs (x 7) .prenrEl1))
  m.write32 0x2018 (encode .nop)

def mpuSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => mpuSteps n m'
      | _ => m

def mpuExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := mpuProgram
             regs := ((RegFile.zero.set (x 1) 3).set (x 2) 0x4000).set (x 3) 0x5001 }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

theorem mpu_msr_mrs_execution :
    let r := mpuSteps 6 mpuExecState
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 5) = 0x4000 ∧
    r.cpu.getReg (x 6) = 0x5001 ∧
    r.cpu.getReg (x 7) = 0x8 ∧
    r.mpu.prselrEl1 = 3 ∧
    (r.mpu.prbarEl1.getD 3 0) = 0x4000 ∧
    (r.mpu.prlarEl1.getD 3 0) = 0x5001 := by
  native_decide

theorem mpu_access_traps :
    let rEl0 := mpuRunWord (mpuState .el0 (.mrs (x 0) .prbarEl1))
    let rEl1To2 := mpuRunWord (mpuState .el1 (.mrs (x 0) .prbarEl2))
    let rNoTvm := mpuRunWord (mpuState .el1 (.mrs (x 0) .prbarEl1))
    let rTvmWr := mpuRunWord
      (mpuState .el1 (.msr .prbarEl1 (x 1)) 0 0x4000 0 hcrTvmBit)
    let rTrvmRd := mpuRunWord
      (mpuState .el1 (.mrs (x 0) .prlarEl1) 0 0 0 hcrTrvmBit)
    let rEl2 := mpuRunWord (mpuState .el2 (.mrs (x 0) .prbarEl2))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap .prbarEl1 false (x 0) ∧
    rEl1To2.sys.currentEl = .el2 ∧ rEl1To2.cpu.pc = 0x800400 ∧
    rEl1To2.sys.esrEl2 = esrForSysRegTrap .prbarEl2 false (x 0) ∧
    rNoTvm.sys.currentEl = .el1 ∧ rNoTvm.cpu.pc = 0x2004 ∧
    rNoTvm.cpu.getReg (x 0) = 0 ∧
    rTvmWr.sys.currentEl = .el2 ∧ rTvmWr.cpu.pc = 0x800400 ∧
    rTvmWr.sys.esrEl2 = esrForSysRegTrap .prbarEl1 true (x 1) ∧
    rTrvmRd.sys.currentEl = .el2 ∧ rTrvmRd.cpu.pc = 0x800400 ∧
    rTrvmRd.sys.esrEl2 = esrForSysRegTrap .prlarEl1 false (x 0) ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x2004 ∧
    rEl2.cpu.getReg (x 0) = 0 := by
  native_decide
