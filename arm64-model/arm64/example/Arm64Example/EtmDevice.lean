-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def trcR (kind : TrcRegKind) (n : UInt32) : SysRegId :=
  .mpamVpm (kind.slot n)
/-! ETMv4 device/ID registers, claim tag, software lock, OS lock and
    power-down control/status registers: encodings, read-only constants,
    write/read side effects, MSR/MRS execution and EL0 trap routing. -/
def etmDeviceRegs : List (SysRegId × UInt32) :=
  [ (trcR .id 0, 0xD53172E0)
  , (trcR .id 1, 0xD53173E0)
  , (trcR .id 2, 0xD5317FC0)
  , (trcR .id 3, 0xD5317AC0)
  , (trcR .id 4, 0xD5317BC0)
  , (trcR .id 5, 0xD53178E0)
  , (trcR .id 6, 0xD53179E0)
  , (trcR .id 7, 0xD5317AE0)
  , (trcR .id 8, 0xD5317BE0)
  , (trcR .id 9, 0xD53174E0)
  , (trcR .id 10, 0xD53175E0)
  , (trcR .id 11, 0xD53176E0)
  , (trcR .id 12, 0xD53177E0)
  , (trcR .id 13, 0xD5317CE0)
  , (trcR .id 14, 0xD5317DE0)
  , (trcR .id 15, 0xD5317EE0)
  , (trcR .id 16, 0xD5317FE0)
  , (trcR .id 17, 0xD5317EC0)
  , (trcR .ctl 0, 0xD5317080)
  , (trcR .ctl 1, 0xD53178C0)
  , (trcR .ctl 2, 0xD53179C0)
  , (trcR .ctl 3, 0xD5317CC0)
  , (trcR .ctl 4, 0xD5317DC0)
  , (trcR .ctl 5, 0xD5311080)
  , (trcR .ctl 6, 0xD5311180)
  , (trcR .ctl 7, 0xD5311480)
  , (trcR .ctl 8, 0xD5311580)
  ]
theorem etm_device_encodings :
    etmDeviceRegs.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (sysRegClass p.1 = .el1)) = true ∧
    encode (.msr (trcR .ctl 1) (x 1)) = 0xD51178C1 ∧
    decode? 0xD51178C1 = some (.msr (trcR .ctl 1) (x 1)) ∧
    encode (.msr (trcR .ctl 3) (x 1)) = 0xD5117CC1 ∧
    decode? 0xD5117CC1 = some (.msr (trcR .ctl 3) (x 1)) := by
  decide +kernel

theorem etm_device_id_constants_and_control_regs :
    let m0 : MachineState := {}
    let mId := writeSysReg (writeSysReg m0 (trcR .id 0) 0xFFFFFFFFFFFFFFFF)
      (trcR .id 17) 0xFFFFFFFFFFFFFFFF
    let mIt := writeSysReg m0 (trcR .ctl 0) 0xFFFFFFFFFFFFFFFF
    let mCs := writeSysReg m0 (trcR .ctl 1) 0x5
    let mCc := writeSysReg mCs (trcR .ctl 2) 0x1
    let mCs2 := writeSysReg mCc (trcR .ctl 1) 0x2
    let mUnlock := writeSysReg m0 (trcR .ctl 3) 0xC5ACCE55
    let mLock := writeSysReg mUnlock (trcR .ctl 3) 0x12345678
    let mLsrWr := writeSysReg mUnlock (trcR .ctl 4) 0xFFFFFFFF
    let mOs1 := writeSysReg m0 (trcR .ctl 5) 1
    let mOs0 := writeSysReg mOs1 (trcR .ctl 5) 0
    let mPd := writeSysReg m0 (trcR .ctl 7) 0xFFFFFFFFFFFFFFFF
    let mPdsrWr := writeSysReg mPd (trcR .ctl 8) 0xFFFFFFFFFFFFFFFF
    trcDevtypeValue = 0x13 ∧
    trcDevarchValue = 0x47720400 ∧
    trcPidr0Value = 0x24 ∧ trcPidr1Value = 0xB0 ∧ trcPidr2Value = 0xB ∧
    trcCidr0Value = 0xD ∧ trcCidr1Value = 0x90 ∧
    trcCidr2Value = 0x5 ∧ trcCidr3Value = 0xB1 ∧
    readSysReg m0 (trcR .id 0) = 0 ∧
    readSysReg mId (trcR .id 0) = 0 ∧
    readSysReg mId (trcR .id 17) = 0 ∧
    readSysReg m0 (trcR .id 2) = 0x47720400 ∧
    readSysReg m0 (trcR .id 5) = 0x24 ∧
    readSysReg m0 (trcR .id 16) = 0xB1 ∧
    readSysReg m0 (trcR .ctl 0) = 0 ∧
    readSysReg mIt (trcR .ctl 0) = 1 ∧
    readSysReg m0 (trcR .ctl 1) = 0 ∧
    readSysReg mCs (trcR .ctl 1) = 5 ∧
    readSysReg mCs (trcR .ctl 2) = 5 ∧
    readSysReg mCc (trcR .ctl 1) = 4 ∧
    readSysReg mCs2 (trcR .ctl 1) = 6 ∧
    readSysReg m0 (trcR .ctl 3) = 0 ∧
    readSysReg m0 (trcR .ctl 4) = 3 ∧
    readSysReg mUnlock (trcR .ctl 3) = 0 ∧
    readSysReg mUnlock (trcR .ctl 4) = 1 ∧
    readSysReg mLock (trcR .ctl 4) = 3 ∧
    readSysReg mLsrWr (trcR .ctl 4) = 1 ∧
    readSysReg m0 (trcR .ctl 6) = 0x8 ∧
    readSysReg mOs1 (trcR .ctl 6) = 0xA ∧
    readSysReg mOs0 (trcR .ctl 6) = 0x8 ∧
    readSysReg m0 (trcR .ctl 7) = 0 ∧
    readSysReg m0 (trcR .ctl 8) = 1 ∧
    readSysReg mPd (trcR .ctl 7) = 8 ∧
    readSysReg mPd (trcR .ctl 8) = 0 ∧
    readSysReg mPdsrWr (trcR .ctl 8) = 0 := by
  native_decide

def etmDeviceProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr (trcR .ctl 1) (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 2) (trcR .ctl 2)))
  let m := m.write32 0x2008 (encode (.msr (trcR .ctl 3) (x 3)))
  let m := m.write32 0x200C (encode (.mrs (x 4) (trcR .ctl 4)))
  let m := m.write32 0x2010 (encode (.msr (trcR .ctl 7) (x 5)))
  m.write32 0x2014 (encode (.mrs (x 6) (trcR .ctl 8)))

def etmDevSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => etmDevSteps n m'
      | _ => m

def etmDevExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := etmDeviceProgram,
             regs := (((RegFile.zero.set (x 1) 5).set (x 3) 0xC5ACCE55).set
               (x 5) 0xFFFFFFFFFFFFFFFF) }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

def etmDevTrapState (el : ExceptionLevel) (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem etm_device_execution_and_traps :
    let r := etmDevSteps 6 etmDevExecState
    let rEl0 := match stepSystemWithSysRegs
      (etmDevTrapState .el0 (.mrs (x 0) (trcR .id 0))) with
      | .running m => m | _ => {}
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 2) = 5 ∧
    r.cpu.getReg (x 4) = 1 ∧
    r.cpu.getReg (x 6) = 0 ∧
    r.trc.regs.getD 0x1D1 0 = 5 ∧
    r.trc.regs.getD 0x1D3 0 = 1 ∧
    r.trc.regs.getD 0x1D7 0 = 8 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap (trcR .id 0) false (x 0) := by
  native_decide
