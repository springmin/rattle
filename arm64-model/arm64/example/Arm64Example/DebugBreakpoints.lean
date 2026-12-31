-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Debug architecture state machine: DBGBVR/DBGBCR/DBGWVR/DBGWCR
    registers, BRK, hardware breakpoints, data watchpoints, software single
    step through MDSCR_EL1.SS, and OS lock suppression. -/

theorem debug_register_and_brk_encodings :
    encode (.mrs (x 0) (.dbgbvr 0)) = 0xD5300080 ∧
    encode (.mrs (x 0) (.dbgbvr 5)) = 0xD5300580 ∧
    encode (.mrs (x 0) (.dbgbvr 15)) = 0xD5300F80 ∧
    encode (.mrs (x 0) (.dbgbcr 0)) = 0xD53000A0 ∧
    encode (.mrs (x 0) (.dbgbcr 15)) = 0xD5300FA0 ∧
    encode (.mrs (x 0) (.dbgwvr 0)) = 0xD53000C0 ∧
    encode (.mrs (x 0) (.dbgwvr 15)) = 0xD5300FC0 ∧
    encode (.mrs (x 0) (.dbgwcr 0)) = 0xD53000E0 ∧
    encode (.mrs (x 0) (.dbgwcr 15)) = 0xD5300FE0 ∧
    encode (.msr (.dbgbvr 0) (x 1)) = 0xD5100081 ∧
    decode? 0xD5300080 = some (.mrs (x 0) (.dbgbvr 0)) ∧
    decode? 0xD5300580 = some (.mrs (x 0) (.dbgbvr 5)) ∧
    decode? 0xD5300F80 = some (.mrs (x 0) (.dbgbvr 15)) ∧
    decode? 0xD53000A0 = some (.mrs (x 0) (.dbgbcr 0)) ∧
    decode? 0xD5300FA0 = some (.mrs (x 0) (.dbgbcr 15)) ∧
    decode? 0xD53000E0 = some (.mrs (x 0) (.dbgwcr 0)) ∧
    decode? 0xD5300FE0 = some (.mrs (x 0) (.dbgwcr 15)) ∧
    decode? (encode (.msr (.dbgwcr 11) (x 2))) =
      some (.msr (.dbgwcr 11) (x 2)) ∧
    encode (.vFp (.misc (.smeZtOp (.brk 0)))) = 0xD4200000 ∧
    encode (.vFp (.misc (.smeZtOp (.brk 0x1234)))) = 0xD4224680 ∧
    encode (.vFp (.misc (.smeZtOp (.brk 0xFFFF)))) = 0xD43FFFE0 ∧
    decode? 0xD4200000 = some (.vFp (.misc (.smeZtOp (.brk 0)))) ∧
    decode? 0xD4224680 = some (.vFp (.misc (.smeZtOp (.brk 0x1234)))) ∧
    decode? 0xD43FFFE0 = some (.vFp (.misc (.smeZtOp (.brk 0xFFFF)))) ∧
    sysRegClass (.dbgbvr 3) = .el1 ∧
    sysRegClass (.dbgwcr 3) = .el1 ∧
    dbgMdscrSsBit = 1 ∧
    dbgMdscrKdeBit = 0x2000 ∧
    dbgMdscrMdeBit = 0x8000 := by
  decide +kernel

def dbgBase : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true } } }

theorem debug_register_storage_and_oslock :
    let m0 := dbgBase
    let m1 := writeSysReg m0 (.dbgbvr 5) 0x123456789ABCDEF0
    let m2 := writeSysReg m1 (.dbgbcr 5) 0x1E3
    let m3 := writeSysReg m2 (.dbgwvr 10) 0x123456789ABCDEF3
    let m4 := writeSysReg m3 (.dbgwcr 10) 0x1FF3
    let mLock := writeSysReg m0 .oslarEl1 1
    let mUnlock := writeSysReg mLock .oslarEl1 0
    readSysReg m4 (.dbgbvr 5) = 0x123456789ABCDEF0 ∧
    readSysReg m4 (.dbgbcr 5) = 0x1E3 ∧
    readSysReg m4 (.dbgwvr 10) = 0x123456789ABCDEF0 ∧
    readSysReg m4 (.dbgwcr 10) = 0x1FF3 ∧
    readSysReg mLock .oslarEl1 = 1 ∧
    readSysReg mLock .oslsrEl1 = 0xA ∧
    dbgOsLocked mLock = true ∧
    readSysReg mUnlock .oslsrEl1 = 8 ∧
    dbgOsLocked mUnlock = false := by
  native_decide

def dbgMachine (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (x2 : UInt64 := 0) : MachineState :=
  let mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop)
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 1) x1).set (x 2) x2)
             mem := mem }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dbgRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def dbgCtrl (typ priv bas : UInt64) : UInt64 :=
  (1 : UInt64) ||| (priv <<< 1) ||| (typ <<< 3) ||| (bas <<< 5)

theorem debug_hardware_breakpoint_semantics :
    let movz := encode (.movz (x 2) 0x55 0)
    let m0 := dbgMachine .el1 movz
    let mBP := writeSysReg (writeSysReg m0 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (dbgCtrl 0 1 0xF)
    let mOn := writeSysReg mBP .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit)
    let rHit := dbgRun mOn
    let mOff := writeSysReg (writeSysReg m0 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (dbgCtrl 0 1 0xF &&& ~~~(1 : UInt64))
    let rOff := dbgRun (writeSysReg mOff .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let mWrongPriv := writeSysReg (writeSysReg m0 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (dbgCtrl 0 2 0xF)
    let rWrongPriv := dbgRun (writeSysReg mWrongPriv .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let mLocked := writeSysReg mOn .oslarEl1 1
    let rLocked := dbgRun mLocked
    let rNoKde := dbgRun (writeSysReg mBP .mdscrEl1 dbgMdscrMdeBit)
    let m0El0 := dbgMachine .el0 movz
    let mEl0BP := writeSysReg (writeSysReg m0El0 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (dbgCtrl 0 2 0xF)
    let rEl0 := dbgRun (writeSysReg mEl0BP .mdscrEl1 dbgMdscrMdeBit)
    rHit.sys.currentEl = .el1 ∧
    rHit.cpu.pc = 0x400200 ∧
    rHit.sys.elrEl1 = 0x2000 ∧
    rHit.sys.esrEl1 = esrForHwBreakpoint true ∧
    rHit.cpu.getReg (x 2) = 0 ∧
    rOff.cpu.pc = 0x2004 ∧
    rOff.cpu.getReg (x 2) = 0x55 ∧
    rWrongPriv.cpu.pc = 0x2004 ∧
    rLocked.cpu.pc = 0x2004 ∧
    rNoKde.cpu.pc = 0x2004 ∧
    rEl0.sys.currentEl = .el1 ∧
    rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.elrEl1 = 0x2000 ∧
    rEl0.sys.esrEl1 = esrForHwBreakpoint false ∧
    rEl0.cpu.getReg (x 2) = 0 := by
  native_decide

theorem debug_brk_exception_semantics :
    let m0 := dbgMachine .el1
      (encode (.vFp (.misc (.smeZtOp (.brk 0x1234)))))
    let r := dbgRun m0
    let mEl0 := dbgMachine .el0
      (encode (.vFp (.misc (.smeZtOp (.brk 0xA5A5)))))
    let rEl0 := dbgRun mEl0
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400200 ∧
    r.sys.elrEl1 = 0x2000 ∧
    r.sys.esrEl1 = 0xF0001234 ∧
    rEl0.sys.currentEl = .el1 ∧
    rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.elrEl1 = 0x2000 ∧
    rEl0.sys.esrEl1 = (0xF0000000 ||| 0xA5A5) := by
  native_decide

theorem debug_software_step_semantics :
    let movz := encode (.movz (x 2) 0x55 0)
    let m0 := dbgMachine .el1 movz
    let mStep := writeSysReg m0 .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit)
    let rStep := dbgRun mStep
    let rNormal := dbgRun (writeSysReg m0 .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let rLocked := dbgRun (writeSysReg mStep .oslarEl1 1)
    let m0El0 := dbgMachine .el0 movz
    let rEl0 := dbgRun (writeSysReg m0El0 .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrSsBit))
    rStep.cpu.getReg (x 2) = 0x55 ∧
    rStep.cpu.pc = 0x400200 ∧
    rStep.sys.elrEl1 = 0x2004 ∧
    rStep.sys.esrEl1 = esrForSoftwareStep true ∧
    (rStep.sys.mdscrEl1 &&& dbgMdscrSsBit) = 0 ∧
    rNormal.cpu.pc = 0x2004 ∧
    rNormal.sys.currentEl = .el1 ∧
    rNormal.sys.elrEl1 = 0 ∧
    rLocked.cpu.pc = 0x2004 ∧
    rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.elrEl1 = 0x2004 ∧
    rEl0.sys.esrEl1 = esrForSoftwareStep false := by
  native_decide

theorem debug_watchpoint_semantics :
    let strInstr := encode (.str64 (x 0) (x 1) 0)
    let loadInstr := encode (.ldr64 (x 2) (x 1) 0)
    let m0 := dbgMachine .el1 strInstr 0x3000 0xDEAD
    let mStoreWP := writeSysReg (writeSysReg m0 (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (dbgCtrl 2 1 0xFF)
    let mOn := writeSysReg mStoreWP .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit)
    let rStore := dbgRun mOn
    let m0Load := dbgMachine .el1 loadInstr 0x3000 0
    let mLoadWP := writeSysReg (writeSysReg m0Load (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (dbgCtrl 1 1 0xFF)
    let rLoad := dbgRun (writeSysReg mLoadWP .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    -- type mismatch: store watchpoint does not trigger on a load
    let rMismatch := dbgRun (writeSysReg
      (writeSysReg (writeSysReg m0Load (.dbgwvr 0) 0x3000)
        (.dbgwcr 0) (dbgCtrl 2 1 0xFF))
      .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    -- byte-address-select: 0x3004..0x3007 selected vs non-overlapping 0x3000..0x3003
    let m0Load4 := dbgMachine .el1 loadInstr 0x3004 0
    let mBasHit := writeSysReg (writeSysReg m0Load4 (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (dbgCtrl 1 1 0xF0)
    let rBasHit := dbgRun (writeSysReg mBasHit .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let mBasMiss := writeSysReg (writeSysReg m0Load4 (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (dbgCtrl 1 1 0x0F)
    let rBasMiss := dbgRun (writeSysReg mBasMiss .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let mPost := dbgMachine .el1
      (encode (.str64Post (x 0) (x 1) 8)) 0x3000 0xDEAD
    let mPostWP := writeSysReg (writeSysReg mPost (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (dbgCtrl 2 1 0xFF)
    let rPost := dbgRun (writeSysReg mPostWP .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    rStore.cpu.pc = 0x400200 ∧
    rStore.sys.elrEl1 = 0x2000 ∧
    rStore.sys.farEl1 = 0x3000 ∧
    rStore.sys.esrEl1 = esrForWatchpoint true true ∧
    rStore.cpu.mem.read64 0x3000 = 0 ∧
    rStore.cpu.getReg (x 1) = 0x3000 ∧
    rLoad.cpu.pc = 0x400200 ∧
    rLoad.sys.elrEl1 = 0x2000 ∧
    rLoad.sys.farEl1 = 0x3000 ∧
    rLoad.sys.esrEl1 = esrForWatchpoint true false ∧
    rMismatch.cpu.pc = 0x2004 ∧
    rMismatch.sys.elrEl1 = 0 ∧
    rBasHit.cpu.pc = 0x400200 ∧
    rBasHit.sys.farEl1 = 0x3004 ∧
    rBasMiss.cpu.pc = 0x2004 ∧
    rPost.cpu.pc = 0x400200 ∧
    rPost.sys.farEl1 = 0x3000 ∧
    rPost.cpu.getReg (x 1) = 0x3000 := by
  native_decide

def dbgExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.movz (x 1) 0x1234 0))
  let m := m.write32 0x2004 (encode (.msr (.dbgbvr 0) (x 1)))
  let m := m.write32 0x2008 (encode (.mrs (x 2) (.dbgbvr 0)))
  let m := m.write32 0x200C (encode (.movz (x 3) 0xA000 0))
  let m := m.write32 0x2010 (encode (.msr .mdscrEl1 (x 3)))
  let m := m.write32 0x2014 (encode (.mrs (x 4) .mdscrEl1))
  m

def dbgExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := dbgExecMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

def dbgExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => dbgExecSteps n m'
      | _ => m

theorem debug_exec_msr_mrs_registers :
    let r := dbgExecSteps 6 dbgExecState
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 2) = 0x1234 ∧
    r.cpu.getReg (x 4) = 0xA000 ∧
    readSysReg r (.dbgbvr 0) = 0x1234 ∧
    readSysReg r .mdscrEl1 = 0xA000 := by
  native_decide
