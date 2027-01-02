-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! ETMv4 trace core control/configuration and identification registers:
    TRCPRGCTLR, TRCSTATR, TRCCONFIGR, TRCEVENTCTL0R/1R, TRCSTALLCTLR,
    TRCTSCTLR, TRCSYNCPR, TRCCCCTLR, TRCBBCTLR, TRCTRACEIDR, TRCVICTLR and
    TRCIDR0-13: encodings, writable field masks, read-only ID constants,
    TRCSTATR idle/PM-stable status, MSR/MRS execution and EL0 trap. -/

def etmCoreRegs : List (SysRegId × UInt32) :=
  [ (.trcPrgctlr, 0xD5310100), (.trcStatr, 0xD5310300)
  , (.trcConfigr, 0xD5310400), (.trcEventctl0r, 0xD5310800)
  , (.trcEventctl1r, 0xD5310900), (.trcStallctlr, 0xD5310B00)
  , (.trcTsctlr, 0xD5310C00), (.trcSyncpr, 0xD5310D00)
  , (.trcCcctlr, 0xD5310E00), (.trcBbctlr, 0xD5310F00)
  , (.trcTraceidr, 0xD5310020), (.trcVictlr, 0xD5310040)
  , (.trcIdr0, 0xD53108E0), (.trcIdr1, 0xD53109E0)
  , (.trcIdr2, 0xD5310AE0), (.trcIdr3, 0xD5310BE0)
  , (.trcIdr4, 0xD5310CE0), (.trcIdr5, 0xD5310DE0)
  , (.trcIdr6, 0xD5310EE0), (.trcIdr7, 0xD5310FE0)
  , (.trcIdr8, 0xD53100C0), (.trcIdr9, 0xD53101C0)
  , (.trcIdr10, 0xD53102C0), (.trcIdr11, 0xD53103C0)
  , (.trcIdr12, 0xD53104C0), (.trcIdr13, 0xD53105C0)
  ]

theorem etm_core_encodings :
    etmCoreRegs.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1))) = true ∧
    encode (.msr .trcPrgctlr (x 1)) = 0xD5110101 ∧
    decode? 0xD5110101 = some (.msr .trcPrgctlr (x 1)) ∧
    sysRegClass .trcPrgctlr = .el1 ∧
    sysRegClass .trcStatr = .el1 ∧
    sysRegClass .trcConfigr = .el1 ∧
    sysRegClass .trcTraceidr = .el1 ∧
    sysRegClass .trcIdr0 = .el1 ∧
    sysRegClass .trcIdr13 = .el1 := by
  decide +kernel

theorem etm_core_masks_and_status :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .trcPrgctlr 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m0 .trcPrgctlr 0
    let m3 := writeSysReg m0 .trcConfigr 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m0 .trcEventctl0r 0xFFFFFFFFFFFFFFFF
    let m5 := writeSysReg m0 .trcEventctl1r 0xFFFFFFFFFFFFFFFF
    let m6 := writeSysReg m0 .trcStallctlr 0xFFFFFFFFFFFFFFFF
    let m7 := writeSysReg m0 .trcTsctlr 0xFFFFFFFFFFFFFFFF
    let m8 := writeSysReg m0 .trcSyncpr 0xFFFFFFFFFFFFFFFF
    let m9 := writeSysReg m0 .trcCcctlr 0xFFFFFFFFFFFFFFFF
    let m10 := writeSysReg m0 .trcBbctlr 0xFFFFFFFFFFFFFFFF
    let m11 := writeSysReg m0 .trcTraceidr 0xFFFFFFFFFFFFFFFF
    let m12 := writeSysReg m0 .trcVictlr 0xFFFFFFFFFFFFFFFF
    let m13 := writeSysReg m0 .trcStatr 0xFFFFFFFFFFFFFFFF
    let m14 := writeSysReg m0 .trcIdr0 0xFFFFFFFFFFFFFFFF
    let m15 := writeSysReg m0 .trcIdr1 0xFFFFFFFFFFFFFFFF
    let m16 := writeSysReg m0 .trcIdr13 0xFFFFFFFFFFFFFFFF
    trcPrgctlrMask = 1 ∧
    trcConfigrMask = 0x0003FFFE ∧
    trcEventctl0rMask = 0xFFFFFFFF ∧
    trcEventctl1rMask = 0x180F ∧
    trcStallctlrMask = 0x2500 ∧
    trcTsctlrMask = 0xFF ∧
    trcSyncprMask = 0xFFFFFFFF ∧
    trcCcctlrMask = 0xFFFFFFFF ∧
    trcBbctlrMask = 0x1FF ∧
    trcTraceidrMask = 0x7F ∧
    trcVictlrMask = 0x007F0EFF ∧
    readSysReg m0 .trcPrgctlr = 0 ∧
    readSysReg m0 .trcStatr = 3 ∧
    readSysReg m1 .trcPrgctlr = 1 ∧
    readSysReg m1 .trcStatr = 0 ∧
    readSysReg m2 .trcStatr = 3 ∧
    readSysReg m3 .trcConfigr = 0x0003FFFE ∧
    readSysReg m4 .trcEventctl0r = 0xFFFFFFFF ∧
    readSysReg m5 .trcEventctl1r = 0x180F ∧
    readSysReg m6 .trcStallctlr = 0x2500 ∧
    readSysReg m7 .trcTsctlr = 0xFF ∧
    readSysReg m8 .trcSyncpr = 0xFFFFFFFF ∧
    readSysReg m9 .trcCcctlr = 0xFFFFFFFF ∧
    readSysReg m10 .trcBbctlr = 0x1FF ∧
    readSysReg m11 .trcTraceidr = 0x7F ∧
    readSysReg m12 .trcVictlr = 0x007F0EFF ∧
    readSysReg m13 .trcStatr = 3 ∧
    readSysReg m14 .trcIdr0 = trcIdr0Value ∧
    readSysReg m15 .trcIdr1 = 0x400 ∧
    readSysReg m16 .trcIdr13 = 0 := by
  native_decide

def etmCoreProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .trcPrgctlr (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 2) .trcPrgctlr))
  let m := m.write32 0x2008 (encode (.mrs (x 3) .trcStatr))
  let m := m.write32 0x200C (encode (.msr .trcConfigr (x 1)))
  let m := m.write32 0x2010 (encode (.mrs (x 4) .trcConfigr))
  let m := m.write32 0x2014 (encode (.msr .trcVictlr (x 1)))
  let m := m.write32 0x2018 (encode (.mrs (x 5) .trcVictlr))
  let m := m.write32 0x201C (encode (.msr .trcIdr1 (x 1)))
  m.write32 0x2020 (encode (.mrs (x 6) .trcIdr1))

def etmSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => etmSteps n m'
      | _ => m

def etmExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := etmCoreProgram,
             regs := RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

def etmRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def etmTrapState (el : ExceptionLevel) (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem etm_core_msr_mrs_execution :
    let r := etmSteps 9 etmExecState
    let rEl0 := etmRunWord (etmTrapState .el0 (.mrs (x 0) .trcPrgctlr))
    let rEl2 := etmRunWord (etmTrapState .el2 (.mrs (x 0) .trcPrgctlr))
    r.cpu.pc = 0x2024 ∧
    r.cpu.getReg (x 2) = 1 ∧
    r.cpu.getReg (x 3) = 0 ∧
    r.cpu.getReg (x 4) = 0x0003FFFE ∧
    r.cpu.getReg (x 5) = 0x007F0EFF ∧
    r.cpu.getReg (x 6) = 0x400 ∧
    r.trc.prgctlr = 1 ∧
    r.trc.configr = 0x0003FFFE ∧
    r.trc.victlr = 0x007F0EFF ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap .trcPrgctlr false (x 0) ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x2004 ∧
    rEl2.cpu.getReg (x 0) = 0 := by
  native_decide
