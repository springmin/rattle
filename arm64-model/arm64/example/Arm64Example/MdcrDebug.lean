-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MDCR_EL2/MDCR_EL3 debug controls, debug-register fine-grained access
    traps (TDA/TDOSA/TDE), secure debug disable (SDD), debug-exception
    routing to EL2, and debug hooks on the MMU-enabled execution path. -/

theorem mdcr_encodings_and_defaults :
    encode (.mrs (x 0) .mdcrEl2) = 0xD53C1120 ∧
    encode (.mrs (x 0) .mdcrEl3) = 0xD53E1320 ∧
    encode (.msr .mdcrEl2 (x 1)) = 0xD51C1121 ∧
    encode (.msr .mdcrEl3 (x 1)) = 0xD51E1321 ∧
    decode? 0xD53C1120 = some (.mrs (x 0) .mdcrEl2) ∧
    decode? 0xD53E1320 = some (.mrs (x 0) .mdcrEl3) ∧
    decode? 0xD51C1121 = some (.msr .mdcrEl2 (x 1)) ∧
    decode? 0xD51E1321 = some (.msr .mdcrEl3 (x 1)) ∧
    sysRegClass .mdcrEl2 = .el2 ∧
    sysRegClass .mdcrEl3 = .el3 ∧
    readSysReg ({} : MachineState) .mdcrEl2 = 31 ∧
    readSysReg ({} : MachineState) .mdcrEl3 = 0 ∧
    mdcrTdeBit = 0x100 ∧
    mdcrTdaBit = 0x200 ∧
    mdcrTdosaBit = 0x400 ∧
    mdcrTdraBit = 0x800 ∧
    mdcrSddBit = 0x10000 ∧
    mdcrEl2DebugMask = 0x8000F00 ∧
    mdcrEl3DebugMask = 0x8010600 := by
  decide +kernel

def mdcrBase : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el2, pstate := { el := .el2, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem mdcr_read_write_semantics :
    let m0 := mdcrBase
    let m1 := writeSysReg m0 .mdcrEl2 0x10F00
    let m2 := writeSysReg m1 .mdcrEl3 0x10700
    readSysReg m1 .mdcrEl2 = 0x10F00 ∧
    readSysReg m2 .mdcrEl3 = 0x10700 ∧
    readSysReg m2 .mdcrEl2 = 0x10F00 := by
  native_decide

def mdcrMachine (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (mdcrEl2 : UInt64 := 31) (mdcrEl3 : UInt64 := 0)
    (security : SecurityState := .secure) : MachineState :=
  { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 1) x1,
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             mdcrEl2 := mdcrEl2, mdcrEl3 := mdcrEl3, security := security } }

def mdcrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem mdcr_debug_register_access_traps :
    let mrsBvr := encode (.mrs (x 0) (.dbgbvr 0))
    let msrBcr := encode (.msr (.dbgbcr 0) (x 1))
    let mrsMdscr := encode (.mrs (x 0) .mdscrEl1)
    let mrsOslsr := encode (.mrs (x 0) .oslsrEl1)
    let msrOslar := encode (.msr .oslarEl1 (x 1))
    let rBvrAllowed := mdcrRun (mdcrMachine .el1 mrsBvr)
    let rBvrTda := mdcrRun (mdcrMachine .el1 mrsBvr 0 (31 ||| mdcrTdaBit))
    let rBcrTde := mdcrRun (mdcrMachine .el1 msrBcr 7 (31 ||| mdcrTdeBit))
    let rMdscrTda := mdcrRun (mdcrMachine .el1 mrsMdscr 0 (31 ||| mdcrTdaBit))
    let rBvrEl3 := mdcrRun (mdcrMachine .el2 mrsBvr 0 31 mdcrTdaBit)
    let rEl1El3 := mdcrRun (mdcrMachine .el1 mrsBvr 0 31 mdcrTdaBit)
    let rBoth := mdcrRun (mdcrMachine .el1 mrsBvr 0
      (31 ||| mdcrTdaBit) mdcrTdaBit)
    let rOsTdaAllowed := mdcrRun
      (mdcrMachine .el1 mrsOslsr 0 (31 ||| mdcrTdaBit))
    let rOsTdosa := mdcrRun
      (mdcrMachine .el1 mrsOslsr 0 (31 ||| mdcrTdosaBit))
    let rOsTde := mdcrRun
      (mdcrMachine .el1 msrOslar 1 (31 ||| mdcrTdeBit))
    let rOsEl3 := mdcrRun
      (mdcrMachine .el2 mrsOslsr 0 31 mdcrTdosaBit)
    let rMdcrEl2Read := mdcrRun
      (mdcrMachine .el1 (encode (.mrs (x 0) .mdcrEl2)))
    let rMdcrEl3Write := mdcrRun
      (mdcrMachine .el2 (encode (.msr .mdcrEl3 (x 1))) 5)
    rBvrAllowed.cpu.pc = 0x2004 ∧
    rBvrAllowed.sys.currentEl = .el1 ∧
    rBvrTda.sys.currentEl = .el2 ∧
    rBvrTda.cpu.pc = 0x800400 ∧
    rBvrTda.sys.esrEl2 = esrForSysRegTrap (.dbgbvr 0) false (x 0) ∧
    rBcrTde.sys.currentEl = .el2 ∧
    rBcrTde.cpu.pc = 0x800400 ∧
    rBcrTde.sys.esrEl2 = esrForSysRegTrap (.dbgbcr 0) true (x 1) ∧
    rMdscrTda.sys.currentEl = .el2 ∧
    rMdscrTda.sys.esrEl2 = esrForSysRegTrap .mdscrEl1 false (x 0) ∧
    rBvrEl3.sys.currentEl = .el3 ∧
    rBvrEl3.cpu.pc = 0x600400 ∧
    rBvrEl3.sys.esrEl3 = esrForSysRegTrap (.dbgbvr 0) false (x 0) ∧
    rEl1El3.sys.currentEl = .el3 ∧
    rEl1El3.cpu.pc = 0x600400 ∧
    rBoth.sys.currentEl = .el2 ∧
    rBoth.cpu.pc = 0x800400 ∧
    rOsTdaAllowed.sys.currentEl = .el1 ∧
    rOsTdaAllowed.cpu.pc = 0x2004 ∧
    rOsTdosa.sys.currentEl = .el2 ∧
    rOsTdosa.cpu.pc = 0x800400 ∧
    rOsTdosa.sys.esrEl2 = esrForSysRegTrap .oslsrEl1 false (x 0) ∧
    rOsTde.sys.currentEl = .el2 ∧
    rOsTde.cpu.pc = 0x800400 ∧
    rOsTde.sys.esrEl2 = esrForSysRegTrap .oslarEl1 true (x 1) ∧
    rOsEl3.sys.currentEl = .el3 ∧
    rOsEl3.cpu.pc = 0x600400 ∧
    rOsEl3.sys.esrEl3 = esrForSysRegTrap .oslsrEl1 false (x 0) ∧
    rMdcrEl2Read.sys.currentEl = .el2 ∧
    rMdcrEl2Read.cpu.pc = 0x800400 ∧
    rMdcrEl2Read.sys.esrEl2 = esrForSysRegTrap .mdcrEl2 false (x 0) ∧
    rMdcrEl3Write.sys.currentEl = .el3 ∧
    rMdcrEl3Write.cpu.pc = 0x600400 ∧
    rMdcrEl3Write.sys.esrEl3 = esrForSysRegTrap .mdcrEl3 true (x 1) := by
  native_decide

def mdcrCtrl (typ priv bas : UInt64) : UInt64 :=
  (1 : UInt64) ||| (priv <<< 1) ||| (typ <<< 3) ||| (bas <<< 5)

theorem mdcr_tde_debug_exception_routing :
    let movz := encode (.movz (x 2) 0x55 0)
    let m0 := mdcrMachine .el1 movz 0 (31 ||| mdcrTdeBit)
    let mBP := writeSysReg (writeSysReg m0 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (mdcrCtrl 0 1 0xF)
    let mOn := writeSysReg mBP .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit)
    let rHb := mdcrRun mOn
    let mBrk := mdcrMachine .el1
      (encode (.vFp (.misc (.smeZtOp (.brk 0x55AA))))) 0 (31 ||| mdcrTdeBit)
    let rBrk := mdcrRun mBrk
    let mEl2 := mdcrMachine .el2 movz 0 (31 ||| mdcrTdeBit)
    let mEl2BP := writeSysReg (writeSysReg mEl2 (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (mdcrCtrl 0 1 0xF)
    let rEl2 := mdcrRun (writeSysReg mEl2BP .mdscrEl1 dbgMdscrMdeBit)
    rHb.sys.currentEl = .el2 ∧
    rHb.cpu.pc = 0x800400 ∧
    rHb.sys.elrEl2 = 0x2000 ∧
    rHb.sys.esrEl2 = esrForHwBreakpoint false ∧
    rHb.cpu.getReg (x 2) = 0 ∧
    rBrk.sys.currentEl = .el2 ∧
    rBrk.cpu.pc = 0x800400 ∧
    rBrk.sys.elrEl2 = 0x2000 ∧
    rBrk.sys.esrEl2 = esrForBrk 0x55AA ∧
    rEl2.sys.currentEl = .el2 ∧
    rEl2.cpu.pc = 0x800200 ∧
    rEl2.sys.elrEl2 = 0x2000 ∧
    rEl2.sys.esrEl2 = esrForHwBreakpoint true ∧
    rEl2.cpu.getReg (x 2) = 0 := by
  native_decide

theorem mdcr_sdd_secure_debug_disable :
    let movz := encode (.movz (x 2) 0x55 0)
    let bpSetup := fun (m : MachineState) =>
      writeSysReg (writeSysReg
        (writeSysReg m (.dbgbvr 0) 0x2000)
        (.dbgbcr 0) (mdcrCtrl 0 1 0xF))
        .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit)
    let mSecure := bpSetup
      (mdcrMachine .el1 movz 0 31 mdcrSddBit .secure)
    let mNSecure := bpSetup
      (mdcrMachine .el1 movz 0 31 mdcrSddBit .nonSecure)
    let rSecure := mdcrRun mSecure
    let rNSecure := mdcrRun mNSecure
    let mBrk := mdcrMachine .el1
      (encode (.vFp (.misc (.smeZtOp (.brk 0x1234)))))
      0 31 mdcrSddBit .secure
    let rBrk := mdcrRun mBrk
    let mStep := writeSysReg
      (mdcrMachine .el1 movz 0 31 mdcrSddBit .secure)
      .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit)
    let rStep := mdcrRun mStep
    rSecure.sys.currentEl = .el1 ∧
    rSecure.cpu.pc = 0x2004 ∧
    rSecure.sys.elrEl1 = 0 ∧
    rSecure.cpu.getReg (x 2) = 0x55 ∧
    rNSecure.sys.currentEl = .el1 ∧
    rNSecure.cpu.pc = 0x400200 ∧
    rNSecure.sys.elrEl1 = 0x2000 ∧
    rNSecure.sys.esrEl1 = esrForHwBreakpoint true ∧
    rNSecure.cpu.getReg (x 2) = 0 ∧
    rBrk.sys.currentEl = .el1 ∧
    rBrk.cpu.pc = 0x400200 ∧
    rBrk.sys.elrEl1 = 0x2000 ∧
    rBrk.sys.esrEl1 = esrForBrk 0x1234 ∧
    rStep.sys.currentEl = .el1 ∧
    rStep.cpu.pc = 0x2004 ∧
    rStep.sys.elrEl1 = 0 ∧
    rStep.cpu.getReg (x 2) = 0x55 := by
  native_decide

def mdcrMmuMem : Memory :=
  let m := Memory.zero.write64 0x1000 0x2003
  let m := m.write64 0x2000 0x3003
  let m := m.write64 0x3000 0x4003
  let m := m.write64 0x4008 0x8403
  let m := m.write64 0x8000 0x0123456789ABCDEF
  let m := m.write32 0x400000 (encode (.movz (x 1) 0x1000 0))
  let m := m.write32 0x400004 (encode (.ldr64 (x 2) (x 1) 0))
  let m := m.write32 0x400008 (encode .nop)
  m

def mdcrMmuState : MachineState :=
  { cpu := { pc := 0x400004, regs := RegFile.zero.set (x 1) 0x1000,
             mem := mdcrMmuMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true },
             vbarEl1 := 0x400000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

theorem mdcr_mmu_path_debug_integration :
    let m0 := mdcrMmuState
    let mWP := writeSysReg (writeSysReg m0 (.dbgwvr 0) 0x1000)
      (.dbgwcr 0) (mdcrCtrl 1 1 0xFF)
    let rWP := match stepSystemMmu
      (writeSysReg mWP .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit)) with
      | .running m' => m'
      | _ => {}
    let mStep := writeSysReg m0 .mdscrEl1
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit)
    let rStep := match stepSystemMmu mStep with
      | .running m' => m'
      | _ => {}
    rWP.sys.currentEl = .el1 ∧
    rWP.cpu.pc = 0x400200 ∧
    rWP.sys.elrEl1 = 0x400004 ∧
    rWP.sys.farEl1 = 0x1000 ∧
    rWP.sys.esrEl1 = esrForWatchpoint true false ∧
    rWP.cpu.getReg (x 2) = 0 ∧
    rStep.sys.currentEl = .el1 ∧
    rStep.cpu.pc = 0x400200 ∧
    rStep.sys.elrEl1 = 0x400008 ∧
    rStep.sys.esrEl1 = esrForSoftwareStep true ∧
    rStep.cpu.getReg (x 2) = 0x0123456789ABCDEF := by
  native_decide
