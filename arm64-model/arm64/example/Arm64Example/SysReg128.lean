-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SYSREG128: MRRS/MSRR encodings, 128-bit RCWMASK_EL1/RCWSMASK_EL1
    views and masks, HCRX_EL2.D128En, SCR_EL3.D128En/EnIDCP128 and
    SCTLR2_EL1/EL2.EnIDCP128 control fields, EL0/EL1/EL2/EL3 trap behavior,
    FGT/FGT2 128-bit trap syndrome encoding, and odd-Rt decode rejection. -/

def s128State (el : ExceptionLevel) (w : UInt32) (x2 x3 : UInt64 := 0)
    (scr : UInt64 := 0) (hcrx : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (hfgrtr2 : UInt64 := 0) (hfgwtr2 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := (RegFile.zero.set (x 2) x2).set (x 3) x3
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrxEl2 := hcrx,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             hfgrtr2El2 := hfgrtr2, hfgwtr2El2 := hfgwtr2,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def s128Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def s128WithInstr (m : MachineState) (w : UInt32) (x2 x3 : UInt64 := 0) :
    MachineState :=
  { m with cpu := { pc := 0x2000
                    regs := (RegFile.zero.set (x 2) x2).set (x 3) x3
                    mem := (Memory.zero.write32 0x2000 w).write32
                      0x2004 (encode .nop) } }

theorem sysreg128_encodings_and_controls :
    encode (.mrs (x 0) .rcwMaskEl1 true) = 0xD578D0C0 ∧
    encode (.mrs (x 2) .rcwMaskEl1 true) = 0xD578D0C2 ∧
    encode (.msr .rcwMaskEl1 (x 2) true) = 0xD558D0C2 ∧
    encode (.mrs (x 0) .rcwSmaskEl1 true) = 0xD578D060 ∧
    encode (.msr .rcwSmaskEl1 (x 2) true) = 0xD558D062 ∧
    decode? 0xD578D0C0 = some (.mrs (x 0) .rcwMaskEl1 true) ∧
    decode? 0xD578D0C2 = some (.mrs (x 2) .rcwMaskEl1 true) ∧
    decode? 0xD558D0C2 = some (.msr .rcwMaskEl1 (x 2) true) ∧
    decode? 0xD578D060 = some (.mrs (x 0) .rcwSmaskEl1 true) ∧
    decode? 0xD578D0C1 = none ∧
    decode? 0xD558D0C3 = none ∧
    encode (.mrs (x 0) .rcwMaskEl1) = 0xD538D0C0 ∧
    encode (.msr .rcwMaskEl1 (x 1)) = 0xD518D0C1 ∧
    hcrxD128enBit = 0x20000 ∧
    hcrxEl2ValidMask = 0x5C2DFFF ∧
    scrD128enBit = 0x800000000000 ∧
    scrEnIdcp128Bit = 0x80000000000000 ∧
    sctlr2Enidcp128Bit = 0x40 ∧
    sctlr2WritableMask = 0x1E40 ∧
    sctlr2El2WritableMask = 0x1E42 ∧
    sctlr2El3WritableMask = 0x1E02 ∧
    rcwMaskHiWritableMask = 0x9E7BF01FF8000000 ∧
    rcwSmaskHiWritableMask = 0x9E7BF01FF8000000 ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrxEl2
      0xFFFFFFFFFFFFFFFF) .hcrxEl2 = 0x5C2DFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El1
      0xFFFFFFFFFFFFFFFF) .sctlr2El1 = 0x1E40 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El2
      0xFFFFFFFFFFFFFFFF) .sctlr2El2 = 0x1E42 ∧
    esrForSysReg128Trap .rcwMaskEl1 false (x 4) = 0x523C3501 ∧
    esrForSysReg128Trap .rcwMaskEl1 true (x 2) = 0x523C3480 := by
  native_decide

theorem sysreg128_storage_and_el3_access :
    let mAll := 0xFFFFFFFFFFFFFFFF
    let rWr := s128Run (s128State .el3
      (encode (.msr .rcwMaskEl1 (x 2) true)) mAll mAll)
    let rSmaskWr := s128Run (s128State .el3
      (encode (.msr .rcwSmaskEl1 (x 2) true)) mAll mAll)
    let rRd := s128Run (s128WithInstr rWr
      (encode (.mrs (x 4) .rcwMaskEl1 true)))
    let rLowRd := s128Run (s128WithInstr rWr
      (encode (.mrs (x 4) .rcwMaskEl1)))
    let rSRead := s128Run (s128WithInstr rSmaskWr
      (encode (.mrs (x 4) .rcwSmaskEl1 true)))
    rWr.sys.currentEl = .el3 ∧ rWr.cpu.pc = 0x2004 ∧
    rWr.sys.mte.rcwMaskEl1 = 0xFFEC00000003FFFE ∧
    rWr.sys128.rcwMaskEl1Hi = 0x9E7BF01FF8000000 ∧
    rSmaskWr.sys.fgt2.rcwSmaskEl1 = 0xFFFC00000003FFFE ∧
    rSmaskWr.sys128.rcwSmaskEl1Hi = 0x9E7BF01FF8000000 ∧
    rRd.sys.currentEl = .el3 ∧ rRd.cpu.pc = 0x2004 ∧
    rRd.cpu.getReg (x 4) = 0xFFEC00000003FFFE ∧
    rRd.cpu.getReg (x 5) = 0x9E7BF01FF8000000 ∧
    rRd.sys128.rcwMaskEl1Hi = 0x9E7BF01FF8000000 ∧
    rLowRd.cpu.getReg (x 4) = 0xFFEC00000003FFFE ∧
    rLowRd.sys128.rcwMaskEl1Hi = 0x9E7BF01FF8000000 ∧
    rSRead.cpu.getReg (x 4) = 0xFFFC00000003FFFE ∧
    rSRead.cpu.getReg (x 5) = 0x9E7BF01FF8000000 ∧
    let rBad := s128Run (s128State .el3
      (encode (.mrs (x 4) .sctlrEl1 true)))
    rBad.sys.currentEl = .el3 ∧ rBad.cpu.pc = 0x600200 ∧
    rBad.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide

theorem sysreg128_undefined_and_traps :
    let en := scrRcwmaskenBit ||| scrD128enBit ||| scrHxenBit
    let rEl0 := s128Run (s128State .el0
      (encode (.mrs (x 4) .rcwMaskEl1 true)))
    let rEl1Ok := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwMaskEl1 true)) (scr := en)
      (hcrx := hcrxD128enBit))
    let rEl1WrOk := s128Run (s128State .el1
      (encode (.msr .rcwMaskEl1 (x 2) true)) 0x55 0xAA
      (scr := en) (hcrx := hcrxD128enBit))
    let rNoD128 := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwMaskEl1 true))
      (scr := scrRcwmaskenBit ||| scrHxenBit)
      (hcrx := hcrxD128enBit))
    let rNoMaskEn := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwMaskEl1 true))
      (scr := scrD128enBit ||| scrHxenBit)
      (hcrx := hcrxD128enBit))
    let rNoHcrx := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwMaskEl1 true)) (scr := en) (hcrx := 0))
    let rFgt := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwMaskEl1 true))
      (scr := en ||| scrFgtenBit) (hcrx := hcrxD128enBit)
      (hfgrtr := (1 : UInt64) <<< 56))
    let rFgt2 := s128Run (s128State .el1
      (encode (.mrs (x 4) .rcwSmaskEl1 true))
      (scr := en ||| scrFgten2Bit) (hcrx := hcrxD128enBit)
      (hfgrtr2 := 0))
    let rEl2Ok := s128Run (s128State .el2
      (encode (.mrs (x 4) .rcwMaskEl1 true))
      (scr := scrRcwmaskenBit ||| scrD128enBit))
    let rEl2NoD128 := s128Run (s128State .el2
      (encode (.msr .rcwMaskEl1 (x 2) true)) 0x55 0xAA
      (scr := scrRcwmaskenBit))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1WrOk.sys.currentEl = .el1 ∧ rEl1WrOk.cpu.pc = 0x2004 ∧
    rEl1WrOk.sys.mte.rcwMaskEl1 = 0x54 ∧
    rEl1WrOk.sys128.rcwMaskEl1Hi = 0 ∧
    rNoD128.sys.currentEl = .el3 ∧ rNoD128.cpu.pc = 0x600400 ∧
    rNoD128.sys.esrEl3 =
      esrForSysReg128Trap .rcwMaskEl1 false (x 4) ∧
    rNoMaskEn.sys.currentEl = .el3 ∧ rNoMaskEn.cpu.pc = 0x600400 ∧
    rNoMaskEn.sys.esrEl3 =
      esrForSysReg128Trap .rcwMaskEl1 false (x 4) ∧
    rNoHcrx.sys.currentEl = .el2 ∧ rNoHcrx.cpu.pc = 0x800400 ∧
    rNoHcrx.sys.esrEl2 =
      esrForSysReg128Trap .rcwMaskEl1 false (x 4) ∧
    rFgt.sys.currentEl = .el2 ∧ rFgt.cpu.pc = 0x800400 ∧
    rFgt.sys.esrEl2 =
      esrForSysReg128Trap .rcwMaskEl1 false (x 4) ∧
    rFgt2.sys.currentEl = .el2 ∧ rFgt2.cpu.pc = 0x800400 ∧
    rFgt2.sys.esrEl2 =
      esrForSysReg128Trap .rcwSmaskEl1 false (x 4) ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2NoD128.sys.currentEl = .el3 ∧
    rEl2NoD128.cpu.pc = 0x600400 ∧
    rEl2NoD128.sys.esrEl3 =
      esrForSysReg128Trap .rcwMaskEl1 true (x 2) := by
  native_decide
