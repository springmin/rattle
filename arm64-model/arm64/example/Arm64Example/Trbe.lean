-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TRBE trace buffer register subset: TRBLIMITR/TRBBASER/TRBPTR/
    TRBTRG/TRBMAR/TRBIDR and TRBSR_EL1/EL2/EL3 encodings, field masks,
    MDCR_EL2.E2TB / MDCR_EL3.NSTB-NSTBE / TRBEE access traps, FGT bits
    50-56, TRBIDR P/AddrMode fields, and undefined access rules. -/

def trbeAllowedMdcr3 : UInt64 := (1 : UInt64) <<< 24
def trbeAllowedMdcr2 : UInt64 := (1 : UInt64) <<< 24
def trbeTrbeeDelegated : UInt64 := (1 : UInt64) <<< 53

def trbeState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0)
    (mdcr2 : UInt64 := trbeAllowedMdcr2)
    (mdcr3 : UInt64 := trbeAllowedMdcr3)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def trbeRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem trbe_constants_and_encodings :
    trblimitrWritableMask = 0xFFFFFFFFFFFFF03F ∧
    trbbaserWritableMask = 0xFFFFFFFFFFFFF000 ∧
    trbtrgWritableMask = 0xFFFFFFFF ∧
    trbmarWritableMask = 0x3FF ∧
    trbsrWritableMask = 0x00FFFFFFFC76FFFF ∧
    trbidrFixedValue = 0x126 ∧
    mdcrEl3NstbShift = 24 ∧
    mdcrEl3NstbMask = 0x3000000 ∧
    mdcrEl3NstbeBit = 0x4000000 ∧
    mdcrEl3TrbeeShift = 53 ∧
    mdcrEl3TrbeeMask = 0x60000000000000 ∧
    mdcrEl2E2tbBit = 0x1000000 ∧
    encode (.mrs (x 0) .trblimitrEl1) = 0xD5389B00 ∧
    encode (.mrs (x 0) .trbptrEl1) = 0xD5389B20 ∧
    encode (.mrs (x 0) .trbbaserEl1) = 0xD5389B40 ∧
    encode (.mrs (x 0) .trbsrEl1) = 0xD5389B60 ∧
    encode (.mrs (x 0) .trbmarEl1) = 0xD5389B80 ∧
    encode (.mrs (x 0) .trbtrgEl1) = 0xD5389BC0 ∧
    encode (.mrs (x 0) .trbidrEl1) = 0xD5389BE0 ∧
    encode (.mrs (x 0) .trbsrEl2) = 0xD53C9B60 ∧
    encode (.mrs (x 0) .trbsrEl3) = 0xD53E9B60 ∧
    decode? 0xD5389B00 = some (.mrs (x 0) .trblimitrEl1) ∧
    decode? 0xD5389B20 = some (.mrs (x 0) .trbptrEl1) ∧
    decode? 0xD5389B40 = some (.mrs (x 0) .trbbaserEl1) ∧
    decode? 0xD5389B60 = some (.mrs (x 0) .trbsrEl1) ∧
    decode? 0xD5389B80 = some (.mrs (x 0) .trbmarEl1) ∧
    decode? 0xD5389BC0 = some (.mrs (x 0) .trbtrgEl1) ∧
    decode? 0xD5389BE0 = some (.mrs (x 0) .trbidrEl1) ∧
    decode? 0xD53C9B60 = some (.mrs (x 0) .trbsrEl2) ∧
    decode? 0xD53E9B60 = some (.mrs (x 0) .trbsrEl3) ∧
    sysRegClass .trblimitrEl1 = .el1 ∧
    sysRegClass .trbidrEl1 = .el1 ∧
    sysRegClass .trbsrEl1 = .el1 ∧
    sysRegClass .trbsrEl2 = .el2 ∧
    sysRegClass .trbsrEl3 = .el3 ∧
    fgtDebugReadBit? .trbbaserEl1 = some 50 ∧
    fgtDebugReadBit? .trbidrEl1 = some 51 ∧
    fgtDebugReadBit? .trblimitrEl1 = some 52 ∧
    fgtDebugReadBit? .trbmarEl1 = some 53 ∧
    fgtDebugReadBit? .trbptrEl1 = some 54 ∧
    fgtDebugReadBit? .trbsrEl1 = some 55 ∧
    fgtDebugReadBit? .trbtrgEl1 = some 56 ∧
    fgtDebugWriteBit? .trbbaserEl1 = some 50 ∧
    fgtDebugWriteBit? .trbidrEl1 = none ∧
    fgtDebugWriteBit? .trblimitrEl1 = some 52 ∧
    fgtDebugWriteBit? .trbsrEl1 = some 55 ∧
    fgtDebugWriteBit? .trbtrgEl1 = some 56 := by
  decide +kernel

theorem trbe_register_masks_and_trbidr :
    let m0 := trbeState .el1 0
    let mLimit := writeSysReg m0 .trblimitrEl1 0xFFFFFFFFFFFFFFFF
    let mBase := writeSysReg m0 .trbbaserEl1 0xFFFFFFFFFFFFFFFF
    let mPtr := writeSysReg m0 .trbptrEl1 0xFFFFFFFFFFFFFFFF
    let mTrg := writeSysReg m0 .trbtrgEl1 0xFFFFFFFFFFFFFFFF
    let mMar := writeSysReg m0 .trbmarEl1 0xFFFFFFFFFFFFFFFF
    readSysReg mLimit .trblimitrEl1 = 0xFFFFFFFFFFFFF03F ∧
    readSysReg mBase .trbbaserEl1 = 0xFFFFFFFFFFFFF000 ∧
    readSysReg mPtr .trbptrEl1 = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg mTrg .trbtrgEl1 = 0xFFFFFFFF ∧
    readSysReg mMar .trbmarEl1 = 0x3FF ∧
    readSysReg (writeSysReg m0 .trbsrEl1 0xFFFFFFFFFFFFFFFF) .trbsrEl1 =
      0x00FFFFFFFC76FFFF ∧
    readSysReg (writeSysReg m0 .trbsrEl2 0xFFFFFFFFFFFFFFFF) .trbsrEl2 =
      0x00FFFFFFFC76FFFF ∧
    readSysReg (writeSysReg m0 .trbsrEl3 0xFFFFFFFFFFFFFFFF) .trbsrEl3 =
      0x00FFFFFFFC76FFFF ∧
    readSysReg (writeSysReg m0 .trbidrEl1 0x12345) .trbidrEl1 = 0x126 ∧
    trbidrValue m0 = 0x126 ∧
    trbidrValue (trbeState .el1 0 (mdcr3 := 0)) = 0x136 ∧
    trbidrValue (trbeState .el1 0 (mdcr2 := 0)) = 0x136 ∧
    trbidrValue (trbeState .el2 0 (mdcr3 := 0)) = 0x136 ∧
    trbidrValue (trbeState .el2 0) = 0x126 ∧
    trbidrValue (trbeState .el3 0 (mdcr3 := 0)) = 0x126 ∧
    let mDnVm := writeSysReg m0 .trfcrEl2 0x800
    trfcrEl2Dnvm mDnVm = true ∧
    trbidrValue mDnVm = 0x166 ∧
    trbidrValue { mDnVm with sys := { mDnVm.sys with mdcrEl3 := 0 } } =
      0x136 := by
  native_decide

theorem trbe_access_traps :
    let rdLimit := encode (.mrs (x 0) .trblimitrEl1)
    let wrLimit := encode (.msr .trblimitrEl1 (x 1))
    let rdIdr := encode (.mrs (x 0) .trbidrEl1)
    let rdSr2 := encode (.mrs (x 0) .trbsrEl2)
    let wrSr2 := encode (.msr .trbsrEl2 (x 1))
    let rdSr3 := encode (.mrs (x 0) .trbsrEl3)
    let rEl0 := trbeRun (trbeState .el0 rdLimit 0)
    let rEl1Ok := trbeRun (trbeState .el1 rdLimit 0)
    let rEl1E2tb := trbeRun (trbeState .el1 rdLimit 0 (mdcr2 := 0) (mdcr3 := 0))
    let rEl1Nstb := trbeRun (trbeState .el1 rdLimit 0 (mdcr3 := 0))
    let rEl1Fgt := trbeRun (trbeState .el1 rdLimit 0 0 scrFgtenBit
      trbeAllowedMdcr2 trbeAllowedMdcr3 ((1 : UInt64) <<< 52) 0)
    let rEl1FgtOk := trbeRun (trbeState .el1 rdLimit 0 0 scrFgtenBit
      trbeAllowedMdcr2 trbeAllowedMdcr3 0 0)
    let rEl1WrFgt := trbeRun (trbeState .el1 wrLimit 0x123000 0 scrFgtenBit
      trbeAllowedMdcr2 trbeAllowedMdcr3 0 ((1 : UInt64) <<< 52))
    let rEl1WrFgtOk := trbeRun (trbeState .el1 wrLimit 0x123000 0 scrFgtenBit
      trbeAllowedMdcr2 trbeAllowedMdcr3 0 0)
    let rEl1IdrFgt := trbeRun (trbeState .el1 rdIdr 0 0 scrFgtenBit
      trbeAllowedMdcr2 trbeAllowedMdcr3 ((1 : UInt64) <<< 51) 0)
    let rEl1IdrFgtOk := trbeRun (trbeState .el1 rdIdr 0 0 scrFgtenBit
      0 0 0 0)
    let rEl2Ok := trbeRun (trbeState .el2 rdLimit 0)
    let rEl2Nstb := trbeRun (trbeState .el2 rdLimit 0 (mdcr3 := 0))
    let rEl1Sr2Undef := trbeRun (trbeState .el1 rdSr2 0)
    let rEl1Sr2Nv := trbeRun (trbeState .el1 rdSr2 0 (hcr := hcrNvBit))
    let rEl1Sr2WrNv := trbeRun (trbeState .el1 wrSr2 0x456
      (hcr := hcrNvBit))
    let rEl2Sr2Nstb := trbeRun (trbeState .el2 rdSr2 0 (mdcr3 := 0))
    let rEl2Sr2Trbee := trbeRun (trbeState .el2 rdSr2 0)
    let rEl2Sr2Ok := trbeRun (trbeState .el2 rdSr2 0
      (mdcr3 := trbeAllowedMdcr3 ||| trbeTrbeeDelegated))
    let rEl3Sr2Ok := trbeRun (trbeState .el3 rdSr2 0 (mdcr3 := 0))
    let rEl2Sr3Undef := trbeRun (trbeState .el2 rdSr3 0)
    let rEl3Sr3Ok := trbeRun (trbeState .el3 rdSr3 0 (mdcr3 := 0))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1E2tb.sys.currentEl = .el2 ∧ rEl1E2tb.cpu.pc = 0x800400 ∧
    rEl1E2tb.sys.esrEl2 = esrForSysRegTrap .trblimitrEl1 false (x 0) ∧
    rEl1Nstb.sys.currentEl = .el3 ∧ rEl1Nstb.cpu.pc = 0x600400 ∧
    rEl1Nstb.sys.esrEl3 = esrForSysRegTrap .trblimitrEl1 false (x 0) ∧
    rEl1Fgt.sys.currentEl = .el2 ∧ rEl1Fgt.cpu.pc = 0x800400 ∧
    rEl1Fgt.sys.esrEl2 = esrForSysRegTrap .trblimitrEl1 false (x 0) ∧
    rEl1FgtOk.sys.currentEl = .el1 ∧ rEl1FgtOk.cpu.pc = 0x2004 ∧
    rEl1WrFgt.sys.currentEl = .el2 ∧ rEl1WrFgt.cpu.pc = 0x800400 ∧
    rEl1WrFgt.sys.esrEl2 = esrForSysRegTrap .trblimitrEl1 true (x 1) ∧
    rEl1WrFgtOk.sys.currentEl = .el1 ∧
    rEl1WrFgtOk.sys.fgt2.trblimitrEl1 = 0x123000 ∧
    rEl1IdrFgt.sys.currentEl = .el2 ∧ rEl1IdrFgt.cpu.pc = 0x800400 ∧
    rEl1IdrFgt.sys.esrEl2 = esrForSysRegTrap .trbidrEl1 false (x 0) ∧
    rEl1IdrFgtOk.sys.currentEl = .el1 ∧
    rEl1IdrFgtOk.cpu.getReg (x 0) = 0x136 ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Nstb.sys.currentEl = .el3 ∧ rEl2Nstb.cpu.pc = 0x600400 ∧
    rEl1Sr2Undef.sys.currentEl = .el1 ∧
    rEl1Sr2Undef.cpu.pc = 0x400200 ∧
    rEl1Sr2Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Sr2Nv.sys.currentEl = .el2 ∧ rEl1Sr2Nv.cpu.pc = 0x800400 ∧
    rEl1Sr2Nv.sys.esrEl2 = esrForSysRegTrap .trbsrEl2 false (x 0) ∧
    rEl1Sr2WrNv.sys.currentEl = .el2 ∧
    rEl1Sr2WrNv.cpu.pc = 0x800400 ∧
    rEl1Sr2WrNv.sys.esrEl2 = esrForSysRegTrap .trbsrEl2 true (x 1) ∧
    rEl2Sr2Nstb.sys.currentEl = .el3 ∧
    rEl2Sr2Nstb.cpu.pc = 0x600400 ∧
    rEl2Sr2Nstb.sys.esrEl3 = esrForSysRegTrap .trbsrEl2 false (x 0) ∧
    rEl2Sr2Trbee.sys.currentEl = .el3 ∧
    rEl2Sr2Trbee.cpu.pc = 0x600400 ∧
    rEl2Sr2Trbee.sys.esrEl3 = esrForSysRegTrap .trbsrEl2 false (x 0) ∧
    rEl2Sr2Ok.sys.currentEl = .el2 ∧ rEl2Sr2Ok.cpu.pc = 0x2004 ∧
    rEl3Sr2Ok.sys.currentEl = .el3 ∧ rEl3Sr2Ok.cpu.pc = 0x2004 ∧
    rEl2Sr3Undef.sys.currentEl = .el2 ∧
    rEl2Sr3Undef.cpu.pc = 0x800200 ∧
    rEl2Sr3Undef.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3Sr3Ok.sys.currentEl = .el3 ∧ rEl3Sr3Ok.cpu.pc = 0x2004 := by
  native_decide
