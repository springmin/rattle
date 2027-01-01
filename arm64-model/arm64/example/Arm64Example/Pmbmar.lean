-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SPE_nVM: PMBMAR_EL1 profiling buffer memory attribute register,
    SH[9:8]/Attr[7:0] 0x3FF mask, EL0 UNDEFINED access, MDCR_EL3.EnPMS4
    bit 55 and NSPB/NSPBE traps, MDCR_EL2.E2PB traps, FGT2 HDFGRTR2/
    HDFGWTR2 nPMBMAR_EL1 bit 24 traps, EL3 direct access, and
    ID_AA64DFR2_EL1 SPE_nVM/SPE_EXC reporting. -/

def pmbmarState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (mdcr3 : UInt64 := mdcrEl3EnPms4Bit ||| ((1 : UInt64) <<< 12))
    (mdcr2 : UInt64 := (1 : UInt64) <<< 12)
    (hdfgrtr2 : UInt64 := 0x1DFFFFF) (hdfgwtr2 : UInt64 := 0x1F9FFBF)
    (security : SecurityState := .secure) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, mdcrEl3 := mdcr3, mdcrEl2 := mdcr2,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             security := security,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def pmbmarRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem pmbmar_constants_encodings_and_id :
    pmbmarWritableMask = 0x3FF ∧
    mdcrEl3EnPms4Bit = 0x80000000000000 ∧
    mdcrEl3NspbeBit = 0x800 ∧
    encode (.mrs (x 0) .pmbmarEl1) = 0xD5389AA0 ∧
    encode (.msr .pmbmarEl1 (x 1)) = 0xD5189AA1 ∧
    decode? 0xD5389AA0 = some (.mrs (x 0) .pmbmarEl1) ∧
    decode? 0xD5189AA1 = some (.msr .pmbmarEl1 (x 1)) ∧
    sysRegClass .pmbmarEl1 = .el1 ∧
    encode (.mrs (x 0) .idAa64Dfr2El1) = 0xD5380540 ∧
    decode? 0xD5380540 = some (.mrs (x 0) .idAa64Dfr2El1) ∧
    readSysReg ({} : MachineState) .idAa64Dfr2El1 = 0x0000000000110000 ∧
    ((({} : MachineState).idExt.idAa64Dfr2El1 >>> 20) &&& 0xF) = 1 ∧
    ((({} : MachineState).idExt.idAa64Dfr2El1 >>> 16) &&& 0xF) = 1 ∧
    Chip.neoverseN2.idExtRegs.idAa64Dfr2El1 = 0x0000000000110000 ∧
    Chip.cortexA53.idExtRegs.idAa64Dfr2El1 = 0 ∧
    fgt2DebugReadBit? .pmbmarEl1 = some 24 ∧
    fgt2DebugWriteBit? .pmbmarEl1 = some 24 := by
  native_decide

theorem pmbmar_register_mask_and_access_traps :
    let mW := writeSysReg ({} : MachineState) .pmbmarEl1
      0xFFFFFFFFFFFFFFFF
    let rd := encode (.mrs (x 0) .pmbmarEl1)
    let wr := encode (.msr .pmbmarEl1 (x 1))
    let mPrep := writeSysReg (pmbmarState .el1 rd 0) .pmbmarEl1 0x123
    let rEl1Ok := pmbmarRunWord mPrep
    let rEl0 := pmbmarRunWord (pmbmarState .el0 rd 0)
    let rWrEl1 := pmbmarRunWord (pmbmarState .el1 wr 0xFFFFFFFFFFFFFFFF)
    let rEnPms4Off := pmbmarRunWord (pmbmarState .el1 rd 0
      (mdcr3 := ((1 : UInt64) <<< 12)))
    let rNspb2 := pmbmarRunWord (pmbmarState .el1 rd 0
      (mdcr3 := mdcrEl3EnPms4Bit ||| ((2 : UInt64) <<< 12)))
    let rNspbeBad := pmbmarRunWord (pmbmarState .el1 rd 0
      (mdcr3 := mdcrEl3EnPms4Bit ||| ((1 : UInt64) <<< 12) |||
        mdcrEl3NspbeBit))
    let rE2pbOff := pmbmarRunWord (pmbmarState .el1 rd 0 (mdcr2 := 0))
    let rE2pb2 := pmbmarRunWord (pmbmarState .el1 rd 0
      (mdcr2 := (2 : UInt64) <<< 12))
    let rE2pb3 := pmbmarRunWord (pmbmarState .el1 rd 0
      (mdcr2 := (3 : UInt64) <<< 12))
    let rFgtTrap := pmbmarRunWord (pmbmarState .el1 rd 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rFgtOk := pmbmarRunWord (pmbmarState .el1 rd 0
      (scr := scrFgten2Bit) (hdfgrtr2 := (1 : UInt64) <<< 24))
    let rFgtWTrap := pmbmarRunWord (pmbmarState .el1 wr 0x55
      (scr := scrFgten2Bit) (hdfgwtr2 := 0))
    let rEl2Ok := pmbmarRunWord (pmbmarState .el2 rd 0)
    let rEl2EnPms4 := pmbmarRunWord (pmbmarState .el2 rd 0
      (mdcr3 := ((1 : UInt64) <<< 12)))
    let rEl2Nspb := pmbmarRunWord (pmbmarState .el2 rd 0
      (mdcr3 := mdcrEl3EnPms4Bit ||| ((2 : UInt64) <<< 12)))
    let rEl3Ok := pmbmarRunWord (pmbmarState .el3 rd 0 (mdcr3 := 0))
    let mEl3Prep := writeSysReg
      (pmbmarState .el3 rd 0 (mdcr3 := 0)) .pmbmarEl1 0x2A5
    let rEl3Rd := pmbmarRunWord mEl3Prep
    readSysReg mW .pmbmarEl1 = 0x3FF ∧
    (writeSysReg ({} : MachineState) .pmbmarEl1 0x2FF).sys.fgt2.pmbmarEl1 =
      0x2FF ∧
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1Ok.cpu.getReg (x 0) = 0x123 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rWrEl1.sys.currentEl = .el1 ∧ rWrEl1.cpu.pc = 0x2004 ∧
    rWrEl1.sys.fgt2.pmbmarEl1 = 0x3FF ∧
    rEnPms4Off.sys.currentEl = .el3 ∧ rEnPms4Off.cpu.pc = 0x600400 ∧
    rEnPms4Off.sys.esrEl3 = esrForSysRegTrap .pmbmarEl1 false (x 0) ∧
    rNspb2.sys.currentEl = .el3 ∧ rNspb2.cpu.pc = 0x600400 ∧
    rNspb2.sys.esrEl3 = esrForSysRegTrap .pmbmarEl1 false (x 0) ∧
    rNspbeBad.sys.currentEl = .el3 ∧ rNspbeBad.cpu.pc = 0x600400 ∧
    rNspbeBad.sys.esrEl3 = esrForSysRegTrap .pmbmarEl1 false (x 0) ∧
    rE2pbOff.sys.currentEl = .el2 ∧ rE2pbOff.cpu.pc = 0x800400 ∧
    rE2pbOff.sys.esrEl2 = esrForSysRegTrap .pmbmarEl1 false (x 0) ∧
    rE2pb2.sys.currentEl = .el2 ∧ rE2pb2.cpu.pc = 0x800400 ∧
    rE2pb3.sys.currentEl = .el1 ∧ rE2pb3.cpu.pc = 0x2004 ∧
    rFgtTrap.sys.currentEl = .el2 ∧ rFgtTrap.cpu.pc = 0x800400 ∧
    rFgtTrap.sys.esrEl2 = esrForSysRegTrap .pmbmarEl1 false (x 0) ∧
    rFgtOk.sys.currentEl = .el1 ∧ rFgtOk.cpu.pc = 0x2004 ∧
    rFgtWTrap.sys.currentEl = .el2 ∧ rFgtWTrap.cpu.pc = 0x800400 ∧
    rFgtWTrap.sys.esrEl2 = esrForSysRegTrap .pmbmarEl1 true (x 1) ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2EnPms4.sys.currentEl = .el3 ∧ rEl2EnPms4.cpu.pc = 0x600400 ∧
    rEl2Nspb.sys.currentEl = .el3 ∧ rEl2Nspb.cpu.pc = 0x600400 ∧
    rEl3Ok.sys.currentEl = .el3 ∧ rEl3Ok.cpu.pc = 0x2004 ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Rd.cpu.getReg (x 0) = 0x2A5 := by
  native_decide
