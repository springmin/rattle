-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SME SMPRI_EL1/SMPRIMAP_EL2 streaming-priority registers:
    encodings, writable masks, CPTR_EL3.ESM traps to EL3, HFGRTR/HFGWTR
    bit 54 traps for SMPRI_EL1 and NV2 VNCR redirect offset 0x1F8. -/

theorem smpri_encodings :
    encode (.mrs (x 0) .smpriEl1) = 0xD5381280 ∧
    encode (.msr .smpriEl1 (x 1)) = 0xD5181281 ∧
    encode (.mrs (x 0) .smprimapEl2) = 0xD53C12A0 ∧
    encode (.msr .smprimapEl2 (x 1)) = 0xD51C12A1 ∧
    decode? 0xD5381280 = some (.mrs (x 0) .smpriEl1) ∧
    decode? 0xD5181281 = some (.msr .smpriEl1 (x 1)) ∧
    decode? 0xD53C12A0 = some (.mrs (x 0) .smprimapEl2) ∧
    decode? 0xD51C12A1 = some (.msr .smprimapEl2 (x 1)) ∧
    sysRegClass .smpriEl1 = .el1 ∧
    sysRegClass .smprimapEl2 = .el2 := by
  decide +kernel

def smpriState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (cptr scr hcr hfgrtr hfgwtr : UInt64 := 0)
    (vncr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             cptrEl3 := cptr, scrEl3 := scr, hcrEl2 := hcr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def smpriRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def smpriBit54 : UInt64 := (1 : UInt64) <<< 54

theorem smpri_rw_masks :
    let pProg := (Memory.zero.write32 0x2000
        (encode (.msr .smpriEl1 (x 1)))).write32 0x2004
        (encode (.mrs (x 0) .smpriEl1))
    let pBase := smpriState .el1 0 0xFFFFFFFFFFFFFFFF cptrEl3EsmBit
    let ps0 := { pBase with cpu := { pBase.cpu with mem := pProg } }
    let ps1 := smpriRun ps0
    let ps2 := smpriRun ps1
    let mapProg := (Memory.zero.write32 0x2000
        (encode (.msr .smprimapEl2 (x 1)))).write32 0x2004
        (encode (.mrs (x 0) .smprimapEl2))
    let mb := smpriState .el2 0 0xFFFFFFFFFFFFFFFF cptrEl3EsmBit
    let ms0 := { mb with cpu := { mb.cpu with mem := mapProg } }
    let ms1 := smpriRun ms0
    let ms2 := smpriRun ms1
    ps1.sys.fgt2.smpriEl1 = 0xF ∧
    ps1.cpu.pc = 0x2004 ∧
    ps2.cpu.getReg (x 0) = 0xF ∧
    ps2.cpu.pc = 0x2008 ∧
    readSysReg ps1 .smpriEl1 = 0xF ∧
    ms1.sys.fgt2.smprimapEl2 = 0xFFFFFFFFFFFFFFFF ∧
    ms1.cpu.pc = 0x2004 ∧
    ms2.cpu.getReg (x 0) = 0xFFFFFFFFFFFFFFFF ∧
    ms2.cpu.pc = 0x2008 ∧
    ms2.sys.currentEl = .el2 := by
  native_decide

theorem smpri_esm_traps :
    let rd := encode (.mrs (x 0) .smpriEl1)
    let wr := encode (.msr .smprimapEl2 (x 1))
    let el1Trap := smpriRun (smpriState .el1 rd 0 0)
    let el2Trap := smpriRun (smpriState .el2 wr 0xAA 0)
    let el3Read := smpriRun (smpriState .el3 rd 0 0)
    let el3Write := smpriRun (smpriState .el3 wr 0x55 0)
    el1Trap.sys.currentEl = .el3 ∧
    el1Trap.cpu.pc = 0x600400 ∧
    el1Trap.sys.esrEl3 = esrForSysRegTrap .smpriEl1 false (x 0) ∧
    el2Trap.sys.currentEl = .el3 ∧
    el2Trap.cpu.pc = 0x600400 ∧
    el2Trap.sys.esrEl3 = esrForSysRegTrap .smprimapEl2 true (x 1) ∧
    el2Trap.sys.fgt2.smprimapEl2 = 0 ∧
    el3Read.sys.currentEl = .el3 ∧
    el3Read.cpu.pc = 0x2004 ∧
    el3Write.sys.currentEl = .el3 ∧
    el3Write.cpu.pc = 0x2004 ∧
    el3Write.sys.fgt2.smprimapEl2 = 0x55 := by
  native_decide

theorem smpri_fgt_and_nv2 :
    let rd := encode (.mrs (x 1) .smpriEl1)
    let wr := encode (.msr .smpriEl1 (x 1))
    let fgtRead := smpriRun (smpriState .el1 rd 0 cptrEl3EsmBit
      scrFgtenBit 0 smpriBit54 0)
    let fgtWrite := smpriRun (smpriState .el1 wr 0xAA cptrEl3EsmBit
      scrFgtenBit 0 0 smpriBit54)
    let nv : MachineState := { smpriState .el1 0 with
      sys := { (smpriState .el1 0).sys with
        hcrEl2 := hcrNvBit ||| hcrNv2Bit, vncrEl2 := 0x10000 } }
    fgtRead.sys.currentEl = .el2 ∧
    fgtRead.cpu.pc = 0x800400 ∧
    fgtRead.sys.esrEl2 = esrForSysRegTrap .smpriEl1 false (x 1) ∧
    fgtWrite.sys.currentEl = .el2 ∧
    fgtWrite.cpu.pc = 0x800400 ∧
    fgtWrite.sys.esrEl2 = esrForSysRegTrap .smpriEl1 true (x 1) ∧
    nv2RedirectOffset? nv .smprimapEl2 = some 0x1F8 ∧
    nv2RedirectAddress? nv .smprimapEl2 = some 0x101F8 := by
  native_decide
