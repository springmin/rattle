-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SPE_FDS: PMSDSFR_EL1 sampling data source filter register,
    PMSFCR_EL1.FDS bit 4, PMSIDR_EL1.FDS bit 7, MDCR_EL3.EnPMS3 bit 42
    and NSPB/NSPBE traps, MDCR_EL2.TPMS traps, FGT2 HDFGRTR2/HDFGWTR2
    nPMSDSFR_EL1 bit 19 traps, EL0 undefined access, EL3 direct access,
    NV2 NVMem[0x858] redirection, and data source filter evaluation. -/

def fdsState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) (vncr : UInt64 := 0)
    (mdcr3 : UInt64 := mdcrEl3EnPms3Bit ||| ((1 : UInt64) <<< 12))
    (mdcr2 : UInt64 := (1 : UInt64) <<< 12)
    (hdfgrtr2 : UInt64 := 0x1DFFFFF) (hdfgwtr2 : UInt64 := 0x1F9FFBF)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, vncrEl2 := vncr,
             mdcrEl3 := mdcr3, mdcrEl2 := mdcr2,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fdsRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem spefds_constants_encodings_and_mask :
    pmsdsfrWritableMask = 0xFFFFFFFFFFFFFFFF ∧
    mdcrEl3EnPms3Bit = 0x40000000000 ∧
    nv2PmsdsfrOffset = 0x858 ∧
    pmsfcrFdsBit = 0x10 ∧
    pmsidrValue = 0x384CF ∧
    pmsfcrWritableMask = 0x0007001F ∧
    encode (.mrs (x 0) .pmsdsfrEl1) = 0xD5389A80 ∧
    encode (.msr .pmsdsfrEl1 (x 1)) = 0xD5189A81 ∧
    decode? 0xD5389A80 = some (.mrs (x 0) .pmsdsfrEl1) ∧
    decode? 0xD5189A81 = some (.msr .pmsdsfrEl1 (x 1)) ∧
    sysRegClass .pmsdsfrEl1 = .el1 ∧
    fgt2DebugReadBit? .pmsdsfrEl1 = some 19 ∧
    fgt2DebugWriteBit? .pmsdsfrEl1 = some 19 ∧
    readSysReg (writeSysReg ({} : MachineState) .pmsdsfrEl1
      0xFFFFFFFFFFFFFFFF) .pmsdsfrEl1 = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .pmsfcrEl1
      0xFFFFFFFFFFFFFFFF) .pmsfcrEl1 = 0x0007001F := by
  native_decide

theorem spefds_access_traps_and_nv2 :
    let rd := encode (.mrs (x 0) .pmsdsfrEl1)
    let wr := encode (.msr .pmsdsfrEl1 (x 1))
    let mPrep := writeSysReg (fdsState .el1 rd 0) .pmsdsfrEl1 0x123
    let rEl1Ok := fdsRunWord mPrep
    let rEl0 := fdsRunWord (fdsState .el0 rd 0)
    let rEl1EnPms3Off := fdsRunWord (fdsState .el1 rd 0
      (mdcr3 := ((1 : UInt64) <<< 12)))
    let rEl1Nspb2 := fdsRunWord (fdsState .el1 rd 0
      (mdcr3 := mdcrEl3EnPms3Bit ||| ((2 : UInt64) <<< 12)))
    let rEl1NspbeBad := fdsRunWord (fdsState .el1 rd 0
      (mdcr3 := mdcrEl3EnPms3Bit ||| ((1 : UInt64) <<< 12) |||
        mdcrEl3NspbeBit))
    let rEl1Tpms := fdsRunWord (fdsState .el1 rd 0
      (mdcr2 := ((1 : UInt64) <<< 12) ||| mdcrEl2TpmsBit))
    let rEl1FgtTrap := fdsRunWord (fdsState .el1 rd 0
      (scr := scrFgten2Bit) (hdfgrtr2 := 0))
    let rEl1FgtOk := fdsRunWord (fdsState .el1 rd 0
      (scr := scrFgten2Bit) (hdfgrtr2 := (1 : UInt64) <<< 19))
    let rEl1FgtWTrap := fdsRunWord (fdsState .el1 wr 0x55
      (scr := scrFgten2Bit) (hdfgwtr2 := 0))
    let rEl2Ok := fdsRunWord (fdsState .el2 rd 0)
    let rEl2EnPms3 := fdsRunWord (fdsState .el2 rd 0
      (mdcr3 := ((1 : UInt64) <<< 12)))
    let rEl3Ok := fdsRunWord (fdsState .el3 rd 0 (mdcr3 := 0))
    let mEl3Prep := writeSysReg
      (fdsState .el3 rd 0 (mdcr3 := 0)) .pmsdsfrEl1 0xABCD
    let rEl3Rd := fdsRunWord mEl3Prep
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let nv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let mem := Memory.zero.write64 0x100858 0x1122334455667788
    let mNv5 := fdsState .el1 0 (hcr := nv5) (vncr := 0x100000)
      (mem := mem)
    let rNv5Rd := fdsRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rd } }
    let mNv5W := fdsState .el1 0 0x77 (hcr := nv5)
      (vncr := 0x100000) (mem := mem)
    let rNv5Wr := fdsRunWord { mNv5W with cpu := { mNv5W.cpu with
      mem := mNv5W.cpu.mem.write32 0x2000 wr } }
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1Ok.cpu.getReg (x 0) = 0x123 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1EnPms3Off.sys.currentEl = .el3 ∧
    rEl1EnPms3Off.cpu.pc = 0x600400 ∧
    rEl1EnPms3Off.sys.esrEl3 =
      esrForSysRegTrap .pmsdsfrEl1 false (x 0) ∧
    rEl1Nspb2.sys.currentEl = .el3 ∧ rEl1Nspb2.cpu.pc = 0x600400 ∧
    rEl1Nspb2.sys.esrEl3 = esrForSysRegTrap .pmsdsfrEl1 false (x 0) ∧
    rEl1NspbeBad.sys.currentEl = .el3 ∧ rEl1NspbeBad.cpu.pc = 0x600400 ∧
    rEl1NspbeBad.sys.esrEl3 = esrForSysRegTrap .pmsdsfrEl1 false (x 0) ∧
    rEl1Tpms.sys.currentEl = .el2 ∧ rEl1Tpms.cpu.pc = 0x800400 ∧
    rEl1Tpms.sys.esrEl2 = esrForSysRegTrap .pmsdsfrEl1 false (x 0) ∧
    rEl1FgtTrap.sys.currentEl = .el2 ∧ rEl1FgtTrap.cpu.pc = 0x800400 ∧
    rEl1FgtTrap.sys.esrEl2 = esrForSysRegTrap .pmsdsfrEl1 false (x 0) ∧
    rEl1FgtOk.sys.currentEl = .el1 ∧ rEl1FgtOk.cpu.pc = 0x2004 ∧
    rEl1FgtWTrap.sys.currentEl = .el2 ∧ rEl1FgtWTrap.cpu.pc = 0x800400 ∧
    rEl1FgtWTrap.sys.esrEl2 = esrForSysRegTrap .pmsdsfrEl1 true (x 1) ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2EnPms3.sys.currentEl = .el3 ∧ rEl2EnPms3.cpu.pc = 0x600400 ∧
    rEl3Ok.sys.currentEl = .el3 ∧ rEl3Ok.cpu.pc = 0x2004 ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Rd.cpu.getReg (x 0) = 0xABCD ∧
    nv2RedirectOffset? mNv5 .pmsdsfrEl1 = some 0x858 ∧
    nv2RedirectOffset? (fdsState .el1 0 (hcr := nv7)) .pmsdsfrEl1 =
      some 0x858 ∧
    nv2RedirectAddress? mNv5 .pmsdsfrEl1 = some 0x100858 ∧
    rNv5Rd.sys.currentEl = .el1 ∧ rNv5Rd.cpu.pc = 0x2004 ∧
    rNv5Rd.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rNv5Wr.sys.currentEl = .el1 ∧ rNv5Wr.cpu.pc = 0x2004 ∧
    rNv5Wr.cpu.mem.read64 0x100858 = 0x77 ∧
    rNv5Wr.sys.fgt2.pmsdsfrEl1 = 0 := by
  native_decide

theorem spefds_data_source_filter :
    let m0 := fdsState .el1 0
    let mFds := writeSysReg (writeSysReg m0 .pmsfcrEl1 0x10)
      .pmsdsfrEl1 (((1 : UInt64) <<< 5) ||| ((1 : UInt64) <<< 63))
    let mOff := writeSysReg m0 .pmsdsfrEl1 0
    speDataSourceAccepted m0 5 = true ∧
    speDataSourceAccepted mFds 5 = true ∧
    speDataSourceAccepted mFds 6 = false ∧
    speDataSourceAccepted mFds 63 = true ∧
    speDataSourceAccepted mFds 0x45 = true ∧
    speDataSourceAccepted mFds 0x46 = false ∧
    speDataSourceAccepted mOff 5 = true := by
  native_decide
