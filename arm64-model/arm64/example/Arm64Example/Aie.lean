-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_AIE extended attribute indirection: MAIR2_EL1/EL2/EL3 and
    AMAIR2_EL1/EL2/EL3 plus the EL12 VHE aliases, SCR_EL3.AIEn and
    TCR2/TCR_EL3.AIE controls, TVM/TRVM and FGT read/write traps at bits
    62/63, FGWTE3_EL3 write traps at bits 10/4, NV2 redirection to NVMem
    offsets 0x280/0x288, 4-bit AttrIndx selection from descriptor bit 59 or
    D128 bits [5:2], and MAIR2 byte selection. -/

def aieState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0) (hcrx : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (fgwte3 : UInt64 := 0) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, hcrxEl2 := hcrx,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr, fgwte3El3 := fgwte3,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def aieRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem aie_constants_encodings_and_traps :
    scrAienBit = 0x400000000000 ∧
    tcr2AieBit = 0x10 ∧
    tcr3AieBit = 0x2000000000 ∧
    nv2Mair2El1Offset = 0x280 ∧
    nv2Amair2El1Offset = 0x288 ∧
    tcr2WritableMask = 0xC83F ∧
    encode (.mrs (x 0) .mair2El1) = 0xD538A220 ∧
    encode (.msr .mair2El1 (x 1)) = 0xD518A221 ∧
    encode (.mrs (x 0) .mair2El2) = 0xD53CA120 ∧
    encode (.msr .mair2El2 (x 1)) = 0xD51CA121 ∧
    encode (.mrs (x 0) .mair2El3) = 0xD53EA120 ∧
    encode (.msr .mair2El3 (x 1)) = 0xD51EA121 ∧
    encode (.mrs (x 0) .mair2El12) = 0xD53DA220 ∧
    encode (.msr .mair2El12 (x 1)) = 0xD51DA221 ∧
    encode (.mrs (x 0) .amair2El1) = 0xD538A320 ∧
    encode (.msr .amair2El1 (x 1)) = 0xD518A321 ∧
    encode (.mrs (x 0) .amair2El2) = 0xD53CA320 ∧
    encode (.msr .amair2El2 (x 1)) = 0xD51CA321 ∧
    encode (.mrs (x 0) .amair2El3) = 0xD53EA320 ∧
    encode (.msr .amair2El3 (x 1)) = 0xD51EA321 ∧
    encode (.mrs (x 0) .amair2El12) = 0xD53DA320 ∧
    encode (.msr .amair2El12 (x 1)) = 0xD51DA321 ∧
    decode? 0xD538A220 = some (.mrs (x 0) .mair2El1) ∧
    decode? 0xD51CA121 = some (.msr .mair2El2 (x 1)) ∧
    decode? 0xD53EA120 = some (.mrs (x 0) .mair2El3) ∧
    decode? 0xD53DA220 = some (.mrs (x 0) .mair2El12) ∧
    decode? 0xD538A320 = some (.mrs (x 0) .amair2El1) ∧
    decode? 0xD51CA321 = some (.msr .amair2El2 (x 1)) ∧
    decode? 0xD53EA320 = some (.mrs (x 0) .amair2El3) ∧
    decode? 0xD51DA321 = some (.msr .amair2El12 (x 1)) ∧
    sysRegClass .mair2El1 = .el1 ∧ sysRegClass .amair2El1 = .el1 ∧
    sysRegClass .mair2El2 = .el2 ∧ sysRegClass .amair2El2 = .el2 ∧
    sysRegClass .mair2El12 = .el2 ∧ sysRegClass .amair2El12 = .el2 ∧
    sysRegClass .mair2El3 = .el3 ∧ sysRegClass .amair2El3 = .el3 ∧
    fgtReadBit? .mair2El1 = some 62 ∧ fgtWriteBit? .mair2El1 = some 62 ∧
    fgtReadBit? .amair2El1 = some 63 ∧ fgtWriteBit? .amair2El1 = some 63 ∧
    fgtReadBit? .mair2El2 = none ∧ fgtReadBit? .mair2El12 = none ∧
    fgtReadBit? .mair2El3 = none ∧
    readSysReg ({} : MachineState) .idAa64Mmfr3El1 =
      0x0000001111111100 ∧
    ((({} : MachineState).sys.fgt2.s1pie.idAa64Mmfr3El1 >>> 24) &&& 0xF) = 1 := by
  native_decide

theorem aie_register_rw_and_vhe_aliases :
    let m1 := writeSysReg (aieState .el1 0) .mair2El1
      0x1122334455667788
    let mA1 := writeSysReg m1 .amair2El1 0x8877665544332211
    let host := aieState .el2 0 (hcr := hcrE2hBit)
    let wHostEl1 := writeSysReg host .mair2El1 0xAABBCCDDEEFF0011
    let wHostAw := writeSysReg host .amair2El1 0x0102030405060708
    let nonHost := aieState .el2 0
    let wNonHost := writeSysReg nonHost .mair2El1 0x55
    let el3Pub := aieState .el3 0
    let wEl3El2 := writeSysReg el3Pub .mair2El2 0x1234
    let wEl3El3 := writeSysReg el3Pub .mair2El3 0x5678
    let wEl3A3 := writeSysReg el3Pub .amair2El3 0x9ABC
    let el3Host := aieState .el3 0 (hcr := hcrE2hBit)
    let wEl3El12 := writeSysReg
      (writeSysReg el3Host .mair2El12 0xCAFE) .amair2El12 0xBEEF
    let el2Host := aieState .el2 0 (hcr := hcrE2hBit)
    let wEl2El12 := writeSysReg el2Host .mair2El12 0x7777
    readSysReg m1 .mair2El1 = 0x1122334455667788 ∧
    readSysReg mA1 .amair2El1 = 0x8877665544332211 ∧
    readSysReg host .mair2El1 = 0 ∧
    wHostEl1.sys.fgt2.mair2El2 = 0xAABBCCDDEEFF0011 ∧
    wHostEl1.sys.fgt2.mair2El1 = 0 ∧
    readSysReg wHostEl1 .mair2El1 = 0xAABBCCDDEEFF0011 ∧
    readSysReg wHostEl1 .mair2El2 = 0xAABBCCDDEEFF0011 ∧
    wHostAw.sys.fgt2.amair2El2 = 0x0102030405060708 ∧
    wHostAw.sys.fgt2.amair2El1 = 0 ∧
    wNonHost.sys.fgt2.mair2El1 = 0x55 ∧
    wNonHost.sys.fgt2.mair2El2 = 0 ∧
    readSysReg wNonHost .mair2El1 = 0x55 ∧
    wEl3El2.sys.fgt2.mair2El2 = 0x1234 ∧
    readSysReg wEl3El2 .mair2El2 = 0x1234 ∧
    wEl3El3.sys.fgt2.mair2El3 = 0x5678 ∧
    readSysReg wEl3El3 .mair2El3 = 0x5678 ∧
    wEl3A3.sys.fgt2.amair2El3 = 0x9ABC ∧
    wEl3El12.sys.fgt2.mair2El1 = 0xCAFE ∧
    wEl3El12.sys.fgt2.amair2El1 = 0xBEEF ∧
    readSysReg wEl3El12 .mair2El12 = 0xCAFE ∧
    wEl2El12.sys.fgt2.mair2El1 = 0x7777 ∧
    readSysReg wEl2El12 .mair2El12 = 0x7777 ∧
    readSysReg wEl2El12 .mair2El1 = 0 := by
  native_decide

theorem aie_controls_and_d128_res1 :
    let mk (scr hcrx tcr : UInt64) : MachineState :=
      { sys := { scrEl3 := scr, hcrxEl2 := hcrx,
                 fgt2 := { s1pie := { tcr2El1 := tcr } } } }
    let base := scrTcr2enBit ||| scrAienBit ||| scrHxenBit ||| hcrxTcr2enBit
    aieEnabledEl1 (mk base hcrxTcr2enBit tcr2AieBit) = true ∧
    aieEnabledEl1 (mk (scrTcr2enBit ||| scrHxenBit ||| hcrxTcr2enBit)
      hcrxTcr2enBit tcr2AieBit) = false ∧
    aieEnabledEl1 (mk base hcrxTcr2enBit 0) = false ∧
    aieEnabledEl1 (mk base 0 tcr2AieBit) = false ∧
    effectiveTcr2El1 (mk base hcrxTcr2enBit tcr2AieBit) = 0x10 ∧
    effectiveTcr2El1 (mk base hcrxTcr2enBit tcr2D128Bit) =
      (tcr2D128Bit ||| tcr2AieBit ||| tcr2PieBit) ∧
    aieEnabledEl1 (mk base hcrxTcr2enBit tcr2D128Bit) = true ∧
    aieEnabledEl2 (mk base 0 tcr2AieBit) = false ∧
    aieEnabledEl2
      { sys := { scrEl3 := scrTcr2enBit ||| scrAienBit,
                 fgt2 := { s1pie := { tcr2El2 := tcr2AieBit } } } } = true ∧
    effectiveTcr2El2
      { sys := { scrEl3 := scrTcr2enBit,
                 fgt2 := { s1pie := { tcr2El2 := tcr2D128Bit } } } } =
      (tcr2D128Bit ||| tcr2AieBit ||| tcr2PieBit) ∧
    aieEnabledEl3 { sys := { tcrEl3 := tcr3AieBit } } = true ∧
    aieEnabledEl3 { sys := { tcrEl3 := 0 } } = false ∧
    let tcr2On := mk (scrTcr2enBit ||| scrHxenBit) hcrxTcr2enBit 0
    readSysReg (writeSysReg tcr2On .tcr2El1
      0xFFFFFFFFFFFFFFFF) .tcr2El1 = 0xC83E ∧
    readSysReg (writeSysReg ({} : MachineState) .tcrEl3
      tcr3AieBit) .tcrEl3 = tcr3AieBit := by
  native_decide

theorem aie_trap_and_undefined_rules :
    let rd1 := encode (.mrs (x 0) .mair2El1)
    let wr1 := encode (.msr .mair2El1 (x 1))
    let rd2 := encode (.mrs (x 0) .mair2El2)
    let rd12 := encode (.mrs (x 0) .mair2El12)
    let wr12 := encode (.msr .mair2El12 (x 1))
    let rd3 := encode (.mrs (x 0) .mair2El3)
    let en := scrAienBit
    -- EL0 is always UNDEFINED.
    let rEl0 := aieRunWord (aieState .el0 rd1 0 (scr := en))
    -- EL1 TRVM/TVM traps to EL2.
    let rTrvm := aieRunWord (aieState .el1 rd1 0
      (hcr := hcrTrvmBit) (scr := en))
    let rTvm := aieRunWord (aieState .el1 wr1 0x99
      (hcr := hcrTvmBit) (scr := en))
    let rTrvmOk := aieRunWord (aieState .el1 rd1 0
      (hcr := hcrTvmBit) (scr := en))
    -- SCR_EL3.AIEn=0 traps EL1 and EL2 accesses to EL3.
    let rAienEl1 := aieRunWord (aieState .el1 rd1 0)
    let rAienEl2 := aieRunWord (aieState .el2 rd1 0)
    let rAienEl2W := aieRunWord (aieState .el2 (encode (.msr .mair2El2 (x 1)))
      0x55)
    -- EL2 host reads/writes MAIR2_EL2 via the EL1 name.
    let rHostRd := aieRunWord (aieState .el2 rd1 0
      (hcr := hcrE2hBit) (scr := en))
    -- EL2 MAIR2_EL12 access needs ELIsInHost(EL2); undefined otherwise.
    let rEl2El12Undef := aieRunWord (aieState .el2 rd12 0)
    let rEl2El12NoHost := aieRunWord (aieState .el2 wr12 0x33)
    let rEl2El12Trap := aieRunWord (aieState .el2 wr12 0x33
      (hcr := hcrE2hBit))
    -- EL3 MAIR2_EL12 access requires E2H=1; otherwise undefined.
    let rEl3El12Undef := aieRunWord (aieState .el3 rd12 0)
    let rEl3El12Ok := aieRunWord (aieState .el3 wr12 0x44
      (hcr := hcrE2hBit))
    -- EL1 MAIR2_EL2 access: trap when NVx bit 0 set, else undefined.
    let rEl1El2Undef := aieRunWord (aieState .el1 rd2 0 (scr := en))
    let rEl1El2NvTrap := aieRunWord (aieState .el1 rd2 0
      (hcr := hcrNvBit) (scr := en))
    -- EL1 MAIR2_EL3 and EL2 MAIR2_EL3 are undefined.
    let rEl1El3Undef := aieRunWord (aieState .el1 rd3 0 (scr := en))
    let rEl2El3Undef := aieRunWord (aieState .el2 rd3 0 (scr := en))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rTrvm.sys.currentEl = .el2 ∧ rTrvm.cpu.pc = 0x800400 ∧
    rTrvm.sys.esrEl2 = esrForSysRegTrap .mair2El1 false (x 0) ∧
    rTvm.sys.currentEl = .el2 ∧ rTvm.cpu.pc = 0x800400 ∧
    rTvm.sys.esrEl2 = esrForSysRegTrap .mair2El1 true (x 1) ∧
    rTrvmOk.sys.currentEl = .el1 ∧ rTrvmOk.cpu.pc = 0x2004 ∧
    rAienEl1.sys.currentEl = .el3 ∧ rAienEl1.cpu.pc = 0x600400 ∧
    rAienEl1.sys.esrEl3 = esrForSysRegTrap .mair2El1 false (x 0) ∧
    rAienEl2.sys.currentEl = .el3 ∧ rAienEl2.cpu.pc = 0x600400 ∧
    rAienEl2.sys.esrEl3 = esrForSysRegTrap .mair2El1 false (x 0) ∧
    rAienEl2W.sys.currentEl = .el3 ∧
    rAienEl2W.sys.esrEl3 = esrForSysRegTrap .mair2El2 true (x 1) ∧
    rHostRd.sys.currentEl = .el2 ∧ rHostRd.cpu.pc = 0x2004 ∧
    rEl2El12Undef.sys.currentEl = .el2 ∧
    rEl2El12Undef.cpu.pc = 0x800200 ∧
    rEl2El12Undef.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2El12NoHost.sys.currentEl = .el2 ∧
    rEl2El12NoHost.cpu.pc = 0x800200 ∧
    rEl2El12NoHost.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2El12Trap.sys.currentEl = .el3 ∧ rEl2El12Trap.cpu.pc = 0x600400 ∧
    rEl2El12Trap.sys.esrEl3 = esrForSysRegTrap .mair2El12 true (x 1) ∧
    rEl3El12Undef.sys.currentEl = .el3 ∧
    rEl3El12Undef.cpu.pc = 0x600200 ∧
    rEl3El12Undef.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3El12Ok.sys.currentEl = .el3 ∧ rEl3El12Ok.cpu.pc = 0x2004 ∧
    rEl3El12Ok.sys.fgt2.mair2El1 = 0x44 ∧
    rEl1El2Undef.sys.currentEl = .el1 ∧
    rEl1El2Undef.cpu.pc = 0x400200 ∧
    rEl1El2Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2NvTrap.sys.currentEl = .el2 ∧
    rEl1El2NvTrap.cpu.pc = 0x800400 ∧
    rEl1El2NvTrap.sys.esrEl2 = esrForSysRegTrap .mair2El2 false (x 0) ∧
    rEl1El3Undef.sys.currentEl = .el1 ∧
    rEl1El3Undef.cpu.pc = 0x400200 ∧
    rEl1El3Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2El3Undef.sys.currentEl = .el2 ∧
    rEl2El3Undef.cpu.pc = 0x800200 ∧
    rEl2El3Undef.sys.esrEl2 = esrForUndefinedInstruction := by
  native_decide

theorem aie_fgt_and_fgwte3_traps :
    let rd1 := encode (.mrs (x 0) .mair2El1)
    let wr1 := encode (.msr .mair2El1 (x 1))
    let rdAw := encode (.mrs (x 0) .amair2El1)
    let wrAw := encode (.msr .amair2El1 (x 1))
    let fgtR := (1 : UInt64) <<< 62
    let rFgtMair := aieRunWord (aieState .el1 rd1 0
      (scr := scrAienBit ||| scrFgtenBit) (hfgrtr := fgtR))
    let rFgtMairNo := aieRunWord (aieState .el1 rd1 0
      (scr := scrAienBit ||| scrFgtenBit))
    let rFgtMairW := aieRunWord (aieState .el1 wr1 0x11
      (scr := scrAienBit ||| scrFgtenBit) (hfgwtr := fgtR))
    let rFgtAw := aieRunWord (aieState .el1 rdAw 0
      (scr := scrAienBit ||| scrFgtenBit) (hfgrtr := (1 : UInt64) <<< 63))
    let rFgtAwW := aieRunWord (aieState .el1 wrAw 0x22
      (scr := scrAienBit ||| scrFgtenBit) (hfgwtr := (1 : UInt64) <<< 63))
    -- FGT EL2 trap wins over SCR_EL3.AIEn trap to EL3.
    let rFgtOverAien := aieRunWord (aieState .el1 rd1 0
      (scr := scrFgtenBit) (hfgrtr := fgtR))
    -- FGWTE3_EL3 write traps at bits 10 (MAIR2_EL3) and 4 (AMAIR2_EL3).
    let rW3Trap := aieRunWord (aieState .el3
      (encode (.msr .mair2El3 (x 1))) 0x99
      (fgwte3 := (1 : UInt64) <<< 10))
    let rW3Ok := aieRunWord (aieState .el3
      (encode (.msr .mair2El3 (x 1))) 0x99
      (fgwte3 := (1 : UInt64) <<< 4))
    let rAw3Trap := aieRunWord (aieState .el3
      (encode (.msr .amair2El3 (x 1))) 0x77
      (fgwte3 := (1 : UInt64) <<< 4))
    let rRd3Ok := aieRunWord (aieState .el3
      (encode (.mrs (x 0) .mair2El3)) 0
      (fgwte3 := (1 : UInt64) <<< 10))
    let rW2Ok := aieRunWord (aieState .el3
      (encode (.msr .mair2El2 (x 1))) 0x66
      (fgwte3 := (1 : UInt64) <<< 10))
    rFgtMair.sys.currentEl = .el2 ∧ rFgtMair.cpu.pc = 0x800400 ∧
    rFgtMair.sys.esrEl2 = esrForSysRegTrap .mair2El1 false (x 0) ∧
    rFgtMairNo.sys.currentEl = .el1 ∧ rFgtMairNo.cpu.pc = 0x2004 ∧
    rFgtMairW.sys.currentEl = .el2 ∧
    rFgtMairW.sys.esrEl2 = esrForSysRegTrap .mair2El1 true (x 1) ∧
    rFgtMairW.sys.fgt2.mair2El1 = 0 ∧
    rFgtAw.sys.currentEl = .el2 ∧
    rFgtAw.sys.esrEl2 = esrForSysRegTrap .amair2El1 false (x 0) ∧
    rFgtAwW.sys.currentEl = .el2 ∧
    rFgtAwW.sys.esrEl2 = esrForSysRegTrap .amair2El1 true (x 1) ∧
    rFgtOverAien.sys.currentEl = .el2 ∧
    rFgtOverAien.sys.esrEl2 = esrForSysRegTrap .mair2El1 false (x 0) ∧
    rW3Trap.sys.currentEl = .el3 ∧ rW3Trap.cpu.pc = 0x600400 ∧
    rW3Trap.sys.elrEl3 = 0x2004 ∧
    rW3Trap.sys.esrEl3 = esrForSysRegTrap .mair2El3 true (x 1) ∧
    rW3Trap.sys.fgt2.mair2El3 = 0 ∧
    rW3Ok.sys.currentEl = .el3 ∧ rW3Ok.cpu.pc = 0x2004 ∧
    rW3Ok.sys.fgt2.mair2El3 = 0x99 ∧
    rAw3Trap.sys.currentEl = .el3 ∧ rAw3Trap.cpu.pc = 0x600400 ∧
    rAw3Trap.sys.esrEl3 = esrForSysRegTrap .amair2El3 true (x 1) ∧
    rAw3Trap.sys.fgt2.amair2El3 = 0 ∧
    rRd3Ok.sys.currentEl = .el3 ∧ rRd3Ok.cpu.pc = 0x2004 ∧
    rW2Ok.sys.currentEl = .el3 ∧ rW2Ok.cpu.pc = 0x2004 ∧
    rW2Ok.sys.fgt2.mair2El2 = 0x66 := by
  native_decide

theorem aie_nv2_redirection :
    let rd1 := encode (.mrs (x 0) .mair2El1)
    let wr1 := encode (.msr .mair2El1 (x 1))
    let rdAw := encode (.mrs (x 0) .amair2El1)
    let wrAw := encode (.msr .amair2El1 (x 1))
    let rd12 := encode (.mrs (x 0) .mair2El12)
    let wr12 := encode (.msr .mair2El12 (x 1))
    let rd2 := encode (.mrs (x 0) .mair2El2)
    let nv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let mem := (Memory.zero.write64 0x100280 0x1122334455667788).write64
      0x100288 0xAABBCCDDEEFF0011
    let mNv7 := aieState .el1 0 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let rMair := aieRunWord { mNv7 with cpu := { mNv7.cpu with
      mem := mNv7.cpu.mem.write32 0x2000 rd1 } }
    let rAw := aieRunWord { mNv7 with cpu := { mNv7.cpu with
      mem := mNv7.cpu.mem.write32 0x2000 rdAw } }
    let mNv7W := aieState .el1 0 0x55 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let mNv7AwW := aieState .el1 0 0x66 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let rMairW := aieRunWord { mNv7W with cpu := { mNv7W.cpu with
      mem := mNv7W.cpu.mem.write32 0x2000 wr1 } }
    let rAwW := aieRunWord { mNv7AwW with cpu := { mNv7AwW.cpu with
      mem := mNv7AwW.cpu.mem.write32 0x2000 wrAw } }
    let mNv5 := aieState .el1 0 (hcr := nv5) (vncr := 0x100000)
      (mem := mem)
    let rEl12 := aieRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rd12 } }
    let mNv5W := aieState .el1 0 0x77 (hcr := nv5) (vncr := 0x100000)
      (mem := mem)
    let rEl12W := aieRunWord { mNv5W with cpu := { mNv5W.cpu with
      mem := mNv5W.cpu.mem.write32 0x2000 wr12 } }
    let rNv5El1 := aieRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rd1 } }
    let rEl12Nv7 := aieRunWord (aieState .el1 rd12 0
      (hcr := nv7) (scr := scrAienBit) (vncr := 0x100000))
    let rEl2NvTrap := aieRunWord (aieState .el1 rd2 0
      (hcr := nv7) (scr := scrAienBit))
    nv2RedirectOffset? mNv7 .mair2El1 = some 0x280 ∧
    nv2RedirectOffset? mNv7 .amair2El1 = some 0x288 ∧
    nv2RedirectOffset? mNv7 .mair2El12 = none ∧
    nv2RedirectOffset? mNv5 .mair2El1 = none ∧
    nv2RedirectOffset? mNv5 .mair2El12 = some 0x280 ∧
    nv2RedirectOffset? mNv5 .amair2El12 = some 0x288 ∧
    nv2RedirectAddress? mNv7 .mair2El1 = some 0x100280 ∧
    nv2RedirectAddress? mNv5 .mair2El12 = some 0x100280 ∧
    rMair.sys.currentEl = .el1 ∧ rMair.cpu.pc = 0x2004 ∧
    rMair.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rAw.cpu.getReg (x 0) = 0xAABBCCDDEEFF0011 ∧
    rMairW.cpu.mem.read64 0x100280 = 0x55 ∧
    rMairW.sys.fgt2.mair2El1 = 0 ∧
    rAwW.cpu.mem.read64 0x100288 = 0x66 ∧
    rAwW.sys.fgt2.amair2El1 = 0 ∧
    rEl12.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl12W.cpu.mem.read64 0x100280 = 0x77 ∧
    rNv5El1.cpu.getReg (x 0) = 0 ∧
    rEl12Nv7.sys.currentEl = .el2 ∧
    rEl12Nv7.sys.esrEl2 = esrForSysRegTrap .mair2El12 false (x 0) ∧
    rEl2NvTrap.sys.currentEl = .el2 ∧
    rEl2NvTrap.sys.esrEl2 = esrForSysRegTrap .mair2El2 false (x 0) := by
  native_decide

def aieAttr (kind : MemKind) (inner outer : MemCacheType := .nonCacheable)
    (sh : UInt64 := 0) (tagged : Bool := false) : EffectiveMemAttrs :=
  { kind := kind, inner := inner, outer := outer,
    shareability := sh, tagged := tagged }

theorem aie_attr_decode :
    mairAttrByteAie 0x1122334455667788 0xAABBCCDDEEFF0011 0 = 0x88 ∧
    mairAttrByteAie 0x1122334455667788 0xAABBCCDDEEFF0011 8 = 0x11 ∧
    mairAttrByteAie 0x1122334455667788 0xAABBCCDDEEFF0011 15 = 0xAA ∧
    let nc := aieAttr .normal .nonCacheable .nonCacheable
    let wb := aieAttr .normal .writeBack .writeBack
    let dev := aieAttr .device
    let descHi := ((3 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 59) |||
      ((2 : UInt64) <<< 8)
    let s1Desc := ((3 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 59)
    let s2Wb := ((0b1111 : UInt64) <<< 2)
    decodeStage1MemAttrsAie 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) true descHi =
      aieAttr .normal .nonCacheable .nonCacheable 2 ∧
    decodeStage1MemAttrsAie 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) false descHi =
      aieAttr .normal .writeBack .writeBack 2 ∧
    decodeStage1MemAttrsAie 0xFFFFFFFFFFFFFFFF 0 true ((1 : UInt64) <<< 59) = dev ∧
    decodeStage1MemAttrsAie 0xFFFFFFFFFFFFFFFF ((0xF0 : UInt64) <<< 56) true
      (((7 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 59)) =
      aieAttr .normal .writeBack .writeBack 0 true ∧
    combineStage1Stage2AttrsAie 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) 0 s1Desc s2Wb false false =
      wb ∧
    combineStage1Stage2AttrsAie 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) 0 s1Desc s2Wb true false =
      nc ∧
    decodeStage1MemAttrsAieD128 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) true
      (((3 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 5)) = nc ∧
    decodeStage1MemAttrsAieD128 0xFFFFFFFFFFFFFFFF ((0x44 : UInt64) <<< 24) false
      (((3 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 5)) = wb ∧
    decodeStage1MemAttrsAieD128 0xFFFFFFFFFFFFFFFF ((0xF0 : UInt64) <<< 56) true
      ((0xF : UInt64) <<< 2) =
      aieAttr .normal .writeBack .writeBack 0 true := by
  decide +kernel
