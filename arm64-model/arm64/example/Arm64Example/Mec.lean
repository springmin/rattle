-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MEC Memory Encryption Contexts: MECID_P0/A0/P1/A1_EL2,
    VMECID_P/A_EL2, MECID_RL_A_EL3 and read-only MECIDR_EL2 encodings and
    masks, Realm-only EL2 access with SCR_EL3.MECEn trap to EL3, EL1/EL0
    undefined access, FGWTE3_EL3.MECID_RL_A_EL3 write trap, SCTLR2_EL2/EL3
    EMEC and TCR2_EL2 AMEC0/1 controls, and stage-1/stage-2 MECID output,
    disabled-output, table-walk and AMEC translation-fault helpers. -/

def mecState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0)
    (security : SecurityState := .root) (fgwte3 : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, security := security,
             fgwte3El3 := fgwte3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def mecRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem mec_constants_and_encodings :
    scrMecenBit = 0x2000000000000 ∧
    sctlr2EmecBit = 2 ∧
    sctlr2El2WritableMask = 0x1FC2 ∧
    sctlr2El3WritableMask = 0x1F82 ∧
    tcr2Amec0Bit = 0x1000 ∧
    tcr2Amec1Bit = 0x2000 ∧
    tcr2El2WritableMask = 0xF83F ∧
    tcrEl2A1Bit = 0x400000 ∧
    mecidWritableMask = 0xFFFF ∧
    mecidrEl2Widthm1 = 0xF ∧
    mecidrEl2Value = 0xF ∧
    defaultMecid = 0 ∧
    encode (.mrs (x 0) .mecidP0El2) = 0xD53CA800 ∧
    encode (.msr .mecidP0El2 (x 1)) = 0xD51CA801 ∧
    encode (.mrs (x 0) .mecidA0El2) = 0xD53CA820 ∧
    encode (.msr .mecidA0El2 (x 1)) = 0xD51CA821 ∧
    encode (.mrs (x 0) .mecidP1El2) = 0xD53CA840 ∧
    encode (.msr .mecidP1El2 (x 1)) = 0xD51CA841 ∧
    encode (.mrs (x 0) .mecidA1El2) = 0xD53CA860 ∧
    encode (.msr .mecidA1El2 (x 1)) = 0xD51CA861 ∧
    encode (.mrs (x 0) .mecidrEl2) = 0xD53CA8E0 ∧
    encode (.mrs (x 0) .vmecidPEl2) = 0xD53CA900 ∧
    encode (.msr .vmecidPEl2 (x 1)) = 0xD51CA901 ∧
    encode (.mrs (x 0) .vmecidAEl2) = 0xD53CA920 ∧
    encode (.msr .vmecidAEl2 (x 1)) = 0xD51CA921 ∧
    encode (.mrs (x 0) .mecidRlAEl3) = 0xD53EAA20 ∧
    encode (.msr .mecidRlAEl3 (x 1)) = 0xD51EAA21 ∧
    decode? 0xD53CA800 = some (.mrs (x 0) .mecidP0El2) ∧
    decode? 0xD51CA821 = some (.msr .mecidA0El2 (x 1)) ∧
    decode? 0xD53CA840 = some (.mrs (x 0) .mecidP1El2) ∧
    decode? 0xD51CA861 = some (.msr .mecidA1El2 (x 1)) ∧
    decode? 0xD53CA8E0 = some (.mrs (x 0) .mecidrEl2) ∧
    decode? 0xD53CA900 = some (.mrs (x 0) .vmecidPEl2) ∧
    decode? 0xD51CA921 = some (.msr .vmecidAEl2 (x 1)) ∧
    decode? 0xD53EAA20 = some (.mrs (x 0) .mecidRlAEl3) ∧
    sysRegClass .mecidP0El2 = .el2 ∧
    sysRegClass .mecidA0El2 = .el2 ∧
    sysRegClass .mecidP1El2 = .el2 ∧
    sysRegClass .mecidA1El2 = .el2 ∧
    sysRegClass .vmecidPEl2 = .el2 ∧
    sysRegClass .vmecidAEl2 = .el2 ∧
    sysRegClass .mecidrEl2 = .el2 ∧
    sysRegClass .mecidRlAEl3 = .el3 ∧
    readSysReg ({} : MachineState) .idAa64Mmfr3El1 =
      0x0000001111111100 ∧
    ((({} : MachineState).sys.fgt2.s1pie.idAa64Mmfr3El1 >>> 28) &&& 0xF) = 1 := by
  native_decide

theorem mec_register_masks_and_direct_el3_access :
    let m0 := writeSysReg ({} : MachineState) .mecidP0El2
      0xFFFFFFFFFFFFFFFF
    let a0 := writeSysReg m0 .mecidA0El2 0x123456789ABCDEF0
    let p1 := writeSysReg a0 .mecidP1El2 0x1
    let a1 := writeSysReg p1 .mecidA1El2 0x1FFFF
    let vp := writeSysReg a1 .vmecidPEl2 0xABCD
    let va := writeSysReg vp .vmecidAEl2 0x1357
    let rl := writeSysReg va .mecidRlAEl3 0x2468
    let wrId := writeSysReg rl .mecidrEl2 0x1234
    readSysReg m0 .mecidP0El2 = 0xFFFF ∧
    readSysReg a0 .mecidA0El2 = 0xDEF0 ∧
    readSysReg p1 .mecidP1El2 = 0x1 ∧
    readSysReg a1 .mecidA1El2 = 0xFFFF ∧
    readSysReg vp .vmecidPEl2 = 0xABCD ∧
    readSysReg va .vmecidAEl2 = 0x1357 ∧
    readSysReg rl .mecidRlAEl3 = 0x2468 ∧
    readSysReg wrId .mecidrEl2 = 0xF ∧
    wrId.sys.fgt2.mecidP0El2 = 0xFFFF ∧
    wrId.sys.fgt2.mecidRlAEl3 = 0x2468 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El2
      0xFFFFFFFFFFFFFFFF) .sctlr2El2 = 0x1FC2 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El3
      0xFFFFFFFFFFFFFFFF) .sctlr2El3 = 0x1F82 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El1
      0xFFFFFFFFFFFFFFFF) .sctlr2El1 = 0x1FC0 ∧
    let tcr2On : MachineState :=
      { sys := { scrEl3 := scrTcr2enBit } }
    readSysReg (writeSysReg tcr2On .tcr2El2 0xFFFFFFFFFFFFFFFF)
      .tcr2El2 = 0xF83E ∧
    readSysReg (writeSysReg tcr2On .tcr2El2 tcr2Amec0Bit) .tcr2El2 =
      0x1000 ∧
    readSysReg (writeSysReg tcr2On .tcr2El2 tcr2Amec1Bit) .tcr2El2 =
      0x2000 := by
  native_decide

theorem mec_access_traps_and_undefined_rules :
    let rdP0 := encode (.mrs (x 0) .mecidP0El2)
    let wrP0 := encode (.msr .mecidP0El2 (x 1))
    let rdA0 := encode (.mrs (x 0) .mecidA0El2)
    let rdId := encode (.mrs (x 0) .mecidrEl2)
    let rdRl := encode (.mrs (x 0) .mecidRlAEl3)
    let wrRl := encode (.msr .mecidRlAEl3 (x 1))
    -- EL2 in Realm with MECEn=1 allows read/write.
    let rEl2Ok := mecRunWord (mecState .el2 wrP0 0xFFFFFFFFFFFFFFFF
      (scr := scrMecenBit))
    let mEl2Prep := writeSysReg
      (mecState .el2 rdP0 0 (scr := scrMecenBit)) .mecidP0El2 0x1234
    let rEl2Rd := mecRunWord mEl2Prep
    -- EL2 in Realm with MECEn=0 traps to EL3.
    let rEl2TrapW := mecRunWord (mecState .el2 wrP0 0x55 (security := .root))
    let rEl2TrapR := mecRunWord (mecState .el2 rdA0 0 (security := .root))
    -- Non-Realm EL2 is UNDEFINED even with MECEn=1.
    let rEl2Ns := mecRunWord (mecState .el2 rdP0 0
      (scr := scrMecenBit) (security := .nonSecure))
    let rEl2Sec := mecRunWord (mecState .el2 wrP0 0x55
      (scr := scrMecenBit) (security := .secure))
    -- EL1 is always UNDEFINED, even under HCR_EL2.TVM/NV.
    let rEl1 := mecRunWord (mecState .el1 rdP0 0
      (hcr := hcrNvBit ||| hcrTvmBit) (scr := scrMecenBit))
    let rEl1W := mecRunWord (mecState .el1 wrP0 0x55
      (hcr := hcrNvBit ||| hcrTvmBit) (scr := scrMecenBit))
    -- EL0 is UNDEFINED (taken to EL1).
    let rEl0 := mecRunWord (mecState .el0 rdP0 0 (scr := scrMecenBit))
    -- MECIDR_EL2 is allowed from EL2 regardless of security/MECEn.
    let rIdEl2 := mecRunWord (mecState .el2 rdId 0
      (security := .nonSecure))
    -- MECID_RL_A_EL3 is only accessible at EL3.
    let rRlEl2 := mecRunWord (mecState .el2 rdRl 0 (scr := scrMecenBit))
    -- EL3 direct accesses ignore MECEn=0.
    let rEl3P0 := mecRunWord (mecState .el3 wrP0 0x77 (security := .root))
    let mEl3P0Rd := writeSysReg
      (mecState .el3 rdP0 0 (security := .root)) .mecidP0El2 0x77
    let rEl3P0Rd := mecRunWord mEl3P0Rd
    -- FGWTE3_EL3 bit 12 traps only EL3 writes to MECID_RL_A_EL3.
    let rRlTrap := mecRunWord (mecState .el3 wrRl 0x99
      (fgwte3 := (1 : UInt64) <<< 12))
    let rRlOk := mecRunWord (mecState .el3 wrRl 0x99
      (fgwte3 := (1 : UInt64) <<< 10))
    let mRlPrep := writeSysReg
      (mecState .el3 rdRl 0 (fgwte3 := (1 : UInt64) <<< 12)) .mecidRlAEl3 0x99
    let rRlRd := mecRunWord mRlPrep
    let rP0Ok := mecRunWord (mecState .el3 wrP0 0x66
      (fgwte3 := (1 : UInt64) <<< 12))
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ok.sys.fgt2.mecidP0El2 = 0xFFFF ∧
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Rd.cpu.getReg (x 0) = 0x1234 ∧
    rEl2Rd.sys.fgt2.mecidP0El2 = 0x1234 ∧
    rEl2TrapW.sys.currentEl = .el3 ∧ rEl2TrapW.cpu.pc = 0x600400 ∧
    rEl2TrapW.sys.esrEl3 = esrForSysRegTrap .mecidP0El2 true (x 1) ∧
    rEl2TrapW.sys.fgt2.mecidP0El2 = 0 ∧
    rEl2TrapR.sys.currentEl = .el3 ∧ rEl2TrapR.cpu.pc = 0x600400 ∧
    rEl2TrapR.sys.esrEl3 = esrForSysRegTrap .mecidA0El2 false (x 0) ∧
    rEl2Ns.sys.currentEl = .el2 ∧ rEl2Ns.cpu.pc = 0x800200 ∧
    rEl2Ns.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2Sec.sys.currentEl = .el2 ∧ rEl2Sec.cpu.pc = 0x800200 ∧
    rEl2Sec.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x400200 ∧
    rEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1W.sys.currentEl = .el1 ∧ rEl1W.cpu.pc = 0x400200 ∧
    rEl1W.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rIdEl2.sys.currentEl = .el2 ∧ rIdEl2.cpu.pc = 0x2004 ∧
    rIdEl2.cpu.getReg (x 0) = 0xF ∧
    rRlEl2.sys.currentEl = .el2 ∧ rRlEl2.cpu.pc = 0x800200 ∧
    rRlEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3P0.sys.currentEl = .el3 ∧ rEl3P0.cpu.pc = 0x2004 ∧
    rEl3P0.sys.fgt2.mecidP0El2 = 0x77 ∧
    rEl3P0Rd.sys.currentEl = .el3 ∧ rEl3P0Rd.cpu.pc = 0x2004 ∧
    rEl3P0Rd.cpu.getReg (x 0) = 0x77 ∧
    rRlTrap.sys.currentEl = .el3 ∧ rRlTrap.cpu.pc = 0x600400 ∧
    rRlTrap.sys.elrEl3 = 0x2004 ∧
    rRlTrap.sys.esrEl3 = esrForSysRegTrap .mecidRlAEl3 true (x 1) ∧
    rRlTrap.sys.fgt2.mecidRlAEl3 = 0 ∧
    rRlOk.sys.currentEl = .el3 ∧ rRlOk.cpu.pc = 0x2004 ∧
    rRlOk.sys.fgt2.mecidRlAEl3 = 0x99 ∧
    rRlRd.sys.currentEl = .el3 ∧ rRlRd.cpu.pc = 0x2004 ∧
    rRlRd.sys.fgt2.mecidRlAEl3 = 0x99 ∧
    rP0Ok.sys.currentEl = .el3 ∧ rP0Ok.cpu.pc = 0x2004 ∧
    rP0Ok.sys.fgt2.mecidP0El2 = 0x66 := by
  native_decide

def mecOutState (security : SecurityState := .root) (emec2 : Bool := true)
    (emec3 : Bool := true) (amec0 : Bool := false) (amec1 : Bool := false)
    (a1 : Bool := false) : MachineState :=
  { sys := { currentEl := .el2, security := security,
             scrEl3 := scrSctlr2enBit ||| scrTcr2enBit,
             tcrEl2 := if a1 then tcrEl2A1Bit else 0,
             fgt2 := { sctlr2El2 := if emec2 then sctlr2EmecBit else 0,
                       sctlr2El3 := if emec3 then sctlr2EmecBit else 0,
                       s1pie := { tcr2El2 :=
                         (if amec0 then tcr2Amec0Bit else 0) |||
                         (if amec1 then tcr2Amec1Bit else 0) },
                       mecidP0El2 := 0x1111, mecidA0El2 := 0x2222,
                       mecidP1El2 := 0x3333, mecidA1El2 := 0x4444,
                       vmecidPEl2 := 0x5555, vmecidAEl2 := 0x6666,
                       mecidRlAEl3 := 0x7777 } } }

theorem mec_controls_and_amec_faults :
    let m := mecOutState (amec0 := true) (amec1 := true)
    let mNoEmec := mecOutState (emec2 := false)
    let mNoEmec3 := mecOutState (emec3 := false)
    let mNonRealm := mecOutState .nonSecure
    emecActiveEl2 m = true ∧
    emecActiveEl3 m = true ∧
    emecActiveFor m .el2 = true ∧
    emecActiveFor m .el3 = true ∧
    emecActiveEl2 mNoEmec = false ∧
    emecActiveEl3 mNoEmec3 = false ∧
    tcr2Amec0Effective m = true ∧
    tcr2Amec1Effective m = true ∧
    tcr2Amec0Effective (mecOutState (amec0 := true)) = true ∧
    tcr2Amec1Effective (mecOutState (amec0 := true)) = false ∧
    tcr2Amec0Effective mNoEmec = false ∧
    tcr2Amec1Effective mNoEmec = false ∧
    tcr2Amec0Effective mNonRealm = false ∧
    tcr2Amec0Effective (mecOutState .root (emec2 := true)) = false ∧
    let descNoAmec := (0 : UInt64)
    let descAmec := ((1 : UInt64) <<< 63)
    let descAmecHi := ((1 : UInt64) <<< 44)
    mecDescriptorAmec false descAmec 0 = true ∧
    mecDescriptorAmec false descNoAmec descAmecHi = false ∧
    mecDescriptorAmec true descNoAmec descAmecHi = true ∧
    mecDescriptorAmec true descAmec 0 = false ∧
    mecS1AmecFault m .el2 false .root false descAmec 0 = false ∧
    mecS1AmecFault (mecOutState) .el2 false .root false descAmec 0 = true ∧
    mecS1AmecFault (mecOutState) .el2 false .root false descNoAmec 0 = false ∧
    mecS1AmecFault (mecOutState) .el20 true .root false descAmec 0 = true ∧
    mecS1AmecFault (mecOutState (amec0 := true)) .el20 false .root false
      descAmec 0 = false ∧
    mecS1AmecFault (mecOutState (amec1 := true)) .el20 false .root false
      descAmec 0 = true ∧
    mecS1AmecFault (mecOutState (amec1 := true)) .el20 true .root false
      descAmec 0 = false ∧
    mecS1AmecFault m .el3 false .root false descAmec 0 = false ∧
    mecS1AmecFault m .el10 false .root false descAmec 0 = false ∧
    mecS1AmecFault m .el2 false .nonSecure false descAmec 0 = false ∧
    mecS1AmecFault mNoEmec .el2 false .root false descAmec 0 = false ∧
    mecS1AmecFault (mecOutState) .el2 false .root true descNoAmec descAmecHi =
      true ∧
    mecS1AmecFault m .el2 false .root true descNoAmec descAmecHi = false := by
  native_decide

theorem mec_output_and_tablewalk_helpers :
    let m := mecOutState
    let mAmec := mecOutState (amec0 := true) (amec1 := true)
    let mNoEmec := mecOutState (emec2 := false)
    let mNoEmec3 := mecOutState (emec3 := false)
    let mNonRealm := mecOutState .nonSecure
    let descNoAmec := (0 : UInt64)
    let descAmec := ((1 : UInt64) <<< 63)
    let descAmecHi := ((1 : UInt64) <<< 44)
    mecS1OutputMecid m .el3 false .root false descAmec 0 = 0x7777 ∧
    mecS1OutputMecid mNoEmec3 .el3 false .root false descNoAmec 0 = 0 ∧
    mecS1OutputMecid m .el2 false .root false descNoAmec 0 = 0x1111 ∧
    mecS1OutputMecid m .el2 false .root false descAmec 0 = 0x2222 ∧
    mecS1OutputMecid m .el20 false .root false descNoAmec 0 = 0x1111 ∧
    mecS1OutputMecid m .el20 false .root false descAmec 0 = 0x2222 ∧
    mecS1OutputMecid m .el20 true .root false descNoAmec 0 = 0x3333 ∧
    mecS1OutputMecid m .el20 true .root false descAmec 0 = 0x4444 ∧
    mecS1OutputMecid m .el10 false .root false descAmec 0 = 0x5555 ∧
    mecS1OutputMecid m .el2 false .root true descNoAmec descAmecHi = 0x2222 ∧
    mecS1OutputMecid mNonRealm .el2 false .nonSecure false descAmec 0 = 0 ∧
    mecS1OutputMecid mNoEmec .el2 false .root false descAmec 0 = 0 ∧
    mecS1OutputMecid mNoEmec3 .el3 false .root false descAmec 0 = 0 ∧
    mecS1DisabledOutputMecid m .el10 .root = 0x5555 ∧
    mecS1DisabledOutputMecid m .el2 .root = 0x1111 ∧
    mecS1DisabledOutputMecid m .el20 .root = 0x1111 ∧
    mecS1DisabledOutputMecid m .el3 .root = 0 ∧
    mecS1DisabledOutputMecid m .el2 .nonSecure = 0 ∧
    mecS1DisabledOutputMecid mNoEmec .el2 .root = 0 ∧
    mecS1TTWalkMecid m .el2 .root = 0x1111 ∧
    mecS1TTWalkMecid m .el20 .root = 0x3333 ∧
    mecS1TTWalkMecid (mecOutState (a1 := true)) .el20 .root = 0x1111 ∧
    mecS1TTWalkMecid m .el10 .root = 0x5555 ∧
    mecS1TTWalkMecid m .el3 .root = 0 ∧
    mecS1TTWalkMecid m .el2 .nonSecure = 0 ∧
    mecS1TTWalkMecid mNoEmec .el2 .root = 0 ∧
    mecS2OutputMecid m .root false descNoAmec 0 = 0x5555 ∧
    mecS2OutputMecid m .root false descAmec 0 = 0x6666 ∧
    mecS2OutputMecid m .root true descNoAmec descAmecHi = 0x6666 ∧
    mecS2OutputMecid m .nonSecure false descAmec 0 = 0 ∧
    mecS2OutputMecid mNoEmec .root false descAmec 0 = 0 ∧
    mecS2TTWalkMecid m .root = 0x5555 ∧
    mecS2TTWalkMecid m .nonSecure = 0 ∧
    mecS2TTWalkMecid mNoEmec .root = 0 ∧
    tcr2Amec0Effective mAmec = true ∧
    effectiveTcr2El2 mAmec = 0x3000 := by
  native_decide
