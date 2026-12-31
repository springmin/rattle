-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_AMUv1 Activity Monitors subset: AMU register encodings and decode,
    ID_AA64PFR0_EL1.AMU reporting, AMCFGR/AMCGCR configuration, group 0/1
    event counters and event types, EL0 AMUSERENR access control, highest-EL
    write restrictions, CPTR_EL2/CPTR_EL3.TAM traps and HAFGRTR_EL2
    fine-grained read traps. -/

theorem amu_register_encodings :
    SysRegId.code .amcrEl0 = 0xD53BD200 ∧
    SysRegId.code .amcfgrEl0 = 0xD53BD220 ∧
    SysRegId.code .amcgcrEl0 = 0xD53BD240 ∧
    SysRegId.code .amuserenrEl0 = 0xD53BD260 ∧
    SysRegId.code .amcg1idrEl0 = 0xD53BD2C0 ∧
    SysRegId.code .amcntenclr0El0 = 0xD53BD280 ∧
    SysRegId.code .amcntenset0El0 = 0xD53BD2A0 ∧
    SysRegId.code .amcntenclr1El0 = 0xD53BD300 ∧
    SysRegId.code .amcntenset1El0 = 0xD53BD320 ∧
    SysRegId.code (.amevcntr0 0) = 0xD53BD400 ∧
    SysRegId.code (.amevcntr0 3) = 0xD53BD460 ∧
    SysRegId.code (.amevtyper0 0) = 0xD53BD600 ∧
    SysRegId.code (.amevtyper0 3) = 0xD53BD660 ∧
    SysRegId.code (.amevcntr1 0) = 0xD53BDC00 ∧
    SysRegId.code (.amevcntr1 7) = 0xD53BDCE0 ∧
    SysRegId.code (.amevcntr1 8) = 0xD53BDD00 ∧
    SysRegId.code (.amevcntr1 15) = 0xD53BDDE0 ∧
    SysRegId.code (.amevtyper1 15) = 0xD53BDFE0 ∧
    SysRegId.code (.amevcntvoff0 0) = 0xD53CD800 ∧
    SysRegId.code (.amevcntvoff0 3) = 0xD53CD860 ∧
    SysRegId.code (.amevcntvoff1 0) = 0xD53CDA00 ∧
    SysRegId.code (.amevcntvoff1 15) = 0xD53CDBE0 ∧
    SysRegId.code .hafgrtrEl2 = 0xD53C31C0 ∧
    encode (.mrs (x 0) .amcfgrEl0) = 0xD53BD220 ∧
    encode (.mrs (x 0) (.amevcntr1 15)) = 0xD53BDDE0 ∧
    encode (.msr (.amcntenset0El0) (x 1)) = 0xD51BD2A1 ∧
    decode? 0xD53BD220 = some (.mrs (x 0) .amcfgrEl0) ∧
    decode? 0xD53BD260 = some (.mrs (x 0) .amuserenrEl0) ∧
    decode? 0xD53BD2C0 = some (.mrs (x 0) .amcg1idrEl0) ∧
    decode? 0xD53BD460 = some (.mrs (x 0) (.amevcntr0 3)) ∧
    decode? 0xD53BD660 = some (.mrs (x 0) (.amevtyper0 3)) ∧
    decode? 0xD53BDDE0 = some (.mrs (x 0) (.amevcntr1 15)) ∧
    decode? 0xD53BDFE0 = some (.mrs (x 0) (.amevtyper1 15)) ∧
    decode? 0xD53CD800 = some (.mrs (x 0) (.amevcntvoff0 0)) ∧
    decode? 0xD53CD860 = some (.mrs (x 0) (.amevcntvoff0 3)) ∧
    decode? 0xD53CDA00 = some (.mrs (x 0) (.amevcntvoff1 0)) ∧
    decode? 0xD53CDBE0 = some (.mrs (x 0) (.amevcntvoff1 15)) ∧
    decode? 0xD53C31C0 = some (.mrs (x 0) .hafgrtrEl2) ∧
    decode? 0xD53BD480 = none ∧
    decode? (encode (.msr (.amcntenset0El0) (x 1))) =
      some (.msr .amcntenset0El0 (x 1)) ∧
    decode? (encode (.msr (.amevcntvoff1 15) (x 1))) =
      some (.msr (.amevcntvoff1 15) (x 1)) := by
  decide +kernel

theorem amu_id_profile :
    Chip.neoverseN2.idAa64Pfr0El1 = 0x0000210101111111 ∧
    ((Chip.neoverseN2.idAa64Pfr0El1 >>> 44) &&& 0xF) = 2 ∧
    ((Chip.cortexA53.idAa64Pfr0El1 >>> 44) &&& 0xF) = 0 ∧
    Chip.neoverseN2.hasFeature .amu ∧
    Chip.neoverseN2.hasFeature .amuV1p1 ∧
    !Chip.cortexA53.hasFeature .amu ∧
    !Chip.cortexA53.hasFeature .amuV1p1 ∧
    Chip.neoverseN2.readSysReg? .idAa64Pfr0El1 =
      some 0x0000210101111111 := by
  native_decide

def amuEl3Machine : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el3, pstate := { el := .el3 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem amu_config_and_highest_el_writes :
    let m0 := amuEl3Machine
    let m1 := writeSysReg m0 (.amcntenset0El0) 0xFFFFFFFF
    let m2 := writeSysReg m1 (.amcntenset1El0) 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m2 .amcrEl0 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m3 .amuserenrEl0 0xFFFFFFFFFFFFFFFF
    let m5 := writeSysReg m4 (.amevtyper1 0) 0x0011
    let m6 := writeSysReg m5 (.amevcntr0 1) 0x1234
    let m7 := writeSysReg m6 (.amevcntr1 15) 0x5678
    let m8 := writeSysReg m7 .amcrEl0 0
    let m9 := writeSysReg m8 (.amevcntvoff0 0) 0x1122
    let m10 := writeSysReg m9 (.amevcntvoff1 15) 0x3344
    readSysReg m0 .amcfgrEl0 = 0x11003F13 ∧
    readSysReg m0 .amcgcrEl0 = 0x1004 ∧
    readSysReg m0 .amcg1idrEl0 = 0xFFFFFFFF ∧
    readSysReg m0 (.amevtyper0 0) = 0x0011 ∧
    readSysReg m0 (.amevtyper0 1) = 0x4004 ∧
    readSysReg m0 (.amevtyper0 2) = 0x0008 ∧
    readSysReg m0 (.amevtyper0 3) = 0x4005 ∧
    readSysReg m1 (.amcntenset0El0) = 0xF ∧
    readSysReg m1 (.amcntenclr0El0) = 0xF ∧
    readSysReg m2 (.amcntenset1El0) = 0xFFFF ∧
    readSysReg m2 (.amcntenclr1El0) = 0xFFFF ∧
    readSysReg m3 .amcrEl0 = 0x20400 ∧
    readSysReg m4 .amuserenrEl0 = 1 ∧
    m8.sys.pmuEvents.amcrEl0 = 0 ∧
    readSysReg m9 (.amevcntvoff0 0) = 0x1122 ∧
    readSysReg m10 (.amevcntvoff1 15) = 0x3344 ∧
    readSysReg m10 (.amevcntvoff0 2) = 0 ∧
    readSysReg m5 (.amevtyper1 0) = 0x11 ∧
    readSysReg m6 (.amevcntr0 1) = 0x1234 ∧
    readSysReg m7 (.amevcntr1 15) = 0x5678 ∧
    readSysReg (writeSysReg m4 (.amevcntr0 0) 0xFFFFFFFFFFFFFFFF) (.amevcntr0 0) =
      0xFFFFFFFFFFFFFFFF := by
  native_decide

theorem amu_event_counting_and_enable_masks :
    let m0 := amuEl3Machine
    let m1 := writeSysReg m0 (.amcntenset0El0) 0xF
    let m1 := writeSysReg m1 (.amcntenset1El0) 0xFFFF
    let m1 := writeSysReg m1 (.amevtyper1 0) pmuCpuCyclesEvent
    let m1 := writeSysReg m1 (.amevtyper1 1) amuConstFreqCyclesEvent
    let m1 := writeSysReg m1 (.amevtyper1 2) pmuInstrRetiredEvent
    let m1 := writeSysReg m1 (.amevtyper1 3) amuMemStallCyclesEvent
    let m2 := amuAdvanceTick m1 7
    let m3 := writeSysReg m2 (.amcntenclr0El0) 1
    let m4 := amuAdvanceTick m3 3
    let m5 := writeSysReg m4 (.amcntenclr1El0) 0xFFFF
    let m6 := amuAdvanceTick m5 5
    readSysReg m2 (.amcntenset0El0) = 0xF ∧
    readSysReg m2 (.amevcntr0 0) = 7 ∧
    readSysReg m2 (.amevcntr0 1) = 7 ∧
    readSysReg m2 (.amevcntr0 2) = 7 ∧
    readSysReg m2 (.amevcntr0 3) = 0 ∧
    readSysReg m2 (.amevcntr1 0) = 7 ∧
    readSysReg m2 (.amevcntr1 1) = 7 ∧
    readSysReg m2 (.amevcntr1 2) = 7 ∧
    readSysReg m2 (.amevcntr1 3) = 0 ∧
    readSysReg m3 (.amcntenset0El0) = 0xE ∧
    readSysReg m4 (.amevcntr0 0) = 7 ∧
    readSysReg m4 (.amevcntr0 1) = 10 ∧
    readSysReg m4 (.amevcntr1 0) = 10 ∧
    readSysReg m6 (.amevcntr1 0) = 10 ∧
    readSysReg m6 (.amcntenset1El0) = 0 ∧
    readSysReg (amuAdvanceTick m1 0) (.amevcntr0 0) = 0 := by
  native_decide

theorem amu_v1p1_virtual_offsets_and_cg1rz :
    let m0 := amuEl3Machine
    let m1 := writeSysReg m0 (.amevcntr0 0) 100
    let m1 := writeSysReg m1 (.amevcntr0 2) 100
    let m1 := writeSysReg m1 (.amevcntr1 5) 200
    let m1 := writeSysReg m1 (.amevcntvoff0 0) 20
    let m1 := writeSysReg m1 (.amevcntvoff0 2) 30
    let m1 := writeSysReg m1 (.amevcntvoff1 5) 50
    let virt := { m1 with sys := { m1.sys with
      currentEl := .el1, pstate := { el := .el1 },
      hcrEl2 := hcrAmvoffenBit, scrEl3 := scrAmvoffenBit } }
    let virtNoHcr := { virt with sys := { virt.sys with hcrEl2 := 0 } }
    let virtNoScr := { virt with sys := { virt.sys with scrEl3 := 0 } }
    let virtHost := { virt with sys := { virt.sys with
      hcrEl2 := hcrAmvoffenBit ||| hcrE2hBit ||| hcrTgeBit } }
    let cg1rz := writeSysReg m1 .amcrEl0 amuAmcrCg1rzBit
    let cg1El1 := { cg1rz with sys := { cg1rz.sys with
      currentEl := .el1, pstate := { el := .el1 } } }
    let cg1El2 := { cg1rz with sys := { cg1rz.sys with
      currentEl := .el2, pstate := { el := .el2 } } }
    readSysReg m1 (.amevcntvoff0 0) = 20 ∧
    readSysReg m1 (.amevcntvoff0 2) = 30 ∧
    readSysReg m1 (.amevcntvoff1 5) = 50 ∧
    readSysReg virt (.amevcntr0 0) = 80 ∧
    readSysReg virt (.amevcntr0 2) = 70 ∧
    readSysReg virt (.amevcntr1 5) = 150 ∧
    readSysReg virtNoHcr (.amevcntr0 0) = 100 ∧
    readSysReg virtNoHcr (.amevcntr1 5) = 200 ∧
    readSysReg virtNoScr (.amevcntr0 0) = 100 ∧
    readSysReg virtNoScr (.amevcntr1 5) = 200 ∧
    readSysReg virtHost (.amevcntr0 0) = 100 ∧
    readSysReg virtHost (.amevcntr1 5) = 200 ∧
    readSysReg m1 (.amevcntr0 0) = 100 ∧
    readSysReg m1 (.amevcntr1 5) = 200 ∧
    readSysReg cg1rz .amcrEl0 = 0x20000 ∧
    readSysReg cg1El1 (.amevcntr1 5) = 0 ∧
    readSysReg cg1El2 (.amevcntr1 5) = 0 ∧
    readSysReg cg1El1 (.amevcntr0 0) = 100 ∧
    readSysReg cg1rz (.amevcntr1 5) = 200 := by
  native_decide

def amuProgram (instr : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode instr)
  m.write32 0x2004 (encode .nop)

def amuState (el : ExceptionLevel) (instr : Instr)
    (userEn : Bool := false) (tge : Bool := false)
    (scr : UInt64 := 0) : MachineState :=
  let base :=
    { cpu := { pc := 0x2000, mem := amuProgram instr }
      sys := { currentEl := el
               pstate := { el := el }
               hcrEl2 := if tge then hcrTgeBit else 0
               scrEl3 := scr
               vbarEl1 := 0x400000, vbarEl2 := 0x800000,
               vbarEl3 := 0x600000 } }
  if userEn then
    writeSysReg base .amuserenrEl0 1
  else base

def amuStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem amu_el0_user_enable_and_traps :
    let readAllowed := amuStep (amuState .el0 (.mrs (x 1) .amcfgrEl0) true)
    let readTrapped := amuStep (amuState .el0 (.mrs (x 1) .amcfgrEl0) false)
    let readTrappedTge :=
      amuStep (amuState .el0 (.mrs (x 1) .amcfgrEl0) false true)
    let userRead := amuStep (amuState .el0 (.mrs (x 1) .amuserenrEl0) false)
    let cptrEl2 :=
      amuStep { amuState .el1 (.mrs (x 1) .amcrEl0) with
                sys := { (amuState .el1 (.mrs (x 1) .amcrEl0)).sys with
                         cptrEl2 := cptrTamBit } }
    let cptrEl3 :=
      amuStep { amuState .el2 (.mrs (x 1) .amcfgrEl0) with
                sys := { (amuState .el2 (.mrs (x 1) .amcfgrEl0)).sys with
                         cptrEl3 := 0x1100 ||| cptrTamBit } }
    readAllowed.sys.currentEl = .el0 ∧
    readAllowed.cpu.pc = 0x2004 ∧
    readAllowed.cpu.getReg (x 1) = 0x11003F13 ∧
    readTrapped.sys.currentEl = .el1 ∧
    readTrapped.sys.esrEl1 = esrForSysRegTrap .amcfgrEl0 false (x 1) ∧
    readTrappedTge.sys.currentEl = .el2 ∧
    readTrappedTge.sys.esrEl2 = esrForSysRegTrap .amcfgrEl0 false (x 1) ∧
    userRead.sys.currentEl = .el0 ∧
    userRead.cpu.getReg (x 1) = 0 ∧
    cptrEl2.sys.currentEl = .el2 ∧
    cptrEl3.sys.currentEl = .el3 := by
  native_decide

theorem amu_undefined_access_rules :
    let writeEnableAtEl1 :=
      amuStep { amuState .el1 (.msr (.amcntenset0El0) (x 0)) with
                sys := { (amuState .el1 (.msr (.amcntenset0El0) (x 0))).sys with
                         vbarEl1 := 0x400000 } }
    let writeCounterAtEl1 :=
      amuStep (amuState .el1 (.msr (.amevcntr0 0) (x 0)))
    let writeUserAtEl0 :=
      amuStep (amuState .el0 (.msr .amuserenrEl0 (x 0)))
    let writeReadonlyAtEl3 :=
      amuStep (amuState .el3 (.msr .amcfgrEl0 (x 0)))
    let writeEventType0AtEl3 :=
      amuStep (amuState .el3 (.msr (.amevtyper0 0) (x 0)))
    writeEnableAtEl1.sys.currentEl = .el1 ∧
    writeEnableAtEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    writeCounterAtEl1.sys.currentEl = .el1 ∧
    writeCounterAtEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    writeUserAtEl0.sys.currentEl = .el1 ∧
    writeUserAtEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    writeReadonlyAtEl3.sys.currentEl = .el3 ∧
    writeReadonlyAtEl3.sys.esrEl3 = esrForUndefinedInstruction ∧
    writeEventType0AtEl3.sys.currentEl = .el3 ∧
    writeEventType0AtEl3.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide

theorem amu_hafgrtr_fine_grained_read_trap :
    let base := amuState .el1 (.mrs (x 1) (.amevcntr1 2))
    let m0 := { base with
      sys := { base.sys with
               scrEl3 := scrFgtenBit
               fgt2 := { base.sys.fgt2 with hafgrtrEl2 := (1 : UInt64) <<< 22 } } }
    let trapped := amuStep m0
    let untrappedBase := amuState .el1 (.mrs (x 1) (.amevcntr1 2))
    let untrapped := amuStep { untrappedBase with
      sys := { untrappedBase.sys with
               scrEl3 := scrFgtenBit
               fgt2 := { untrappedBase.sys.fgt2 with hafgrtrEl2 := (1 : UInt64) <<< 23 } } }
    trapped.sys.currentEl = .el2 ∧
    trapped.sys.esrEl2 = esrForSysRegTrap (.amevcntr1 2) false (x 1) ∧
    untrapped.sys.currentEl = .el1 ∧
    untrapped.cpu.pc = 0x2004 ∧
    untrapped.cpu.getReg (x 1) = 0 := by
  native_decide

def amuExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.movz (x 1) 0xF 0))
  let m := m.write32 0x2004 (encode (.msr (.amcntenset0El0) (x 1)))
  let m := m.write32 0x2008 (encode (.mrs (x 2) .amcfgrEl0))
  let m := m.write32 0x200C (encode (.mrs (x 3) (.amcntenset0El0)))
  let m := m.write32 0x2010 (encode (.mrs (x 4) (.amevtyper0 3)))
  m.write32 0x2014 (encode .nop)

def amuExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := amuExecMem }
    sys := { currentEl := .el3, pstate := { el := .el3 } } }

def amuExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => amuExecSteps n m'
      | _ => m

theorem amu_exec_mrs_msr :
    let r := amuExecSteps 5 amuExecState
    r.cpu.pc = 0x2014 ∧
    r.cpu.getReg (x 2) = 0x11003F13 ∧
    r.cpu.getReg (x 3) = 0xF ∧
    r.cpu.getReg (x 4) = 0x4005 ∧
    readSysReg r (.amcntenset0El0) = 0xF := by
  native_decide

theorem amu_v1p1_offset_access_execution :
    let trapEl2 := amuStep { amuState .el2 (.mrs (x 1) (.amevcntvoff0 0)) with
      sys := { (amuState .el2 (.mrs (x 1) (.amevcntvoff0 0))).sys with
               scrEl3 := 0 } }
    let okEl2 := amuStep (amuState .el2 (.mrs (x 1) (.amevcntvoff0 0))
      (scr := scrAmvoffenBit))
    let undefEl1 := amuStep (amuState .el1 (.mrs (x 1) (.amevcntvoff0 0))
      (scr := scrAmvoffenBit))
    let tamEl2Base := amuState .el2 (.mrs (x 1) (.amevcntvoff0 0))
      (scr := scrAmvoffenBit)
    let tamEl2 := amuStep { tamEl2Base with
      sys := { tamEl2Base.sys with cptrEl3 := 0x1100 ||| cptrTamBit } }
    let badIdx := amuStep (amuState .el3 (.mrs (x 1) (.amevcntvoff0 1)))
    let badIdx4 := amuStep (amuState .el3 (.mrs (x 1) (.amevcntvoff0 4)))
    trapEl2.sys.currentEl = .el3 ∧
    trapEl2.sys.esrEl3 =
      esrForSysRegTrap (.amevcntvoff0 0) false (x 1) ∧
    okEl2.sys.currentEl = .el2 ∧ okEl2.cpu.pc = 0x2004 ∧
    okEl2.cpu.getReg (x 1) = 0 ∧
    undefEl1.sys.currentEl = .el1 ∧
    undefEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    tamEl2.sys.currentEl = .el3 ∧
    tamEl2.sys.esrEl3 = esrForSysRegTrap (.amevcntvoff0 0) false (x 1) ∧
    badIdx.sys.currentEl = .el3 ∧
    badIdx.sys.esrEl3 = esrForUndefinedInstruction ∧
    badIdx4.sys.currentEl = .el3 ∧
    badIdx4.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide
