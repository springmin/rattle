-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_PMUv3p9 PMZR_EL0 masked counter zeroing: encoding,
    PMUSERENR_EL0 extended field mask (UEN/SW/CR/ER/IR/TID),
    event/cycle/instruction counter zeroing, EL0 EN/UEN access gating,
    PMUACR_EL1 per-counter/C/F0 access and read-only controls,
    MDCR_EL3.EnPM2 F0 masking, FGT2 HDFGWTR2 nPMZR_EL0 bit 21 traps,
    MDCR_EL2.TPM/MDCR_EL3.TPM traps, and PMICNTR indirect write
    blocking through nPMICNTR_EL0/FGTEn2. -/

def pmzrState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (mdcr2 : UInt64 := 0) (mdcr3 : UInt64 := mdcrEl3EnPm2Bit)
    (pmuserenr : UInt64 := 0) (pmuacr : UInt64 := 0x1FFFFFFFF)
    (hdfgwtr2 : UInt64 := 0x1FFFFFF) : MachineState :=
  let m : MachineState :=
    { cpu := { pc := 0x2000
               regs := RegFile.zero.set (x 1) x1
               mem := (Memory.zero.write32 0x2000 w).write32 0x2004
                 (encode .nop) }
      sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
               scrEl3 := scr, hcrEl2 := hcr,
               mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
               pmuserenrEl0 := pmuserenr,
               hdfgwtr2El2 := hdfgwtr2,
               vbarEl1 := 0x400000, vbarEl2 := 0x800000,
               vbarEl3 := 0x600000 } }
  let m := writeSysReg m .pmuacrEl1 pmuacr
  let m := writeSysReg m (.pmevcntr 0) 0x11
  let m := writeSysReg m (.pmevcntr 1) 0x22
  let m := writeSysReg m (.pmevcntr 30) 0x33
  let m := writeSysReg m .pmccntrEl0 0x44
  writeSysReg m .pmicntrEl0 0x55

def pmzrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem pmzr_constants_encodings_and_masks :
    pmuserenrEnBit = 1 ∧ pmuserenrSwBit = 2 ∧
    pmuserenrCrBit = 4 ∧ pmuserenrErBit = 8 ∧
    pmuserenrUenBit = 16 ∧ pmuserenrIrBit = 32 ∧
    pmuserenrTidBit = 64 ∧
    pmuPmuserenrWritableMask = 0x7F ∧
    pmzrEventMask = 0x7FFFFFFF ∧
    pmzrCycleBit = 0x80000000 ∧
    pmzrInstrBit = 0x100000000 ∧
    encode (.mrs (x 0) .pmzrEl0) = 0xD53B9D80 ∧
    encode (.msr .pmzrEl0 (x 1)) = 0xD51B9D81 ∧
    decode? 0xD53B9D80 = some (.mrs (x 0) .pmzrEl0) ∧
    decode? 0xD51B9D81 = some (.msr .pmzrEl0 (x 1)) ∧
    sysRegClass .pmzrEl0 = .el0 ∧
    fgt2DebugWriteBit? .pmzrEl0 = some 21 ∧
    fgt2DebugReadBit? .pmzrEl0 = none ∧
    readSysReg (writeSysReg ({} : MachineState) .pmuserenrEl0
      0xFFFFFFFFFFFFFFFF) .pmuserenrEl0 = 0x7F ∧
    readSysReg (writeSysReg ({} : MachineState) .pmuacrEl1
      0xFFFFFFFFFFFFFFFF) .pmuacrEl1 = 0x1FFFFFFFF ∧
    readSysReg (pmzrState .el1 0) .pmzrEl0 = 0 ∧
    pmzrWriteMask (pmzrState .el3 0) 0x1FFFFFFFF = 0x1FFFFFFFF ∧
    pmzrWriteMask (pmzrState .el1 0) 0x1FFFFFFFF = 0x1FFFFFFFF ∧
    pmzrWriteMask (pmzrState .el1 0 (mdcr3 := 0)) 0x1FFFFFFFF =
      0xFFFFFFFF ∧
    pmzrWriteMask (pmzrState .el0 0 (pmuserenr := 1)) 0x1FFFFFFFF =
      0xFFFFFFFF ∧
    pmzrWriteMask (pmzrState .el0 0 (pmuserenr := 0x10)
      (hdfgwtr2 := 0)) 0x1FFFFFFFF = 0x1FFFFFFFF ∧
    pmzrWriteMask (pmzrState .el0 0 (pmuserenr := 0x18)
      (pmuacr := 0x80000001)) 0x80000001 = 0x80000000 ∧
    pmzrWriteMask (pmzrState .el0 0 (pmuserenr := 0x14)
      (pmuacr := 0x80000000)) 0x80000000 = 0 ∧
    pmzrWriteMask (pmzrState .el0 0 (pmuserenr := 0x30)
      (scr := scrFgten2Bit) (hdfgwtr2 := 4) (pmuacr := 0x100000000))
      0x100000000 = 0 := by
  native_decide

theorem pmzr_zeroing_and_traps :
    let wr := encode (.msr .pmzrEl0 (x 1))
    let mEl3 := pmzrState .el3 wr 0x1FFFFFFFF (mdcr3 := 0)
    let rEl3 := pmzrRunWord mEl3
    let mEl1 := pmzrState .el1 wr 0x1FFFFFFFF
    let rEl1 := pmzrRunWord mEl1
    let mEl1NoF0 := pmzrState .el1 wr 0x1FFFFFFFF (mdcr3 := 0)
    let rEl1NoF0 := pmzrRunWord mEl1NoF0
    let mEl1PC := pmzrState .el1 wr 0x80000003
    let rEl1PC := pmzrRunWord mEl1PC
    let mEl0Gate := pmzrState .el0 wr 0x1FFFFFFFF (pmuserenr := 0)
    let rEl0Gate := pmzrRunWord mEl0Gate
    let mEl0Tge := pmzrState .el0 wr 0x1FFFFFFFF (pmuserenr := 0)
    let rEl0Tge := pmzrRunWord { mEl0Tge with sys := { mEl0Tge.sys with
      hcrEl2 := hcrTgeBit } }
    let mEl0En := pmzrState .el0 wr 0x1FFFFFFFF (pmuserenr := 1)
    let rEl0En := pmzrRunWord mEl0En
    let mEl0Uen := pmzrState .el0 wr 0x1FFFFFFFF (pmuserenr := 0x10)
    let rEl0Uen := pmzrRunWord mEl0Uen
    let mEl0UenNoF0 := pmzrState .el0 wr 0x1FFFFFFFF
      (scr := scrFgten2Bit) (pmuserenr := 0x10)
      (hdfgwtr2 := (1 : UInt64) <<< 21)
    let rEl0UenNoF0 := pmzrRunWord mEl0UenNoF0
    let mEl0UenF0 := pmzrState .el0 wr 0x1FFFFFFFF
      (scr := scrFgten2Bit) (pmuserenr := 0x10)
      (hdfgwtr2 := ((1 : UInt64) <<< 21) ||| 4)
    let rEl0UenF0 := pmzrRunWord mEl0UenF0
    let mEl1NoPm2 := pmzrState .el1 wr 0x1FFFFFFFF (mdcr3 := 0)
    let rEl1NoPm2 := pmzrRunWord mEl1NoPm2
    let mFgtTrap := pmzrState .el1 wr 0x1FFFFFFFF
      (scr := scrFgten2Bit) (hdfgwtr2 := 0)
    let rFgtTrap := pmzrRunWord mFgtTrap
    let mFgtOk := pmzrState .el1 wr 0x1FFFFFFFF
      (scr := scrFgten2Bit) (hdfgwtr2 := (1 : UInt64) <<< 21)
    let rFgtOk := pmzrRunWord mFgtOk
    let mTpm2 := pmzrState .el1 wr 0x1FFFFFFFF (mdcr2 := mdcrEl2TpmBit)
    let rTpm2 := pmzrRunWord mTpm2
    let mTpm3El1 := pmzrState .el1 wr 0x1FFFFFFFF
      (mdcr3 := mdcrEl3EnPm2Bit ||| mdcrEl3TpmBit)
    let rTpm3El1 := pmzrRunWord mTpm3El1
    let mTpm3El2 := pmzrState .el2 wr 0x1FFFFFFFF
      (mdcr3 := mdcrEl3EnPm2Bit ||| mdcrEl3TpmBit)
    let rTpm3El2 := pmzrRunWord mTpm3El2
    rEl3.sys.currentEl = .el3 ∧ rEl3.cpu.pc = 0x2004 ∧
    readSysReg rEl3 (.pmevcntr 0) = 0 ∧
    readSysReg rEl3 (.pmevcntr 1) = 0 ∧
    readSysReg rEl3 (.pmevcntr 30) = 0 ∧
    readSysReg rEl3 .pmccntrEl0 = 0 ∧
    readSysReg rEl3 .pmicntrEl0 = 0 ∧
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x2004 ∧
    readSysReg rEl1 (.pmevcntr 0) = 0 ∧
    readSysReg rEl1 .pmccntrEl0 = 0 ∧
    readSysReg rEl1 .pmicntrEl0 = 0 ∧
    rEl1NoF0.sys.currentEl = .el1 ∧ rEl1NoF0.cpu.pc = 0x2004 ∧
    readSysReg rEl1NoF0 (.pmevcntr 0) = 0 ∧
    readSysReg rEl1NoF0 .pmccntrEl0 = 0 ∧
    readSysReg rEl1NoF0 .pmicntrEl0 = 0x55 ∧
    rEl1PC.sys.currentEl = .el1 ∧
    readSysReg rEl1PC (.pmevcntr 0) = 0 ∧
    readSysReg rEl1PC (.pmevcntr 1) = 0 ∧
    readSysReg rEl1PC (.pmevcntr 30) = 0x33 ∧
    readSysReg rEl1PC .pmccntrEl0 = 0 ∧
    readSysReg rEl1PC .pmicntrEl0 = 0x55 ∧
    rEl0Gate.sys.currentEl = .el1 ∧ rEl0Gate.cpu.pc = 0x400400 ∧
    rEl0Gate.sys.esrEl1 = esrForSysRegTrap .pmzrEl0 true (x 1) ∧
    readSysReg rEl0Gate (.pmevcntr 0) = 0x11 ∧
    rEl0Tge.sys.currentEl = .el2 ∧ rEl0Tge.cpu.pc = 0x800400 ∧
    rEl0Tge.sys.esrEl2 = esrForSysRegTrap .pmzrEl0 true (x 1) ∧
    rEl0En.sys.currentEl = .el0 ∧ rEl0En.cpu.pc = 0x2004 ∧
    readSysReg rEl0En (.pmevcntr 0) = 0 ∧
    readSysReg rEl0En .pmccntrEl0 = 0 ∧
    readSysReg rEl0En .pmicntrEl0 = 0x55 ∧
    rEl0Uen.sys.currentEl = .el0 ∧ rEl0Uen.cpu.pc = 0x2004 ∧
    readSysReg rEl0Uen (.pmevcntr 0) = 0 ∧
    readSysReg rEl0Uen .pmccntrEl0 = 0 ∧
    readSysReg rEl0Uen .pmicntrEl0 = 0 ∧
    rEl0UenNoF0.sys.currentEl = .el0 ∧
    readSysReg rEl0UenNoF0 .pmicntrEl0 = 0x55 ∧
    rEl0UenF0.sys.currentEl = .el0 ∧
    readSysReg rEl0UenF0 .pmicntrEl0 = 0 ∧
    rEl1NoPm2.sys.currentEl = .el1 ∧
    readSysReg rEl1NoPm2 .pmicntrEl0 = 0x55 ∧
    rFgtTrap.sys.currentEl = .el2 ∧ rFgtTrap.cpu.pc = 0x800400 ∧
    rFgtTrap.sys.esrEl2 = esrForSysRegTrap .pmzrEl0 true (x 1) ∧
    rFgtOk.sys.currentEl = .el1 ∧ rFgtOk.cpu.pc = 0x2004 ∧
    rTpm2.sys.currentEl = .el2 ∧ rTpm2.cpu.pc = 0x800400 ∧
    rTpm2.sys.esrEl2 = esrForSysRegTrap .pmzrEl0 true (x 1) ∧
    rTpm3El1.sys.currentEl = .el3 ∧ rTpm3El1.cpu.pc = 0x600400 ∧
    rTpm3El1.sys.esrEl3 = esrForSysRegTrap .pmzrEl0 true (x 1) ∧
    rTpm3El2.sys.currentEl = .el3 ∧ rTpm3El2.cpu.pc = 0x600400 ∧
    rTpm3El2.sys.esrEl3 = esrForSysRegTrap .pmzrEl0 true (x 1) := by
  native_decide
