-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_Debugv8p9 extended breakpoint/watchpoint banks and FEAT_STEP2
    MDSELR_EL1/MDSTEPOP_EL1 register semantics, including EBWE/EMBWE/EnSTEPOP
    effective controls, banked DBGBVR/BCR/WVR/WCR aliases, access traps, and
    extended breakpoint/watchpoint enable gating for slots >= 16. -/

def dssBit (n : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat n
def dssMdcrEl3All : UInt64 := mdcrEl3EbweBit ||| mdcrEl3EnStepopBit
def dssMdcrEl2All : UInt64 := mdcrEl2EbweBit ||| mdcrEl2EnStepopBit

def dssState (el : ExceptionLevel) (w : UInt32 := 0) (x1 : UInt64 := 0)
    (mdcr2 : UInt64 := 31 ||| dssMdcrEl2All)
    (mdcr3 : UInt64 := dssMdcrEl3All)
    (mdscr : UInt64 := dbgMdscrMdeBit ||| dbgMdscrKdeBit |||
      dbgMdscrEmbweBit)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (hdfgrtr2 : UInt64 := 0) (hdfgwtr2 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             mdcrEl2 := mdcr2, mdcrEl3 := mdcr3, mdscrEl1 := mdscr,
             scrEl3 := scr, hcrEl2 := hcr,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2 } }

def dssRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem debug_step_sel_constants_and_encodings :
    mdcrEl2EbweBit = 0x80000000000 ∧
    mdcrEl3EbweBit = 0x80000000000 ∧
    mdcrEl2EnStepopBit = 0x4000000000000 ∧
    mdcrEl3EnStepopBit = 0x4000000000000 ∧
    dbgMdscrEmbweBit = 0x100000000 ∧
    dbgMdscrEnStepopBit = 0x4000000000000 ∧
    mdselrBankShift = 4 ∧
    mdselrBankFieldMask = 3 ∧
    mdselrWritableMask = 0x30 ∧
    mdstepopOpcodeMask = 0xFFFFFFFF ∧
    dbgNumSlots = 64 ∧
    dbgSlotsPerBank = 16 ∧
    encode (.mrs (x 0) .mdselrEl1) = 0xD5300440 ∧
    encode (.msr .mdselrEl1 (x 1)) = 0xD5100441 ∧
    encode (.mrs (x 0) .mdstepopEl1) = 0xD5300540 ∧
    encode (.msr .mdstepopEl1 (x 1)) = 0xD5100541 := by
  decide +kernel

theorem debug_step_sel_register_masks :
    let m0 := dssState .el1
    let mSet := writeSysReg (writeSysReg m0 .mdselrEl1 0xFFFFFFFF) .mdstepopEl1
      0xFFFFFFFFFFFFFFFF
    let mLow := writeSysReg m0 .mdselrEl1 0xF
    let mStep := writeSysReg m0 .mdstepopEl1 (0x100000000 ||| 0xD503201F)
    readSysReg mSet .mdselrEl1 = 0x30 ∧
    readSysReg mSet .mdstepopEl1 = 0xFFFFFFFF ∧
    readSysReg mLow .mdselrEl1 = 0 ∧
    readSysReg mStep .mdstepopEl1 = 0xD503201F ∧
    (writeSysReg m0 .mdselrEl1 0xFFFFFFFF).sys.fgt2.mdselrEl1 = 0x30 ∧
    (writeSysReg m0 .mdstepopEl1 0xFFFFFFFFFFFFFFFF).sys.fgt2.mdstepopEl1 =
      0xFFFFFFFF := by
  native_decide

theorem debug_step_sel_effective_bank_controls :
    let withBank (el : ExceptionLevel) (mdcr2 mdcr3 mdscr : UInt64) :
        MachineState :=
      let m := dssState el 0 0 mdcr2 mdcr3 mdscr
      writeSysReg m .mdselrEl1 0x30
    dbgEl3Ebwe (withBank .el3 0 0 0) = false ∧
    dbgEl3Ebwe (withBank .el3 0 mdcrEl3EbweBit 0) = true ∧
    dbgEl2Ebwe (withBank .el2 0 mdcrEl3EbweBit 0) = false ∧
    dbgEl2Ebwe (withBank .el2 mdcrEl2EbweBit mdcrEl3EbweBit 0) = true ∧
    dbgEmbwe (withBank .el1 mdcrEl2EbweBit mdcrEl3EbweBit 0) = false ∧
    dbgEmbwe (withBank .el1 mdcrEl2EbweBit mdcrEl3EbweBit
      dbgMdscrEmbweBit) = true ∧
    dbgMdslrBank (withBank .el3 0 mdcrEl3EbweBit 0) = 3 ∧
    dbgMdslrBank (withBank .el3 0 0 0) = 0 ∧
    dbgMdslrBank (withBank .el2 mdcrEl2EbweBit mdcrEl3EbweBit 0) = 3 ∧
    dbgMdslrBank (withBank .el2 0 mdcrEl3EbweBit 0) = 0 ∧
    dbgMdslrBank (withBank .el2 mdcrEl2EbweBit 0 0) = 0 ∧
    dbgMdslrBank (withBank .el1 mdcrEl2EbweBit mdcrEl3EbweBit
      dbgMdscrEmbweBit) = 3 ∧
    dbgMdslrBank (withBank .el1 mdcrEl2EbweBit mdcrEl3EbweBit 0) = 0 ∧
    dbgMdslrBank (withBank .el0 mdcrEl2EbweBit mdcrEl3EbweBit
      dbgMdscrEmbweBit) = 0 ∧
    readSysReg (withBank .el1 0 0 0) .mdselrEl1 = 0x30 ∧
    readSysReg (withBank .el1 mdcrEl2EbweBit mdcrEl3EbweBit
      dbgMdscrEmbweBit) .mdselrEl1 = 0x30 := by
  native_decide

theorem debug_step_sel_banked_slot_access :
    let m0 := dssState .el1
    let mBank1 := writeSysReg m0 .mdselrEl1 0x10
    let mSet := writeSysReg (writeSysReg (writeSysReg (writeSysReg mBank1
      (.dbgbvr 5) 0x11110000) (.dbgbcr 5) 0x1234) (.dbgwvr 7) 0x22220000)
      (.dbgwcr 7) 0x5678
    let mBank0 := writeSysReg mSet .mdselrEl1 0
    dbgSlotIndex mBank1 0 = 16 ∧
    dbgSlotIndex mBank1 5 = 21 ∧
    dbgSlotIndex mBank1 15 = 31 ∧
    dbgSlotIndex mBank0 5 = 5 ∧
    mSet.sys.debug.bvr.getD 21 0 = 0x11110000 ∧
    mSet.sys.debug.bcr.getD 21 0 = 0x1234 ∧
    mSet.sys.debug.wvr.getD 23 0 = 0x22220000 ∧
    mSet.sys.debug.wcr.getD 23 0 = 0x5678 ∧
    readSysReg mSet (.dbgbvr 5) = 0x11110000 ∧
    readSysReg mSet (.dbgbcr 5) = 0x1234 ∧
    readSysReg mSet (.dbgwvr 7) = 0x22220000 ∧
    readSysReg mSet (.dbgwcr 7) = 0x5678 ∧
    readSysReg mBank0 (.dbgbvr 5) = 0 ∧
    readSysReg mBank0 (.dbgbcr 5) = 0 ∧
    readSysReg mBank0 (.dbgwvr 7) = 0 ∧
    readSysReg mBank0 (.dbgwcr 7) = 0 := by
  native_decide

theorem debug_step_sel_access_traps :
    let mrsSel := encode (.mrs (x 0) .mdselrEl1)
    let wrSel := encode (.msr .mdselrEl1 (x 1))
    let mrsStep := encode (.mrs (x 0) .mdstepopEl1)
    let wrStep := encode (.msr .mdstepopEl1 (x 1))
    -- MDCR_EL3.EBWE=0 traps MDSELR accesses at EL1/EL2 to EL3
    let rSelEl1EbweOff := dssRun (dssState .el1 mrsSel 0 31
      mdcrEl3EnStepopBit)
    let rSelEl2EbweOff := dssRun (dssState .el2 mrsSel 0 31
      mdcrEl3EnStepopBit)
    -- MDCR_EL3.EnSTEPOP=0 traps MDSTEPOP accesses at EL1/EL2 to EL3
    let rStepEl1EnOff := dssRun (dssState .el1 mrsStep 0 31
      mdcrEl3EbweBit)
    let rStepEl2EnOff := dssRun (dssState .el2 wrStep 0x77 31
      mdcrEl3EbweBit)
    -- EL2 MDCR_EL2 TDA/TDE traps take priority over EL3 EBWE trap
    let rSelEl2Trap := dssRun (dssState .el1 mrsSel 0 (31 ||| mdcrTdaBit)
      mdcrEl3EnStepopBit)
    let rSelBothTrap := dssRun (dssState .el1 mrsSel 0 (31 ||| mdcrTdaBit)
      (mdcrEl3EnStepopBit ||| mdcrEl3EbweBit))
    let rSelTdeTrap := dssRun (dssState .el1 wrSel 0x30
      (31 ||| mdcrTdeBit) mdcrEl3EbweBit)
    -- EL3 TDA traps after EBWE/EnSTEPOP is enabled
    let rSelEl1Tda3 := dssRun (dssState .el1 mrsSel 0 31
      (dssMdcrEl3All ||| mdcrTdaBit))
    let rStepEl2Tda3 := dssRun (dssState .el2 mrsStep 0 31
      (dssMdcrEl3All ||| mdcrTdaBit))
    -- Allowed accesses at EL1/EL2/EL3
    let rSelOk := dssRun (dssState .el1 mrsSel)
    let rStepOk := dssRun (dssState .el2 wrStep 0x1122334455667788)
    let rSelEl3Ok := dssRun (dssState .el3 mrsSel 0 0 0 0)
    -- FGT2 active-low read/write traps for MDSELR and MDSTEPOP
    let rSelFgtTrap := dssRun (dssState .el1 mrsSel 0 31 dssMdcrEl3All
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrEmbweBit)
      scrFgten2Bit 0 0 0)
    let rSelFgtOk := dssRun (dssState .el1 mrsSel 0 31 dssMdcrEl3All
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrEmbweBit)
      scrFgten2Bit 0 (dssBit 5) 0)
    let rStepWFgtTrap := dssRun (dssState .el1 wrStep 0x55 31 dssMdcrEl3All
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrEmbweBit)
      scrFgten2Bit 0 0 0)
    let rStepWFgtOk := dssRun (dssState .el1 wrStep 0x55 31 dssMdcrEl3All
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrEmbweBit)
      scrFgten2Bit 0 0 (dssBit 23))
    rSelEl1EbweOff.sys.currentEl = .el3 ∧
    rSelEl1EbweOff.cpu.pc = 0x600400 ∧
    rSelEl1EbweOff.sys.esrEl3 = esrForSysRegTrap .mdselrEl1 false (x 0) ∧
    rSelEl2EbweOff.sys.currentEl = .el3 ∧
    rSelEl2EbweOff.cpu.pc = 0x600400 ∧
    rStepEl1EnOff.sys.currentEl = .el3 ∧
    rStepEl1EnOff.cpu.pc = 0x600400 ∧
    rStepEl1EnOff.sys.esrEl3 = esrForSysRegTrap .mdstepopEl1 false (x 0) ∧
    rStepEl2EnOff.sys.currentEl = .el3 ∧
    rStepEl2EnOff.cpu.pc = 0x600400 ∧
    rStepEl2EnOff.sys.esrEl3 = esrForSysRegTrap .mdstepopEl1 true (x 1) ∧
    rStepEl2EnOff.sys.fgt2.mdstepopEl1 = 0 ∧
    rSelEl2Trap.sys.currentEl = .el2 ∧
    rSelEl2Trap.cpu.pc = 0x800400 ∧
    rSelEl2Trap.sys.esrEl2 = esrForSysRegTrap .mdselrEl1 false (x 0) ∧
    rSelBothTrap.sys.currentEl = .el2 ∧
    rSelBothTrap.cpu.pc = 0x800400 ∧
    rSelTdeTrap.sys.currentEl = .el2 ∧
    rSelTdeTrap.cpu.pc = 0x800400 ∧
    rSelTdeTrap.sys.esrEl2 = esrForSysRegTrap .mdselrEl1 true (x 1) ∧
    rSelEl1Tda3.sys.currentEl = .el3 ∧
    rSelEl1Tda3.cpu.pc = 0x600400 ∧
    rStepEl2Tda3.sys.currentEl = .el3 ∧
    rStepEl2Tda3.cpu.pc = 0x600400 ∧
    rSelOk.sys.currentEl = .el1 ∧ rSelOk.cpu.pc = 0x2004 ∧
    rStepOk.sys.currentEl = .el2 ∧ rStepOk.cpu.pc = 0x2004 ∧
    rStepOk.sys.fgt2.mdstepopEl1 = 0x55667788 ∧
    rSelEl3Ok.sys.currentEl = .el3 ∧ rSelEl3Ok.cpu.pc = 0x2004 ∧
    rSelFgtTrap.sys.currentEl = .el2 ∧
    rSelFgtTrap.cpu.pc = 0x800400 ∧
    rSelFgtTrap.sys.esrEl2 = esrForSysRegTrap .mdselrEl1 false (x 0) ∧
    rSelFgtOk.sys.currentEl = .el1 ∧ rSelFgtOk.cpu.pc = 0x2004 ∧
    rStepWFgtTrap.sys.currentEl = .el2 ∧
    rStepWFgtTrap.cpu.pc = 0x800400 ∧
    rStepWFgtTrap.sys.esrEl2 = esrForSysRegTrap .mdstepopEl1 true (x 1) ∧
    rStepWFgtOk.sys.currentEl = .el1 ∧ rStepWFgtOk.cpu.pc = 0x2004 ∧
    rStepWFgtOk.sys.fgt2.mdstepopEl1 = 0x55 := by
  native_decide

def dssCtrl (typ priv bas : UInt64) : UInt64 :=
  (1 : UInt64) ||| (priv <<< 1) ||| (typ <<< 3) ||| (bas <<< 5)

theorem debug_step_sel_extended_bpwp_gating :
    let movz := encode (.movz (x 2) 0x55 0)
    let m0 := dssState .el1 movz
    -- Configure slot 16 through MDSELR bank 1 alias DBGBVR/BCR<0>
    let mBank1 := writeSysReg m0 .mdselrEl1 0x10
    let mBp := writeSysReg
      (writeSysReg mBank1 (.dbgbvr 0) 0x2000) (.dbgbcr 0) (dssCtrl 0 1 0xF)
    let rHit := dssRun mBp
    let rNoMde := dssRun { mBp with sys := { mBp.sys with
      mdscrEl1 := dbgMdscrKdeBit ||| dbgMdscrEmbweBit } }
    let rNoKde := dssRun { mBp with sys := { mBp.sys with
      mdscrEl1 := dbgMdscrMdeBit ||| dbgMdscrEmbweBit } }
    let rNoEmbwe := dssRun { mBp with sys := { mBp.sys with
      mdscrEl1 := dbgMdscrMdeBit ||| dbgMdscrKdeBit } }
    let rNoEl2Ebwe := dssRun { mBp with sys := { mBp.sys with
      mdcrEl2 := 31 } }
    let rNoEl3Ebwe := dssRun { mBp with sys := { mBp.sys with
      mdcrEl3 := mdcrEl3EnStepopBit } }
    -- Watchpoint on slot 16 (bank 1 alias DBGWVR/WCR<0>)
    let strInstr := encode (.str64 (x 0) (x 1) 0)
    let wBase := dssState .el1 strInstr
    let wBank1 := writeSysReg wBase .mdselrEl1 0x10
    let mWp := writeSysReg
      (writeSysReg wBank1 (.dbgwvr 0) 0x3000) (.dbgwcr 0) (dssCtrl 2 1 0xFF)
    let mWp := { mWp with cpu := { mWp.cpu with regs := mWp.cpu.regs.set (x 1) 0x3000 } }
    let rWpHit := dssRun mWp
    let rWpNoEmbwe := dssRun { mWp with sys := { mWp.sys with
      mdscrEl1 := dbgMdscrMdeBit ||| dbgMdscrKdeBit } }
    rHit.sys.currentEl = .el1 ∧
    rHit.cpu.pc = 0x400200 ∧
    rHit.sys.elrEl1 = 0x2000 ∧
    rHit.sys.esrEl1 = esrForHwBreakpoint true ∧
    rHit.cpu.getReg (x 2) = 0 ∧
    mBp.sys.debug.bvr.getD 16 0 = 0x2000 ∧
    rNoMde.cpu.pc = 0x2004 ∧ rNoMde.cpu.getReg (x 2) = 0x55 ∧
    rNoKde.cpu.pc = 0x2004 ∧ rNoKde.cpu.getReg (x 2) = 0x55 ∧
    rNoEmbwe.cpu.pc = 0x2004 ∧ rNoEmbwe.cpu.getReg (x 2) = 0x55 ∧
    rNoEl2Ebwe.cpu.pc = 0x2004 ∧ rNoEl2Ebwe.cpu.getReg (x 2) = 0x55 ∧
    rNoEl3Ebwe.cpu.pc = 0x2004 ∧ rNoEl3Ebwe.cpu.getReg (x 2) = 0x55 ∧
    rWpHit.sys.currentEl = .el1 ∧
    rWpHit.cpu.pc = 0x400200 ∧
    rWpHit.sys.esrEl1 = esrForWatchpoint true true ∧
    rWpNoEmbwe.cpu.pc = 0x2004 ∧
    mWp.sys.debug.wvr.getD 16 0 = 0x3000 := by
  native_decide
