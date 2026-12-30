-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SCXTNUM software context number registers SCXTNUM_EL0/1/2/3:
    MRS/MSR encodings, privilege classes, HCR_EL2.EnSCXT and SCR_EL3.EnSCXT
    traps, HFGRTR/HFGWTR bits 30/31 fine-grained traps and VHE redirection. -/

theorem scxtnum_encodings :
    encode (.mrs (x 0) .scxtnumEl0) = 0xD53BD0E0 ∧
    encode (.msr .scxtnumEl0 (x 1)) = 0xD51BD0E1 ∧
    encode (.mrs (x 0) .scxtnumEl1) = 0xD538D0E0 ∧
    encode (.msr .scxtnumEl1 (x 1)) = 0xD518D0E1 ∧
    encode (.mrs (x 0) .scxtnumEl2) = 0xD53CD0E0 ∧
    encode (.mrs (x 0) .scxtnumEl3) = 0xD53ED0E0 ∧
    decode? 0xD53BD0E0 = some (.mrs (x 0) .scxtnumEl0) ∧
    decode? 0xD51BD0E1 = some (.msr .scxtnumEl0 (x 1)) ∧
    decode? 0xD538D0E0 = some (.mrs (x 0) .scxtnumEl1) ∧
    decode? 0xD53CD0E0 = some (.mrs (x 0) .scxtnumEl2) ∧
    decode? 0xD53ED0E0 = some (.mrs (x 0) .scxtnumEl3) ∧
    sysRegClass .scxtnumEl0 = .el0 ∧
    sysRegClass .scxtnumEl1 = .el1 ∧
    sysRegClass .scxtnumEl2 = .el2 ∧
    sysRegClass .scxtnumEl3 = .el3 := by
  decide +kernel

def scxtState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr scr hfgrtr hfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, scrEl3 := scr,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def scxtRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def scxtBits : UInt64 := hcrEnscxtBit ||| scrEnscxtBit
def scxtBit30 : UInt64 := (1 : UInt64) <<< 30
def scxtBit31 : UInt64 := (1 : UInt64) <<< 31

theorem scxtnum_rw_and_vhe :
    let prog0 := (Memory.zero.write32 0x2000
        (encode (.msr .scxtnumEl0 (x 1)))).write32 0x2004
        (encode (.mrs (x 0) .scxtnumEl0))
    let b0 := scxtState .el0 0 0x1122334455667788 scxtBits scxtBits
    let s0 := { b0 with cpu := { b0.cpu with mem := prog0 } }
    let s1 := scxtRun s0
    let s2 := scxtRun s1
    let w1 := writeSysReg (scxtState .el1 0) .scxtnumEl1 0xA1
    let w2 := writeSysReg (scxtState .el2 0) .scxtnumEl2 0xB2
    let w3 := writeSysReg (scxtState .el3 0) .scxtnumEl3 0xC3
    let vheBase := scxtState .el2 0 0 (hcrE2hBit) (scrEnscxtBit)
    let vheW := writeSysReg { vheBase with sys := { vheBase.sys with
      hcrEl2 := hcrE2hBit ||| hcrEnscxtBit } } .scxtnumEl1 0xD4
    s1.sys.fgt2.scxtnumEl0 = 0x1122334455667788 ∧
    s2.cpu.getReg (x 0) = 0x1122334455667788 ∧
    s2.cpu.pc = 0x2008 ∧
    s2.sys.currentEl = .el0 ∧
    readSysReg w1 .scxtnumEl1 = 0xA1 ∧
    readSysReg w2 .scxtnumEl2 = 0xB2 ∧
    readSysReg w3 .scxtnumEl3 = 0xC3 ∧
    vheW.sys.fgt2.scxtnumEl2 = 0xD4 ∧
    vheW.sys.fgt2.scxtnumEl1 = 0 ∧
    readSysReg vheW .scxtnumEl1 = 0xD4 := by
  native_decide

theorem scxtnum_enable_traps :
    let rd0 := encode (.mrs (x 0) .scxtnumEl0)
    let rd1 := encode (.mrs (x 0) .scxtnumEl1)
    let rd2 := encode (.mrs (x 0) .scxtnumEl2)
    let wr0 := encode (.msr .scxtnumEl0 (x 1))
    let hcrDenied := scxtRun (scxtState .el1 rd1 0 0 scrEnscxtBit)
    let scrDenied := scxtRun (scxtState .el0 rd0 0 hcrEnscxtBit 0)
    let el2ScrDenied := scxtRun (scxtState .el2 rd2 0 hcrEnscxtBit 0)
    let el0Priv := scxtRun (scxtState .el0 rd1 0 scxtBits scxtBits)
    let el0Write := scxtRun (scxtState .el0 wr0 0x55 scxtBits scxtBits)
    hcrDenied.sys.currentEl = .el2 ∧
    hcrDenied.cpu.pc = 0x800400 ∧
    hcrDenied.sys.esrEl2 = esrForSysRegTrap .scxtnumEl1 false (x 0) ∧
    scrDenied.sys.currentEl = .el3 ∧
    scrDenied.cpu.pc = 0x600400 ∧
    scrDenied.sys.esrEl3 = esrForSysRegTrap .scxtnumEl0 false (x 0) ∧
    el2ScrDenied.sys.currentEl = .el3 ∧
    el2ScrDenied.cpu.pc = 0x600400 ∧
    el2ScrDenied.sys.esrEl3 = esrForSysRegTrap .scxtnumEl2 false (x 0) ∧
    el0Priv.sys.currentEl = .el1 ∧
    el0Priv.cpu.pc = 0x400400 ∧
    el0Priv.sys.esrEl1 = esrForSysRegTrap .scxtnumEl1 false (x 0) ∧
    el0Write.sys.currentEl = .el0 ∧
    el0Write.cpu.pc = 0x2004 ∧
    el0Write.sys.fgt2.scxtnumEl0 = 0x55 := by
  native_decide

theorem scxtnum_fgt_traps :
    let rd0 := encode (.mrs (x 0) .scxtnumEl0)
    let rd1 := encode (.mrs (x 1) .scxtnumEl1)
    let wr0 := encode (.msr .scxtnumEl0 (x 1))
    let fgtScr := scrEnscxtBit ||| scrFgtenBit
    let fgt0 := scxtRun (scxtState .el0 rd0 0 scxtBits fgtScr
      scxtBit31 0)
    let fgt0w := scxtRun (scxtState .el0 wr0 0x77 scxtBits fgtScr
      0 scxtBit31)
    let fgt1 := scxtRun (scxtState .el1 rd1 0 scxtBits fgtScr
      scxtBit30 0)
    fgt0.sys.currentEl = .el2 ∧
    fgt0.cpu.pc = 0x800400 ∧
    fgt0.sys.esrEl2 = esrForSysRegTrap .scxtnumEl0 false (x 0) ∧
    fgt0w.sys.currentEl = .el2 ∧
    fgt0w.cpu.pc = 0x800400 ∧
    fgt0w.sys.esrEl2 = esrForSysRegTrap .scxtnumEl0 true (x 1) ∧
    fgt1.sys.currentEl = .el2 ∧
    fgt1.cpu.pc = 0x800400 ∧
    fgt1.sys.esrEl2 = esrForSysRegTrap .scxtnumEl1 false (x 1) := by
  native_decide
