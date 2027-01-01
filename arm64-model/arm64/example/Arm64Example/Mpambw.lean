-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_MPAM_PE_BW_CTRL PE-side bandwidth control registers
    MPAMBWIDR_EL1, MPAMBWCAP_EL2, MPAMBWSM_EL1, MPAMBW0/1_EL1,
    MPAMBW2_EL2 and MPAMBW3_EL3: encodings, writable masks, ID value,
    MPAM3_EL3.TRAPLOWER / MPAMBW3_EL3.nTRAPLOWER EL3 traps, MPAMBW2_EL2
    nTRAP EL2 traps, NV2 offsets, VHE MPAMBW1_EL1 alias, and access
    privilege checks. -/

def bwRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def bwState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def bwAllowLower (m : MachineState) : MachineState :=
  let m := { m with sys := { m.sys with fgt2 :=
    { m.sys.fgt2 with mpam3El3 := 0 } } }
  { m with sys := { m.sys with mte :=
    { m.sys.mte with mpambw3El3 := (1 : UInt64) <<< 49 } } }

theorem mpambw_encodings_masks_and_constants :
    mpambwIdrValue = 0x10 ∧
    mpambwCtrlWritableMask = 0x60000000FFFFFFFF ∧
    mpambw2WritableMask = 0x601E0000FFFFFFFF ∧
    mpambw3WritableMask = 0x60020000FFFFFFFF ∧
    mpambwCapWritableMask = 0x40000000FFFFFFFF ∧
    encode (.mrs (x 0) .mpambwIdrEl1) = 0xD538A4A0 ∧
    encode (.mrs (x 0) .mpambwCapEl2) = 0xD53CA5C0 ∧
    encode (.mrs (x 0) .mpambwSmEl1) = 0xD538A5E0 ∧
    encode (.mrs (x 0) .mpambw0El1) = 0xD538A5A0 ∧
    encode (.mrs (x 0) .mpambw1El1) = 0xD538A580 ∧
    encode (.mrs (x 0) .mpambw2El2) = 0xD53CA580 ∧
    encode (.mrs (x 0) .mpambw3El3) = 0xD53EA580 ∧
    decode? 0xD538A4A0 = some (.mrs (x 0) .mpambwIdrEl1) ∧
    decode? 0xD53CA5C0 = some (.mrs (x 0) .mpambwCapEl2) ∧
    decode? 0xD538A5E0 = some (.mrs (x 0) .mpambwSmEl1) ∧
    decode? 0xD538A5A0 = some (.mrs (x 0) .mpambw0El1) ∧
    decode? 0xD538A580 = some (.mrs (x 0) .mpambw1El1) ∧
    decode? 0xD53CA580 = some (.mrs (x 0) .mpambw2El2) ∧
    decode? 0xD53EA580 = some (.mrs (x 0) .mpambw3El3) ∧
    sysRegClass .mpambwIdrEl1 = .el1 ∧
    sysRegClass .mpambwCapEl2 = .el2 ∧
    sysRegClass .mpambwSmEl1 = .el1 ∧
    sysRegClass .mpambw0El1 = .el1 ∧
    sysRegClass .mpambw1El1 = .el1 ∧
    sysRegClass .mpambw2El2 = .el2 ∧
    sysRegClass .mpambw3El3 = .el3 ∧
    readSysReg ({} : MachineState) .mpambwIdrEl1 = 0x10 ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambw0El1
      0xFFFFFFFFFFFFFFFF) .mpambw0El1 = 0x60000000FFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambw1El1
      0xFFFFFFFFFFFFFFFF) .mpambw1El1 = 0x60000000FFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambwSmEl1
      0xFFFFFFFFFFFFFFFF) .mpambwSmEl1 = 0x60000000FFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambw2El2
      0xFFFFFFFFFFFFFFFF) .mpambw2El2 = 0x601E0000FFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambw3El3
      0xFFFFFFFFFFFFFFFF) .mpambw3El3 = 0x60020000FFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .mpambwCapEl2
      0xFFFFFFFFFFFFFFFF) .mpambwCapEl2 = 0x40000000FFFFFFFF ∧
    nv2RedirectOffset? (bwState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit))
      .mpambwCapEl2 = some 0x910 ∧
    nv2RedirectOffset? (bwState .el1 .nop
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) .mpambw1El1 =
      some 0x908 ∧
    vheSysRegRedirect (bwState .el2 .nop (hcr := hcrE2hBit)) .mpambw1El1 =
      .mpambw2El2 := by
  native_decide

theorem mpambw_access_traps_and_nv2 :
    let rIdr := bwRunWord
      (writeSysReg (bwAllowLower (bwState .el1 (.mrs (x 0) .mpambwIdrEl1)))
        .mpambw2El2 (0x1E000000000000))
    let mBw0 := bwAllowLower (bwState .el1 (.msr .mpambw0El1 (x 1)) 0x55)
    let rBw0W2 := bwRunWord (writeSysReg mBw0 .mpambw2El2 (0x1E000000000000))
    let rTrap3 := bwRunWord (bwState .el1 (.mrs (x 0) .mpambw0El1))
    let rTrap2 := bwRunWord
      (writeSysReg (bwAllowLower (bwState .el1 (.mrs (x 0) .mpambw0El1)))
        .mpambw2El2 ((0x16 : UInt64) <<< 48))
    let rEl2W := bwRunWord (bwAllowLower
      (bwState .el2 (.msr .mpambw2El2 (x 1)) 0x1E000000000000))
    let rEl2Trap3 := bwRunWord (bwState .el2 (.mrs (x 0) .mpambw0El1))
    let rEl1Bw3 := bwRunWord
      (bwAllowLower (bwState .el1 (.mrs (x 0) .mpambw3El3)))
    let rEl2Bw3 := bwRunWord
      (bwAllowLower (bwState .el2 (.mrs (x 0) .mpambw3El3)))
    let rEl3Bw3W := bwRunWord (bwState .el3 (.msr .mpambw3El3 (x 1))
      (((1 : UInt64) <<< 49) ||| 0x100))
    let rCapNoNv := bwRunWord (bwAllowLower
      (bwState .el1 (.mrs (x 0) .mpambwCapEl2)))
    let rCapNv := bwRunWord (writeSysReg
      (bwAllowLower (bwState .el1 (.mrs (x 0) .mpambwCapEl2) 0 0 hcrNvBit))
      .mpambw2El2 (0x1E000000000000))
    rIdr.sys.currentEl = .el1 ∧ rIdr.cpu.pc = 0x2004 ∧
    rIdr.cpu.getReg (x 0) = 0x10 ∧
    rBw0W2.sys.currentEl = .el1 ∧ rBw0W2.cpu.pc = 0x2004 ∧
    rBw0W2.sys.mte.mpambw0El1 = 0x55 ∧
    rTrap3.sys.currentEl = .el3 ∧ rTrap3.cpu.pc = 0x600400 ∧
    rTrap3.sys.esrEl3 = esrForSysRegTrap .mpambw0El1 false (x 0) ∧
    rTrap2.sys.currentEl = .el2 ∧ rTrap2.cpu.pc = 0x800400 ∧
    rTrap2.sys.esrEl2 = esrForSysRegTrap .mpambw0El1 false (x 0) ∧
    rEl2W.sys.currentEl = .el2 ∧ rEl2W.cpu.pc = 0x2004 ∧
    rEl2W.sys.mte.mpambw2El2 = 0x1E000000000000 ∧
    rEl2Trap3.sys.currentEl = .el3 ∧ rEl2Trap3.cpu.pc = 0x600400 ∧
    rEl2Trap3.sys.esrEl3 = esrForSysRegTrap .mpambw0El1 false (x 0) ∧
    rEl1Bw3.sys.currentEl = .el1 ∧ rEl1Bw3.cpu.pc = 0x400200 ∧
    rEl1Bw3.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2Bw3.sys.currentEl = .el2 ∧ rEl2Bw3.cpu.pc = 0x800200 ∧
    rEl2Bw3.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3Bw3W.sys.currentEl = .el3 ∧ rEl3Bw3W.cpu.pc = 0x2004 ∧
    rEl3Bw3W.sys.mte.mpambw3El3 =
      (((1 : UInt64) <<< 49) ||| 0x100) ∧
    rCapNoNv.sys.currentEl = .el1 ∧ rCapNoNv.cpu.pc = 0x400200 ∧
    rCapNoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rCapNv.sys.currentEl = .el2 ∧ rCapNv.cpu.pc = 0x800400 ∧
    rCapNv.sys.esrEl2 = esrForSysRegTrap .mpambwCapEl2 false (x 0) := by
  native_decide
