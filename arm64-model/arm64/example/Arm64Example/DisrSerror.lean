-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_RAS / FEAT_E3DSE deferred interrupt status and virtual SError
    syndrome registers DISR_EL1/VDISR_EL2/VDISR_EL3/VSESR_EL2/VSESR_EL3:
    encodings/decoding, masks, NV2 offsets, EL0/EL1/EL2 undefined and
    trap behavior, DISR_EL1 redirection to VDISR_EL2/VDISR_EL3 or zero
    under HCR_EL2.AMO / HCRX_EL2.TMEA / SCR_EL3.EnDSE / SCR_EL3.EA, and
    ESB deferral of physical, virtual and delegated SErrors. -/

def disrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def disrState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) (hcrx : UInt64 := 0)
    (aFlag : Bool := false) (serror : Bool := false)
    (vsesr2 : UInt64 := 0) (vsesr3 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    serrorPending := serror
    sys := { currentEl := el,
             pstate := { el := el, spSel := true, i := true, a := aFlag },
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             fgt2 := { vsesrEl2 := vsesr2, vsesrEl3 := vsesr3 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem disr_encodings_masks_and_nv2 :
    vsesrSyndromeMask = 0x1FFFFFF ∧
    disrDeferredABit = 0x80000000 ∧
    encode (.mrs (x 0) .disrEl1) = 0xD538C120 ∧
    encode (.mrs (x 0) .vdisrEl2) = 0xD53CC120 ∧
    encode (.mrs (x 0) .vdisrEl3) = 0xD53EC120 ∧
    encode (.mrs (x 0) .vsesrEl2) = 0xD53C5260 ∧
    encode (.mrs (x 0) .vsesrEl3) = 0xD53E5260 ∧
    decode? 0xD538C120 = some (.mrs (x 0) .disrEl1) ∧
    decode? 0xD53CC120 = some (.mrs (x 0) .vdisrEl2) ∧
    decode? 0xD53EC120 = some (.mrs (x 0) .vdisrEl3) ∧
    decode? 0xD53C5260 = some (.mrs (x 0) .vsesrEl2) ∧
    decode? 0xD53E5260 = some (.mrs (x 0) .vsesrEl3) ∧
    sysRegClass .disrEl1 = .el1 ∧
    sysRegClass .vdisrEl2 = .el2 ∧
    sysRegClass .vdisrEl3 = .el3 ∧
    sysRegClass .vsesrEl2 = .el2 ∧
    sysRegClass .vsesrEl3 = .el3 ∧
    readSysReg (writeSysReg ({} : MachineState) .disrEl1 0xABCDEF01)
      .disrEl1 = 0xABCDEF01 ∧
    readSysReg (writeSysReg ({} : MachineState) .vdisrEl2 0x12345678)
      .vdisrEl2 = 0x12345678 ∧
    readSysReg (writeSysReg ({} : MachineState) .vdisrEl3 0x87654321)
      .vdisrEl3 = 0x87654321 ∧
    readSysReg (writeSysReg ({} : MachineState) .vsesrEl2
      0xFFFFFFFFFFFFFFFF) .vsesrEl2 = 0x1FFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .vsesrEl3
      0xFFFFFFFFFFFFFFFF) .vsesrEl3 = 0x1FFFFFF ∧
    nv2RedirectOffset? (disrState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit))
      .vdisrEl2 = some 0x500 ∧
    nv2RedirectOffset? (disrState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit))
      .vsesrEl2 = some 0x508 := by
  native_decide

theorem disr_access_redirection_and_traps :
    let mBase := disrState .el1 .nop
    let mAm := { mBase with sys := { mBase.sys with
      hcrEl2 := hcrAmoBit } }
    let mTmea := { mBase with sys := { mBase.sys with
      scrEl3 := scrHxenBit, hcrxEl2 := hcrxTmeaBit } }
    let mDse := { mBase with sys := { mBase.sys with
      scrEl3 := scrEnDseBit ||| scrEaBit } }
    let mEa := { mBase with sys := { mBase.sys with scrEl3 := scrEaBit } }
    let mEl2 := writeSysReg (writeSysReg (disrState .el2 .nop)
      .vdisrEl3 0x33) .vdisrEl2 0x22
    let mEl2Ea := { mEl2 with sys := { mEl2.sys with scrEl3 := scrEaBit } }
    let mEl2Dse := { mEl2 with sys := { mEl2.sys with
      scrEl3 := scrEnDseBit ||| scrEaBit } }
    let wBaseDisr := writeSysReg mBase .disrEl1 0x1234
    let wAmDisr := writeSysReg mAm .disrEl1 0x4444
    let wBaseV2 := writeSysReg mBase .vdisrEl2 0x5555
    let wTmea := writeSysReg mTmea .disrEl1 0x6666
    let wDse := writeSysReg mDse .disrEl1 0x7777
    let wEa := writeSysReg mEa .disrEl1 0x8888
    let wEl2 := writeSysReg mEl2 .disrEl1 0x1212
    let wEl2Dse := writeSysReg mEl2Dse .disrEl1 0x3434
    let wEl2Ea := writeSysReg mEl2Ea .disrEl1 0x5656
    let rEl0Disr := disrRunWord (disrState .el0 (.mrs (x 0) .disrEl1))
    let rEl0Vdisr := disrRunWord (disrState .el0 (.mrs (x 0) .vdisrEl2))
    let rEl0Vsesr3 := disrRunWord (disrState .el0 (.mrs (x 0) .vsesrEl3))
    let rEl1VdisrTrap := disrRunWord (disrState .el1 (.mrs (x 0) .vdisrEl2)
      (hcr := hcrNvBit))
    let rEl1VsesrTrap := disrRunWord (disrState .el1
      (.msr .vsesrEl2 (x 1)) 0x55 (hcr := hcrNvBit))
    let rEl2Vdisr := disrRunWord (disrState .el2 (.mrs (x 0) .vdisrEl2))
    let rEl3Vsesr := disrRunWord (disrState .el3 (.msr .vsesrEl3 (x 1))
      0x1ABCD)
    let rEl2Vdisr3 := disrRunWord (disrState .el2 (.mrs (x 0) .vdisrEl3))
    wBaseDisr.sys.fgt2.disrEl1 = 0x1234 ∧
    readSysReg wBaseDisr .disrEl1 = 0x1234 ∧
    wAmDisr.sys.fgt2.vdisrEl2 = 0x4444 ∧
    wAmDisr.sys.fgt2.disrEl1 = 0 ∧
    readSysReg wAmDisr .disrEl1 = 0x4444 ∧
    readSysReg wBaseV2 .disrEl1 = 0 ∧
    readSysReg wBaseV2 .vdisrEl2 = 0x5555 ∧
    wTmea.sys.fgt2.vdisrEl2 = 0x6666 ∧
    wDse.sys.fgt2.vdisrEl3 = 0x7777 ∧
    wEa.sys.fgt2.disrEl1 = 0 ∧
    readSysReg mEa .disrEl1 = 0 ∧
    wEl2.sys.fgt2.disrEl1 = 0x1212 ∧
    wEl2.sys.fgt2.vdisrEl2 = 0x22 ∧
    wEl2.sys.fgt2.vdisrEl3 = 0x33 ∧
    readSysReg wEl2 .disrEl1 = 0x1212 ∧
    wEl2Dse.sys.fgt2.vdisrEl3 = 0x3434 ∧
    readSysReg wEl2Dse .disrEl1 = 0x3434 ∧
    wEl2Ea.sys.fgt2.disrEl1 = 0 ∧
    readSysReg wEl2Ea .disrEl1 = 0 ∧
    rEl0Disr.sys.currentEl = .el1 ∧ rEl0Disr.cpu.pc = 0x400400 ∧
    rEl0Disr.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Vdisr.sys.currentEl = .el1 ∧ rEl0Vdisr.cpu.pc = 0x400400 ∧
    rEl0Vdisr.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Vsesr3.sys.currentEl = .el1 ∧ rEl0Vsesr3.cpu.pc = 0x400400 ∧
    rEl0Vsesr3.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1VdisrTrap.sys.currentEl = .el2 ∧
    rEl1VdisrTrap.cpu.pc = 0x800400 ∧
    rEl1VdisrTrap.sys.esrEl2 = esrForSysRegTrap .vdisrEl2 false (x 0) ∧
    rEl1VsesrTrap.sys.currentEl = .el2 ∧
    rEl1VsesrTrap.cpu.pc = 0x800400 ∧
    rEl1VsesrTrap.sys.esrEl2 = esrForSysRegTrap .vsesrEl2 true (x 1) ∧
    rEl2Vdisr.sys.currentEl = .el2 ∧ rEl2Vdisr.cpu.pc = 0x2004 ∧
    rEl3Vsesr.sys.currentEl = .el3 ∧ rEl3Vsesr.cpu.pc = 0x2004 ∧
    rEl3Vsesr.sys.fgt2.vsesrEl3 = 0x1ABCD ∧
    rEl2Vdisr3.sys.currentEl = .el2 ∧ rEl2Vdisr3.cpu.pc = 0x800200 ∧
    rEl2Vdisr3.sys.esrEl2 = esrForUndefinedInstruction := by
  native_decide

theorem esb_defers_physical_virtual_and_delegated_errors :
    let mPhys := disrState .el1 .nop (aFlag := true) (serror := true)
    let rPhys := esbOperation mPhys
    let mPhysUnmasked := disrState .el1 .nop (aFlag := false)
      (serror := true)
    let rPhysUnmasked := esbOperation mPhysUnmasked
    let mVirtual := disrState .el1 .nop (hcr := hcrAmoBit ||| hcrVseBit)
      (aFlag := true) (vsesr2 := 0x12345)
    let rVirtual := esbOperation mVirtual
    let mDelegated := disrState .el1 .nop
      (scr := scrEnDseBit ||| scrEaBit ||| scrDseBit)
      (aFlag := true) (vsesr3 := 0x1ABCD)
    let rDelegated := esbOperation mDelegated
    rPhys.serrorPending = false ∧
    rPhys.sys.fgt2.disrEl1 = 0x80000000 ∧
    rPhysUnmasked.serrorPending = true ∧
    rPhysUnmasked.sys.fgt2.disrEl1 = 0 ∧
    virtualSerrorPending mVirtual = true ∧
    rVirtual.sys.fgt2.vdisrEl2 = 0x80012345 ∧
    (rVirtual.sys.hcrEl2 &&& hcrVseBit) = 0 ∧
    delegatedSerrorPending mDelegated = true ∧
    delegatedSerrorTargetOf mDelegated = .masked ∧
    rDelegated.sys.fgt2.vdisrEl3 = 0x8001ABCD ∧
    (rDelegated.sys.scrEl3 &&& scrDseBit) = 0 := by
  native_decide
