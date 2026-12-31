-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! TRBE follow-up: TRBSR_EL12 VHE alias, TRBMPAM_EL1 with MDCR_EL3.EnTB2
    and FGT2 nTRBMPAM bit 22, TRBSR_EL1 EL2 host NSTB/TRBEE traps, TRBSR
    NV2 memory redirection at offset 0x860, and TRFCR EE gating. -/

def trbeMdcr2Ok : UInt64 := (1 : UInt64) <<< 24
def trbeMdcr3Ok : UInt64 := (1 : UInt64) <<< 24
def trbeTrbeeOk : UInt64 := (1 : UInt64) <<< 53
def trbeEnTb2Ok : UInt64 := (1 : UInt64) <<< 39

def tbmState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0)
    (mdcr2 : UInt64 := trbeMdcr2Ok)
    (mdcr3 : UInt64 := trbeMdcr3Ok)
    (hdfgrtr2 : UInt64 := 0) (hdfgwtr2 : UInt64 := 0)
    (vncr : UInt64 := 0) (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tbmRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem trbe_more_constants_and_encodings :
    trbmpamWritableMask = 0x7FFFFFF ∧
    nv2TrbsrOffset = 0x860 ∧
    mdcrEl3EnTb2Bit = 0x8000000000 ∧
    encode (.mrs (x 0) .trbsrEl12) = 0xD53D9B60 ∧
    encode (.msr .trbsrEl12 (x 1)) = 0xD51D9B61 ∧
    encode (.mrs (x 0) .trbmpamEl1) = 0xD5389BA0 ∧
    encode (.msr .trbmpamEl1 (x 1)) = 0xD5189BA1 ∧
    decode? 0xD53D9B60 = some (.mrs (x 0) .trbsrEl12) ∧
    decode? 0xD51D9B61 = some (.msr .trbsrEl12 (x 1)) ∧
    decode? 0xD5389BA0 = some (.mrs (x 0) .trbmpamEl1) ∧
    decode? 0xD5189BA1 = some (.msr .trbmpamEl1 (x 1)) ∧
    sysRegClass .trbsrEl12 = .el2 ∧
    sysRegClass .trbmpamEl1 = .el1 ∧
    fgt2DebugReadBit? .trbmpamEl1 = some 22 ∧
    fgt2DebugWriteBit? .trbmpamEl1 = some 22 ∧
    let mNv7 := writeSysReg (writeSysReg (writeSysReg
      (tbmState .el1 0 (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
        (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk)) .trfcrEl1 0x100)
        .trfcrEl2 0x100) .vncrEl2 0x100000
    let mNv7NoEl1 := writeSysReg (writeSysReg
      (tbmState .el1 0 (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
        (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk)) .trfcrEl2 0x100) .vncrEl2 0x100000
    let mNv7NoTrbee := writeSysReg (writeSysReg (writeSysReg
      (tbmState .el1 0 (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
        (mdcr3 := trbeMdcr3Ok)) .trfcrEl1 0x100) .trfcrEl2 0x100)
        .vncrEl2 0x100000
    let mNv5 := writeSysReg
      (tbmState .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)
        (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk)) .vncrEl2 0x100000
    nv2RedirectOffset? mNv7 .trbsrEl1 = some 0x860 ∧
    nv2RedirectOffset? mNv7 .trbsrEl12 = none ∧
    nv2RedirectAddress? mNv7 .trbsrEl1 = some 0x100860 ∧
    nv2RedirectOffset? mNv7NoEl1 .trbsrEl1 = none ∧
    nv2RedirectOffset? mNv7NoTrbee .trbsrEl1 = none ∧
    nv2RedirectOffset? mNv5 .trbsrEl12 = some 0x860 ∧
    nv2RedirectAddress? mNv5 .trbsrEl12 = some 0x100860 ∧
    nv2RedirectOffset? mNv5 .trbsrEl1 = none := by
  decide +kernel

theorem trbe_more_register_masks_and_aliases :
    let m0 := tbmState .el1 0
    let mPam := writeSysReg m0 .trbmpamEl1 0xFFFFFFFFFFFFFFFF
    let host := tbmState .el2 0 (hcr := hcrE2hBit)
    let mHostSr12 := writeSysReg host .trbsrEl12 0x4567
    let el3Host := tbmState .el3 0 (hcr := hcrE2hBit)
    let mEl3Sr12 := writeSysReg el3Host .trbsrEl12 0x1234
    let hostEe := writeSysReg (tbmState .el2 0 (hcr := hcrE2hBit)
      (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk)) .trfcrEl2 0x100
    let mHostEe := writeSysReg hostEe .trbsrEl1 0x3340
    let mHostNoEe := writeSysReg host .trbsrEl1 0x1220
    readSysReg mPam .trbmpamEl1 = 0x7FFFFFF ∧
    readSysReg (writeSysReg host .trbsrEl1 0x1234) .trbsrEl12 = 0x1234 ∧
    mHostSr12.sys.fgt2.trbsrEl1 = 0x4567 ∧
    readSysReg mHostSr12 .trbsrEl12 = 0x4567 ∧
    mEl3Sr12.sys.fgt2.trbsrEl1 = 0x1234 ∧
    readSysReg mEl3Sr12 .trbsrEl12 = 0x1234 ∧
    trfcrEl2EeActive hostEe = true ∧
    mHostEe.sys.fgt2.trbsrEl2 = 0x3340 ∧
    mHostEe.sys.fgt2.trbsrEl1 = 0 ∧
    readSysReg mHostEe .trbsrEl1 = 0x3340 ∧
    mHostNoEe.sys.fgt2.trbsrEl1 = 0x1220 ∧
    mHostNoEe.sys.fgt2.trbsrEl2 = 0 ∧
    trfcrEl2EeActive host = false ∧
    readSysReg (writeSysReg host .trfcrEl2 0x100) .trbsrEl1 = 0 := by
  native_decide

theorem trbe_more_access_traps :
    let rdSr12 := encode (.mrs (x 0) .trbsrEl12)
    let wrSr12 := encode (.msr .trbsrEl12 (x 1))
    let rdSr1 := encode (.mrs (x 0) .trbsrEl1)
    let rdPam := encode (.mrs (x 0) .trbmpamEl1)
    let wrPam := encode (.msr .trbmpamEl1 (x 1))
    let rSr12El0 := tbmRun (tbmState .el0 rdSr12 0)
    let rSr12Nv := tbmRun (tbmState .el1 rdSr12 0 (hcr := hcrNvBit))
    let memNv := Memory.zero.write64 0x100860 0x1122334455667788
    let rSr12NvMem := tbmRun (tbmState .el1 rdSr12 0
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x100000) (mem := memNv))
    let rSr12NvWr := tbmRun (tbmState .el1 wrSr12 0xABCD
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x100000))
    let rSr12El2Ok := tbmRun (tbmState .el2 rdSr12 0
      (hcr := hcrE2hBit))
    let rSr12El2Nstb := tbmRun (tbmState .el2 rdSr12 0
      (hcr := hcrE2hBit) (mdcr3 := 0))
    let rSr12El2NoHost := tbmRun (tbmState .el2 rdSr12 0)
    let rSr12El3Ok := tbmRun (tbmState .el3 rdSr12 0
      (hcr := hcrE2hBit))
    let rSr12El3NoHost := tbmRun (tbmState .el3 rdSr12 0)
    let mSr1Nv := writeSysReg (writeSysReg
      (tbmState .el1 rdSr1 0
        (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) (vncr := 0x100000)
        (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk) (mem := memNv))
      .trfcrEl1 0x100) .trfcrEl2 0x100
    let rSr1NvMem := tbmRun mSr1Nv
    let rSr1NvNotEe := tbmRun (tbmState .el1 rdSr1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) (vncr := 0x100000)
      (mdcr3 := trbeMdcr3Ok ||| trbeTrbeeOk) (mem := memNv))
    let rPamEl1Ok := tbmRun (tbmState .el1 rdPam 0
      (mdcr3 := trbeMdcr3Ok ||| trbeEnTb2Ok))
    let rPamEl1WrOk := tbmRun (tbmState .el1 wrPam 0xFFFFFFFFFFFFFFFF
      (mdcr3 := trbeMdcr3Ok ||| trbeEnTb2Ok))
    let rPamEl1EnOff := tbmRun (tbmState .el1 rdPam 0)
    let rPamEl1E2Off := tbmRun (tbmState .el1 rdPam 0
      (mdcr2 := 0) (mdcr3 := 0))
    let rPamEl2Ok := tbmRun (tbmState .el2 rdPam 0
      (mdcr3 := trbeMdcr3Ok ||| trbeEnTb2Ok))
    let rPamEl2Nstb := tbmRun (tbmState .el2 rdPam 0
      (mdcr3 := trbeEnTb2Ok))
    let rPamEl2EnOff := tbmRun (tbmState .el2 rdPam 0
      (mdcr3 := trbeMdcr3Ok))
    let rPamEl3Ok := tbmRun (tbmState .el3 rdPam 0 (mdcr3 := 0))
    let pamAllowedD3 := trbeMdcr3Ok ||| trbeEnTb2Ok
    let rPamFgtTrap := tbmRun (tbmState .el1 rdPam 0 0 scrFgten2Bit
      trbeMdcr2Ok pamAllowedD3 0 0)
    let rPamFgtOk := tbmRun (tbmState .el1 rdPam 0 0 scrFgten2Bit
      trbeMdcr2Ok pamAllowedD3 (((1 : UInt64) <<< 22)) 0)
    let rPamWFgtTrap := tbmRun (tbmState .el1 wrPam 0x7 0 scrFgten2Bit
      trbeMdcr2Ok pamAllowedD3 0 0)
    let rPamWFgtOk := tbmRun (tbmState .el1 wrPam 0x7 0 scrFgten2Bit
      trbeMdcr2Ok pamAllowedD3 0 (((1 : UInt64) <<< 22)))
    rSr12El0.sys.currentEl = .el1 ∧ rSr12El0.cpu.pc = 0x400400 ∧
    rSr12El0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rSr12Nv.sys.currentEl = .el2 ∧ rSr12Nv.cpu.pc = 0x800400 ∧
    rSr12Nv.sys.esrEl2 = esrForSysRegTrap .trbsrEl12 false (x 0) ∧
    rSr12NvMem.sys.currentEl = .el1 ∧
    rSr12NvMem.cpu.pc = 0x2004 ∧
    rSr12NvMem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rSr12NvWr.sys.currentEl = .el1 ∧
    rSr12NvWr.cpu.pc = 0x2004 ∧
    rSr12NvWr.cpu.mem.read64 0x100860 = 0xABCD ∧
    rSr12El2Ok.sys.currentEl = .el2 ∧ rSr12El2Ok.cpu.pc = 0x2004 ∧
    rSr12El2Nstb.sys.currentEl = .el3 ∧
    rSr12El2Nstb.cpu.pc = 0x600400 ∧
    rSr12El2Nstb.sys.esrEl3 = esrForSysRegTrap .trbsrEl12 false (x 0) ∧
    rSr12El2NoHost.sys.currentEl = .el2 ∧
    rSr12El2NoHost.cpu.pc = 0x800200 ∧
    rSr12El2NoHost.sys.esrEl2 = esrForUndefinedInstruction ∧
    rSr12El3Ok.sys.currentEl = .el3 ∧ rSr12El3Ok.cpu.pc = 0x2004 ∧
    rSr12El3NoHost.sys.currentEl = .el3 ∧
    rSr12El3NoHost.cpu.pc = 0x600200 ∧
    rSr12El3NoHost.sys.esrEl3 = esrForUndefinedInstruction ∧
    rSr1NvMem.sys.currentEl = .el1 ∧
    rSr1NvMem.cpu.pc = 0x2004 ∧
    rSr1NvMem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rSr1NvNotEe.sys.currentEl = .el1 ∧
    rSr1NvNotEe.cpu.pc = 0x2004 ∧
    rSr1NvNotEe.cpu.getReg (x 0) = 0 ∧
    rPamEl1Ok.sys.currentEl = .el1 ∧ rPamEl1Ok.cpu.pc = 0x2004 ∧
    rPamEl1WrOk.sys.currentEl = .el1 ∧
    rPamEl1WrOk.cpu.pc = 0x2004 ∧
    rPamEl1WrOk.sys.fgt2.trbmpamEl1 = 0x7FFFFFF ∧
    rPamEl1EnOff.sys.currentEl = .el3 ∧
    rPamEl1EnOff.cpu.pc = 0x600400 ∧
    rPamEl1EnOff.sys.esrEl3 = esrForSysRegTrap .trbmpamEl1 false (x 0) ∧
    rPamEl1E2Off.sys.currentEl = .el2 ∧
    rPamEl1E2Off.cpu.pc = 0x800400 ∧
    rPamEl2Ok.sys.currentEl = .el2 ∧ rPamEl2Ok.cpu.pc = 0x2004 ∧
    rPamEl2Nstb.sys.currentEl = .el3 ∧
    rPamEl2Nstb.cpu.pc = 0x600400 ∧
    rPamEl2EnOff.sys.currentEl = .el3 ∧
    rPamEl2EnOff.cpu.pc = 0x600400 ∧
    rPamEl3Ok.sys.currentEl = .el3 ∧ rPamEl3Ok.cpu.pc = 0x2004 ∧
    rPamFgtTrap.sys.currentEl = .el2 ∧
    rPamFgtTrap.cpu.pc = 0x800400 ∧
    rPamFgtTrap.sys.esrEl2 = esrForSysRegTrap .trbmpamEl1 false (x 0) ∧
    rPamFgtOk.sys.currentEl = .el1 ∧ rPamFgtOk.cpu.pc = 0x2004 ∧
    rPamWFgtTrap.sys.currentEl = .el2 ∧
    rPamWFgtTrap.cpu.pc = 0x800400 ∧
    rPamWFgtTrap.sys.esrEl2 = esrForSysRegTrap .trbmpamEl1 true (x 1) ∧
    rPamWFgtOk.sys.currentEl = .el1 ∧ rPamWFgtOk.cpu.pc = 0x2004 ∧
    rPamWFgtOk.sys.fgt2.trbmpamEl1 = 7 := by
  native_decide
