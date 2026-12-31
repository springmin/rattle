-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TRF trace filter control registers TRFCR_EL1/TRFCR_EL2 and the
    TRFCR_EL12 VHE alias: encodings, writable field masks, EL2/EL3 VHE
    aliasing, MDCR_EL2/EL3.TTRF traps, HDFGWTR_EL2.TRFCR_EL1 write trap,
    NVx EL1 traps and NV2 memory redirection at offset 0x880. -/

def trfcrState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0) (mdcr2 : UInt64 := 0)
    (mdcr3 : UInt64 := 0) (hdfgwtr : UInt64 := 0) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             hdfgwtrEl2 := hdfgwtr, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def trfcrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem trfcr_constants_and_encodings :
    trfcrWritableMask = 0xF6B ∧
    mdcrEl2TtrfBit = 0x80000 ∧
    mdcrEl3TtrfBit = 0x80000 ∧
    nv2TrfcrEl1Offset = 0x880 ∧
    encode (.mrs (x 0) .trfcrEl1) = 0xD5381220 ∧
    encode (.mrs (x 0) .trfcrEl2) = 0xD53C1220 ∧
    encode (.mrs (x 0) .trfcrEl12) = 0xD53D1220 ∧
    encode (.msr .trfcrEl1 (x 1)) = 0xD5181221 ∧
    encode (.msr .trfcrEl2 (x 1)) = 0xD51C1221 ∧
    encode (.msr .trfcrEl12 (x 1)) = 0xD51D1221 ∧
    decode? 0xD5381220 = some (.mrs (x 0) .trfcrEl1) ∧
    decode? 0xD53C1220 = some (.mrs (x 0) .trfcrEl2) ∧
    decode? 0xD53D1220 = some (.mrs (x 0) .trfcrEl12) ∧
    decode? 0xD5181221 = some (.msr .trfcrEl1 (x 1)) ∧
    decode? 0xD51C1221 = some (.msr .trfcrEl2 (x 1)) ∧
    decode? 0xD51D1221 = some (.msr .trfcrEl12 (x 1)) ∧
    sysRegClass .trfcrEl1 = .el1 ∧
    sysRegClass .trfcrEl2 = .el2 ∧
    sysRegClass .trfcrEl12 = .el2 ∧
    fgtDebugWriteBit? .trfcrEl1 = some 49 ∧
    fgtDebugReadBit? .trfcrEl1 = none ∧
    nv2RedirectOffset? (trfcrState .el1 0 (hcr := hcrNvBit ||| hcrNv1Bit |||
      hcrNv2Bit)) .trfcrEl1 = some 0x880 ∧
    nv2RedirectOffset? (trfcrState .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit))
      .trfcrEl12 = some 0x880 ∧
    nv2RedirectOffset? (trfcrState .el1 0 (hcr := hcrNvBit)) .trfcrEl1 = none ∧
    nv2RedirectAddress? (trfcrState .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)
      (vncr := 0x100000)) .trfcrEl12 = some 0x100880 := by
  decide +kernel

theorem trfcr_register_masks_and_vhe_alias :
    let m0 := trfcrState .el1 0
    let mW1 := writeSysReg m0 .trfcrEl1 0xFFFFFFFFFFFFFFFF
    let mW2 := writeSysReg m0 .trfcrEl2 0xFFFFFFFFFFFFFFFF
    let host := trfcrState .el2 0 (hcr := hcrE2hBit)
    let mHostW := writeSysReg host .trfcrEl1 0x123
    readSysReg mW1 .trfcrEl1 = 0xF6B ∧
    readSysReg mW2 .trfcrEl2 = 0xF6B ∧
    readSysReg host .trfcrEl1 = 0 ∧
    mHostW.sys.fgt2.trfcrEl2 = 0x123 ∧
    mHostW.sys.fgt2.trfcrEl1 = 0 ∧
    readSysReg mHostW .trfcrEl2 = 0x123 ∧
    readSysReg mHostW .trfcrEl12 = 0 ∧
    let nonHost := trfcrState .el2 0
    let mNonHostW := writeSysReg nonHost .trfcrEl1 0x443
    mNonHostW.sys.fgt2.trfcrEl1 = 0x443 ∧
    mNonHostW.sys.fgt2.trfcrEl2 = 0 ∧
    let host12 := writeSysReg (trfcrState .el2 0 (hcr := hcrE2hBit))
      .trfcrEl12 0x709
    host12.sys.fgt2.trfcrEl1 = 0x709 ∧
    readSysReg host12 .trfcrEl12 = 0x709 ∧
    let el3Host := writeSysReg (trfcrState .el3 0 (hcr := hcrE2hBit))
      .trfcrEl12 0x443
    el3Host.sys.fgt2.trfcrEl1 = 0x443 := by
  native_decide

theorem trfcr_mdcr_and_fgt_traps :
    let rdEl1 := encode (.mrs (x 0) .trfcrEl1)
    let wrEl1 := encode (.msr .trfcrEl1 (x 1))
    let rdEl2 := encode (.mrs (x 0) .trfcrEl2)
    let wrEl2 := encode (.msr .trfcrEl2 (x 1))
    let rEl1Ok := trfcrRun (trfcrState .el1 rdEl1 0)
    let rEl1Ttrf2 := trfcrRun (trfcrState .el1 rdEl1 0
      (mdcr2 := mdcrEl2TtrfBit))
    let rEl1Ttrf3 := trfcrRun (trfcrState .el1 rdEl1 0
      (mdcr3 := mdcrEl3TtrfBit))
    let rEl1Both := trfcrRun (trfcrState .el1 rdEl1 0
      (mdcr2 := mdcrEl2TtrfBit) (mdcr3 := mdcrEl3TtrfBit))
    let rEl1Fgt := trfcrRun (trfcrState .el1 wrEl1 0x123 0 scrFgtenBit
      0 (mdcrEl3TtrfBit) ((1 : UInt64) <<< 49))
    let rEl1FgtOff := trfcrRun (trfcrState .el1 wrEl1 0x123 0 scrFgtenBit
      0 (mdcrEl3TtrfBit) 0)
    let rEl1ReadFgtOnly := trfcrRun (trfcrState .el1 rdEl1 0 0 scrFgtenBit
      0 0 ((1 : UInt64) <<< 49))
    let rEl2Ok := trfcrRun (trfcrState .el2 rdEl1 0)
    let rEl2Ttrf3 := trfcrRun (trfcrState .el2 rdEl1 0
      (mdcr3 := mdcrEl3TtrfBit))
    let rEl2HostRead := trfcrRun (trfcrState .el2 rdEl1 0
      (hcr := hcrE2hBit))
    let rEl2ReadEl2 := trfcrRun (trfcrState .el2 rdEl2 0)
    let rEl2ReadEl2Ttrf := trfcrRun (trfcrState .el2 rdEl2 0
      (mdcr3 := mdcrEl3TtrfBit))
    let rEl2WriteEl2Ttrf := trfcrRun (trfcrState .el2 wrEl2 0x123
      (mdcr3 := mdcrEl3TtrfBit))
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1Ok.cpu.getReg (x 0) = 0 ∧
    rEl1Ttrf2.sys.currentEl = .el2 ∧ rEl1Ttrf2.cpu.pc = 0x800400 ∧
    rEl1Ttrf2.sys.esrEl2 = esrForSysRegTrap .trfcrEl1 false (x 0) ∧
    rEl1Ttrf3.sys.currentEl = .el3 ∧ rEl1Ttrf3.cpu.pc = 0x600400 ∧
    rEl1Ttrf3.sys.esrEl3 = esrForSysRegTrap .trfcrEl1 false (x 0) ∧
    rEl1Both.sys.currentEl = .el2 ∧ rEl1Both.cpu.pc = 0x800400 ∧
    rEl1Fgt.sys.currentEl = .el2 ∧ rEl1Fgt.cpu.pc = 0x800400 ∧
    rEl1Fgt.sys.esrEl2 = esrForSysRegTrap .trfcrEl1 true (x 1) ∧
    rEl1Fgt.sys.fgt2.trfcrEl1 = 0 ∧
    rEl1FgtOff.sys.currentEl = .el3 ∧ rEl1FgtOff.cpu.pc = 0x600400 ∧
    rEl1FgtOff.sys.esrEl3 = esrForSysRegTrap .trfcrEl1 true (x 1) ∧
    rEl1ReadFgtOnly.sys.currentEl = .el1 ∧
    rEl1ReadFgtOnly.cpu.pc = 0x2004 ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ttrf3.sys.currentEl = .el3 ∧ rEl2Ttrf3.cpu.pc = 0x600400 ∧
    rEl2Ttrf3.sys.esrEl3 = esrForSysRegTrap .trfcrEl1 false (x 0) ∧
    rEl2HostRead.sys.currentEl = .el2 ∧
    rEl2HostRead.cpu.pc = 0x2004 ∧
    rEl2ReadEl2.sys.currentEl = .el2 ∧ rEl2ReadEl2.cpu.pc = 0x2004 ∧
    rEl2ReadEl2Ttrf.sys.currentEl = .el3 ∧
    rEl2ReadEl2Ttrf.cpu.pc = 0x600400 ∧
    rEl2ReadEl2Ttrf.sys.esrEl3 = esrForSysRegTrap .trfcrEl2 false (x 0) ∧
    rEl2WriteEl2Ttrf.sys.currentEl = .el3 ∧
    rEl2WriteEl2Ttrf.cpu.pc = 0x600400 ∧
    rEl2WriteEl2Ttrf.sys.esrEl3 = esrForSysRegTrap .trfcrEl2 true (x 1) ∧
    rEl2WriteEl2Ttrf.sys.fgt2.trfcrEl2 = 0 := by
  native_decide

theorem trfcr_undefined_and_nvx_semantics :
    let rdEl1 := encode (.mrs (x 0) .trfcrEl1)
    let rdEl2 := encode (.mrs (x 0) .trfcrEl2)
    let wrEl2 := encode (.msr .trfcrEl2 (x 1))
    let rdEl12 := encode (.mrs (x 0) .trfcrEl12)
    let wrEl12 := encode (.msr .trfcrEl12 (x 1))
    let rEl0El1 := trfcrRun (trfcrState .el0 rdEl1 0)
    let rEl1El2Undef := trfcrRun (trfcrState .el1 rdEl2 0)
    let rEl1El2NvTrap := trfcrRun (trfcrState .el1 rdEl2 0
      (hcr := hcrNvBit))
    let rEl1El2WrNvTrap := trfcrRun (trfcrState .el1 wrEl2 0x55
      (hcr := hcrNvBit ||| hcrNv1Bit))
    let rEl1El12Undef := trfcrRun (trfcrState .el1 rdEl12 0)
    let rEl1El12NvTrap := trfcrRun (trfcrState .el1 rdEl12 0
      (hcr := hcrNvBit))
    let memNv := (Memory.zero.write64 0x100880 0x1122334455667788)
    let rEl1El12NvMem := trfcrRun (trfcrState .el1 rdEl12 0
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x100000) (mem := memNv))
    let rEl1El12NvMemW := trfcrRun (trfcrState .el1 wrEl12 0xABCD
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x100000))
    let rEl1El1Nv7Mem := trfcrRun (trfcrState .el1 rdEl1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) (vncr := 0x100000)
      (mem := memNv))
    let rEl2El12Undef := trfcrRun (trfcrState .el2 rdEl12 0)
    let rEl2El12Host := trfcrRun (trfcrState .el2 rdEl12 0
      (hcr := hcrE2hBit))
    let rEl2El12Ttrf := trfcrRun (trfcrState .el2 rdEl12 0
      (hcr := hcrE2hBit) (mdcr3 := mdcrEl3TtrfBit))
    let rEl3El12Undef := trfcrRun (trfcrState .el3 rdEl12 0)
    let rEl3El12Host := trfcrRun (trfcrState .el3 rdEl12 0
      (hcr := hcrE2hBit))
    rEl0El1.sys.currentEl = .el1 ∧ rEl0El1.cpu.pc = 0x400400 ∧
    rEl0El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2Undef.sys.currentEl = .el1 ∧
    rEl1El2Undef.cpu.pc = 0x400200 ∧
    rEl1El2Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2NvTrap.sys.currentEl = .el2 ∧
    rEl1El2NvTrap.cpu.pc = 0x800400 ∧
    rEl1El2NvTrap.sys.esrEl2 = esrForSysRegTrap .trfcrEl2 false (x 0) ∧
    rEl1El2WrNvTrap.sys.currentEl = .el2 ∧
    rEl1El2WrNvTrap.cpu.pc = 0x800400 ∧
    rEl1El2WrNvTrap.sys.esrEl2 = esrForSysRegTrap .trfcrEl2 true (x 1) ∧
    rEl1El12Undef.sys.currentEl = .el1 ∧
    rEl1El12Undef.cpu.pc = 0x400200 ∧
    rEl1El12Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El12NvTrap.sys.currentEl = .el2 ∧
    rEl1El12NvTrap.cpu.pc = 0x800400 ∧
    rEl1El12NvTrap.sys.esrEl2 = esrForSysRegTrap .trfcrEl12 false (x 0) ∧
    rEl1El12NvMem.sys.currentEl = .el1 ∧
    rEl1El12NvMem.cpu.pc = 0x2004 ∧
    rEl1El12NvMem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl1El12NvMemW.sys.currentEl = .el1 ∧
    rEl1El12NvMemW.cpu.pc = 0x2004 ∧
    rEl1El12NvMemW.cpu.mem.read64 0x100880 = 0xABCD ∧
    rEl1El1Nv7Mem.sys.currentEl = .el1 ∧
    rEl1El1Nv7Mem.cpu.pc = 0x2004 ∧
    rEl1El1Nv7Mem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl2El12Undef.sys.currentEl = .el2 ∧
    rEl2El12Undef.cpu.pc = 0x800200 ∧
    rEl2El12Undef.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2El12Host.sys.currentEl = .el2 ∧
    rEl2El12Host.cpu.pc = 0x2004 ∧
    rEl2El12Ttrf.sys.currentEl = .el3 ∧
    rEl2El12Ttrf.cpu.pc = 0x600400 ∧
    rEl2El12Ttrf.sys.esrEl3 = esrForSysRegTrap .trfcrEl12 false (x 0) ∧
    rEl3El12Undef.sys.currentEl = .el3 ∧
    rEl3El12Undef.cpu.pc = 0x600200 ∧
    rEl3El12Undef.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3El12Host.sys.currentEl = .el3 ∧
    rEl3El12Host.cpu.pc = 0x2004 := by
  native_decide
