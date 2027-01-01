-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_ITE instrumentation trace control registers TRCITECR_EL1/EL2 and the
    VHE TRCITECR_EL12 alias: encodings, writable field mask, EL2/EL3 VHE
    aliasing, MDCR_EL3.EnITE EL3 traps, FGT2 HDFGRTR2/HDFGWTR2 bit 20 traps,
    NVx EL1 traps and NV2 memory redirection at offset 0x888. -/

def trcitecrState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0) (mdcr3 : UInt64 := 0)
    (hdfgrtr2 hdfgwtr2 : UInt64 := 0) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, mdcrEl3 := mdcr3,
             hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def trcitecrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem trcitecr_constants_and_encodings :
    trcitecrWritableMask = 0x3 ∧
    mdcrEl3EnItBit = 0x800000000000 ∧
    nv2TrcitecrEl1Offset = 0x888 ∧
    fgt2DebugReadBit? .trcitecrEl1 = some 20 ∧
    fgt2DebugWriteBit? .trcitecrEl1 = some 20 ∧
    fgt2DebugReadBit? .trcitecrEl2 = none ∧
    sysRegClass .trcitecrEl1 = .el1 ∧
    sysRegClass .trcitecrEl2 = .el2 ∧
    sysRegClass .trcitecrEl12 = .el2 ∧
    encode (.mrs (x 0) .trcitecrEl1) = 0xD5381260 ∧
    encode (.mrs (x 0) .trcitecrEl2) = 0xD53C1260 ∧
    encode (.mrs (x 0) .trcitecrEl12) = 0xD53D1260 ∧
    encode (.msr .trcitecrEl1 (x 1)) = 0xD5181261 ∧
    encode (.msr .trcitecrEl2 (x 1)) = 0xD51C1261 ∧
    encode (.msr .trcitecrEl12 (x 1)) = 0xD51D1261 ∧
    decode? 0xD5381260 = some (.mrs (x 0) .trcitecrEl1) ∧
    decode? 0xD53C1260 = some (.mrs (x 0) .trcitecrEl2) ∧
    decode? 0xD53D1260 = some (.mrs (x 0) .trcitecrEl12) ∧
    decode? 0xD5181261 = some (.msr .trcitecrEl1 (x 1)) ∧
    decode? 0xD51C1261 = some (.msr .trcitecrEl2 (x 1)) ∧
    decode? 0xD51D1261 = some (.msr .trcitecrEl12 (x 1)) ∧
    nv2RedirectOffset? (trcitecrState .el1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) .trcitecrEl1 = some 0x888 ∧
    nv2RedirectOffset? (trcitecrState .el1 0
      (hcr := hcrNvBit ||| hcrNv2Bit)) .trcitecrEl12 = some 0x888 ∧
    nv2RedirectOffset? (trcitecrState .el1 0
      (hcr := hcrNvBit ||| hcrNv2Bit)) .trcitecrEl1 = none ∧
    nv2RedirectOffset? (trcitecrState .el1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) .trcitecrEl12 = none ∧
    nv2RedirectAddress? (trcitecrState .el1 0
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x100000))
      .trcitecrEl12 = some 0x100888 := by
  decide +kernel

theorem trcitecr_register_masks_and_vhe_alias :
    let mEl1 := trcitecrState .el1 0 (mdcr3 := mdcrEl3EnItBit)
    let w1 := writeSysReg mEl1 .trcitecrEl1 0xFFFFFFFFFFFFFFFF
    let mEl2 := trcitecrState .el2 0 (mdcr3 := mdcrEl3EnItBit)
    let w2 := writeSysReg mEl2 .trcitecrEl2 0xFFFFFFFFFFFFFFFF
    let host := trcitecrState .el2 0 (hcr := hcrE2hBit)
      (mdcr3 := mdcrEl3EnItBit)
    let whost := writeSysReg host .trcitecrEl1 1
    let nonHost := trcitecrState .el2 0 (mdcr3 := mdcrEl3EnItBit)
    let wnonHost := writeSysReg nonHost .trcitecrEl1 2
    let host12 := writeSysReg host .trcitecrEl12 1
    let el3Host := trcitecrState .el3 0 (hcr := hcrE2hBit)
    let wEl3El1 := writeSysReg el3Host .trcitecrEl1 1
    let wEl3El2 := writeSysReg el3Host .trcitecrEl2 3
    let wEl3El12 := writeSysReg el3Host .trcitecrEl12 2
    readSysReg w1 .trcitecrEl1 = 0x3 ∧
    readSysReg w2 .trcitecrEl2 = 0x3 ∧
    readSysReg whost .trcitecrEl1 = 1 ∧
    readSysReg whost .trcitecrEl2 = 1 ∧
    whost.trcitecrEl2 = 1 ∧
    whost.trcitecrEl1 = 0 ∧
    wnonHost.trcitecrEl1 = 2 ∧
    wnonHost.trcitecrEl2 = 0 ∧
    host12.trcitecrEl1 = 1 ∧
    readSysReg host12 .trcitecrEl12 = 1 ∧
    wEl3El1.trcitecrEl1 = 1 ∧
    wEl3El2.trcitecrEl2 = 3 ∧
    wEl3El12.trcitecrEl1 = 2 := by
  native_decide

theorem trcitecr_mdcr_and_fgt_traps :
    let rdEl1 := encode (.mrs (x 0) .trcitecrEl1)
    let wrEl1 := encode (.msr .trcitecrEl1 (x 1))
    let rdEl2 := encode (.mrs (x 0) .trcitecrEl2)
    let wrEl2 := encode (.msr .trcitecrEl2 (x 1))
    let rdEl12 := encode (.mrs (x 0) .trcitecrEl12)
    let rEl1Ok := trcitecrRun (trcitecrState .el1 rdEl1 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl1EnItOff := trcitecrRun (trcitecrState .el1 rdEl1 0)
    let rEl1FgtRead := trcitecrRun (trcitecrState .el1 rdEl1 0
      (scr := scrFgten2Bit) (mdcr3 := mdcrEl3EnItBit))
    let rEl1FgtWrite := trcitecrRun (trcitecrState .el1 wrEl1 0x123
      (scr := scrFgten2Bit) (mdcr3 := mdcrEl3EnItBit))
    let rEl1FgtReadAllow := trcitecrRun (trcitecrState .el1 rdEl1 0
      (scr := scrFgten2Bit) (mdcr3 := mdcrEl3EnItBit)
      (hdfgrtr2 := (1 : UInt64) <<< 20))
    let rEl1FgtWriteAllow := trcitecrRun (trcitecrState .el1 wrEl1 0x123
      (scr := scrFgten2Bit) (mdcr3 := mdcrEl3EnItBit)
      (hdfgwtr2 := (1 : UInt64) <<< 20))
    let rEl1FgtPriority := trcitecrRun (trcitecrState .el1 rdEl1 0
      (scr := scrFgten2Bit))
    let rEl2Ok := trcitecrRun (trcitecrState .el2 rdEl1 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl2EnItOff := trcitecrRun (trcitecrState .el2 rdEl1 0)
    let rEl2Host := trcitecrRun (trcitecrState .el2 rdEl1 0
      (hcr := hcrE2hBit) (mdcr3 := mdcrEl3EnItBit))
    let rEl2HostEnItOff := trcitecrRun (trcitecrState .el2 rdEl1 0
      (hcr := hcrE2hBit))
    let rEl2El2Ok := trcitecrRun (trcitecrState .el2 rdEl2 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl2El2EnItOff := trcitecrRun (trcitecrState .el2 rdEl2 0)
    let rEl2WriteEl2EnItOff := trcitecrRun (trcitecrState .el2 wrEl2 0x123)
    let rEl2El12Ok := trcitecrRun (trcitecrState .el2 rdEl12 0
      (hcr := hcrE2hBit) (mdcr3 := mdcrEl3EnItBit))
    let rEl2El12EnItOff := trcitecrRun (trcitecrState .el2 rdEl12 0
      (hcr := hcrE2hBit))
    let rEl3El1Ok := trcitecrRun (trcitecrState .el3 rdEl1 0)
    let rEl3El2Ok := trcitecrRun (trcitecrState .el3 rdEl2 0)
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1Ok.cpu.getReg (x 0) = 0 ∧
    rEl1EnItOff.sys.currentEl = .el3 ∧ rEl1EnItOff.cpu.pc = 0x600400 ∧
    rEl1EnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl1 false (x 0) ∧
    rEl1FgtRead.sys.currentEl = .el2 ∧ rEl1FgtRead.cpu.pc = 0x800400 ∧
    rEl1FgtRead.sys.esrEl2 = esrForSysRegTrap .trcitecrEl1 false (x 0) ∧
    rEl1FgtWrite.sys.currentEl = .el2 ∧ rEl1FgtWrite.cpu.pc = 0x800400 ∧
    rEl1FgtWrite.sys.esrEl2 = esrForSysRegTrap .trcitecrEl1 true (x 1) ∧
    rEl1FgtWrite.trcitecrEl1 = 0 ∧
    rEl1FgtReadAllow.sys.currentEl = .el1 ∧
    rEl1FgtReadAllow.cpu.pc = 0x2004 ∧
    rEl1FgtWriteAllow.sys.currentEl = .el1 ∧
    rEl1FgtWriteAllow.cpu.pc = 0x2004 ∧
    rEl1FgtWriteAllow.trcitecrEl1 = 0x3 ∧
    rEl1FgtPriority.sys.currentEl = .el2 ∧
    rEl1FgtPriority.cpu.pc = 0x800400 ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2EnItOff.sys.currentEl = .el3 ∧ rEl2EnItOff.cpu.pc = 0x600400 ∧
    rEl2EnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl1 false (x 0) ∧
    rEl2Host.sys.currentEl = .el2 ∧ rEl2Host.cpu.pc = 0x2004 ∧
    rEl2HostEnItOff.sys.currentEl = .el3 ∧
    rEl2HostEnItOff.cpu.pc = 0x600400 ∧
    rEl2HostEnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl1 false (x 0) ∧
    rEl2El2Ok.sys.currentEl = .el2 ∧ rEl2El2Ok.cpu.pc = 0x2004 ∧
    rEl2El2EnItOff.sys.currentEl = .el3 ∧
    rEl2El2EnItOff.cpu.pc = 0x600400 ∧
    rEl2El2EnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl2 false (x 0) ∧
    rEl2WriteEl2EnItOff.sys.currentEl = .el3 ∧
    rEl2WriteEl2EnItOff.cpu.pc = 0x600400 ∧
    rEl2WriteEl2EnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl2 true (x 1) ∧
    rEl2WriteEl2EnItOff.trcitecrEl2 = 0 ∧
    rEl2El12Ok.sys.currentEl = .el2 ∧ rEl2El12Ok.cpu.pc = 0x2004 ∧
    rEl2El12EnItOff.sys.currentEl = .el3 ∧
    rEl2El12EnItOff.cpu.pc = 0x600400 ∧
    rEl2El12EnItOff.sys.esrEl3 = esrForSysRegTrap .trcitecrEl12 false (x 0) ∧
    rEl3El1Ok.sys.currentEl = .el3 ∧ rEl3El1Ok.cpu.pc = 0x2004 ∧
    rEl3El2Ok.sys.currentEl = .el3 ∧ rEl3El2Ok.cpu.pc = 0x2004 := by
  native_decide

theorem trcitecr_undefined_and_nvx_semantics :
    let rdEl1 := encode (.mrs (x 0) .trcitecrEl1)
    let wrEl1 := encode (.msr .trcitecrEl1 (x 1))
    let rdEl2 := encode (.mrs (x 0) .trcitecrEl2)
    let rdEl12 := encode (.mrs (x 0) .trcitecrEl12)
    let wrEl12 := encode (.msr .trcitecrEl12 (x 1))
    let rEl0El1 := trcitecrRun (trcitecrState .el0 rdEl1 0)
    let rEl0El2 := trcitecrRun (trcitecrState .el0 rdEl2 0)
    let rEl0El12 := trcitecrRun (trcitecrState .el0 rdEl12 0)
    let rEl1El2Undef := trcitecrRun (trcitecrState .el1 rdEl2 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl1El2NvTrap := trcitecrRun (trcitecrState .el1 rdEl2 0
      (hcr := hcrNvBit) (mdcr3 := mdcrEl3EnItBit))
    let rEl1El12Undef := trcitecrRun (trcitecrState .el1 rdEl12 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl1El12NvTrap := trcitecrRun (trcitecrState .el1 rdEl12 0
      (hcr := hcrNvBit) (mdcr3 := mdcrEl3EnItBit))
    let rEl1El12Nv1Trap := trcitecrRun (trcitecrState .el1 rdEl12 0
      (hcr := hcrNvBit ||| hcrNv1Bit) (mdcr3 := mdcrEl3EnItBit))
    let rEl1El12Nv7Trap := trcitecrRun (trcitecrState .el1 rdEl12 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (mdcr3 := mdcrEl3EnItBit))
    let memNv := Memory.zero.write64 0x100888 0x1122334455667788
    let rEl1El12NvMem := trcitecrRun (trcitecrState .el1 rdEl12 0
      (hcr := hcrNvBit ||| hcrNv2Bit) (mdcr3 := mdcrEl3EnItBit)
      (vncr := 0x100000) (mem := memNv))
    let rEl1El12NvMemW := trcitecrRun (trcitecrState .el1 wrEl12 0xABCD
      (hcr := hcrNvBit ||| hcrNv2Bit) (mdcr3 := mdcrEl3EnItBit)
      (vncr := 0x100000))
    let rEl1El1Nv7Mem := trcitecrRun (trcitecrState .el1 rdEl1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (mdcr3 := mdcrEl3EnItBit) (vncr := 0x100000) (mem := memNv))
    let rEl1El1Nv7MemW := trcitecrRun (trcitecrState .el1 wrEl1 0x55
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (mdcr3 := mdcrEl3EnItBit) (vncr := 0x100000))
    let rEl1El1Nv5 := trcitecrRun (trcitecrState .el1 rdEl1 0
      (hcr := hcrNvBit ||| hcrNv2Bit) (mdcr3 := mdcrEl3EnItBit)
      (vncr := 0x100000) (mem := memNv))
    let rEl2El12Undef := trcitecrRun (trcitecrState .el2 rdEl12 0
      (mdcr3 := mdcrEl3EnItBit))
    let rEl2El12Host := trcitecrRun (trcitecrState .el2 rdEl12 0
      (hcr := hcrE2hBit) (mdcr3 := mdcrEl3EnItBit))
    let rEl3El12Undef := trcitecrRun (trcitecrState .el3 rdEl12 0)
    let rEl3El12Host := trcitecrRun (trcitecrState .el3 rdEl12 0
      (hcr := hcrE2hBit))
    rEl0El1.sys.currentEl = .el1 ∧ rEl0El1.cpu.pc = 0x400400 ∧
    rEl0El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0El2.sys.currentEl = .el1 ∧ rEl0El2.cpu.pc = 0x400400 ∧
    rEl0El2.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0El12.sys.currentEl = .el1 ∧ rEl0El12.cpu.pc = 0x400400 ∧
    rEl0El12.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2Undef.sys.currentEl = .el1 ∧
    rEl1El2Undef.cpu.pc = 0x400200 ∧
    rEl1El2Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2NvTrap.sys.currentEl = .el2 ∧
    rEl1El2NvTrap.cpu.pc = 0x800400 ∧
    rEl1El2NvTrap.sys.esrEl2 = esrForSysRegTrap .trcitecrEl2 false (x 0) ∧
    rEl1El12Undef.sys.currentEl = .el1 ∧
    rEl1El12Undef.cpu.pc = 0x400200 ∧
    rEl1El12Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El12NvTrap.sys.currentEl = .el2 ∧
    rEl1El12NvTrap.cpu.pc = 0x800400 ∧
    rEl1El12NvTrap.sys.esrEl2 = esrForSysRegTrap .trcitecrEl12 false (x 0) ∧
    rEl1El12Nv1Trap.sys.currentEl = .el2 ∧
    rEl1El12Nv1Trap.cpu.pc = 0x800400 ∧
    rEl1El12Nv1Trap.sys.esrEl2 = esrForSysRegTrap .trcitecrEl12 false (x 0) ∧
    rEl1El12Nv7Trap.sys.currentEl = .el2 ∧
    rEl1El12Nv7Trap.cpu.pc = 0x800400 ∧
    rEl1El12Nv7Trap.sys.esrEl2 = esrForSysRegTrap .trcitecrEl12 false (x 0) ∧
    rEl1El12NvMem.sys.currentEl = .el1 ∧
    rEl1El12NvMem.cpu.pc = 0x2004 ∧
    rEl1El12NvMem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl1El12NvMemW.sys.currentEl = .el1 ∧
    rEl1El12NvMemW.cpu.pc = 0x2004 ∧
    rEl1El12NvMemW.cpu.mem.read64 0x100888 = 0xABCD ∧
    rEl1El1Nv7Mem.sys.currentEl = .el1 ∧
    rEl1El1Nv7Mem.cpu.pc = 0x2004 ∧
    rEl1El1Nv7Mem.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl1El1Nv7MemW.sys.currentEl = .el1 ∧
    rEl1El1Nv7MemW.cpu.pc = 0x2004 ∧
    rEl1El1Nv7MemW.cpu.mem.read64 0x100888 = 0x55 ∧
    rEl1El1Nv5.sys.currentEl = .el1 ∧
    rEl1El1Nv5.cpu.pc = 0x2004 ∧
    rEl1El1Nv5.cpu.getReg (x 0) = 0 ∧
    rEl2El12Undef.sys.currentEl = .el2 ∧
    rEl2El12Undef.cpu.pc = 0x800200 ∧
    rEl2El12Undef.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2El12Host.sys.currentEl = .el2 ∧
    rEl2El12Host.cpu.pc = 0x2004 ∧
    rEl3El12Undef.sys.currentEl = .el3 ∧
    rEl3El12Undef.cpu.pc = 0x600200 ∧
    rEl3El12Undef.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3El12Host.sys.currentEl = .el3 ∧
    rEl3El12Host.cpu.pc = 0x2004 := by
  native_decide
