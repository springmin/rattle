-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Auxiliary fault status and memory attribute registers:
    AFSR0_EL2/AFSR1_EL2/AMAIR_EL2 and AFSR0_EL3/AFSR1_EL3/AMAIR_EL3 with
    full-width storage, encodings/decoding, EL0/EL1 undefined and NVx
    trap behavior, EL2/EL3 access, FGWTE3_EL3 write traps, and VHE EL1
    aliasing to the EL2 registers at EL2 with HCR_EL2.E2H=1. -/

def auxRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def auxState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (fgwte3 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, fgwte3El3 := fgwte3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem auxfault_encodings_constants_and_storage :
    afsr0El3Fgwte3Bit = 1 ∧
    afsr1El3Fgwte3Bit = 2 ∧
    amairEl3Fgwte3Bit = 3 ∧
    encode (.mrs (x 0) .afsr0El2) = 0xD53C5100 ∧
    encode (.mrs (x 0) .afsr1El2) = 0xD53C5120 ∧
    encode (.mrs (x 0) .amairEl2) = 0xD53CA300 ∧
    encode (.mrs (x 0) .afsr0El3) = 0xD53E5100 ∧
    encode (.mrs (x 0) .afsr1El3) = 0xD53E5120 ∧
    encode (.mrs (x 0) .amairEl3) = 0xD53EA300 ∧
    decode? 0xD53C5100 = some (.mrs (x 0) .afsr0El2) ∧
    decode? 0xD53C5120 = some (.mrs (x 0) .afsr1El2) ∧
    decode? 0xD53CA300 = some (.mrs (x 0) .amairEl2) ∧
    decode? 0xD53E5100 = some (.mrs (x 0) .afsr0El3) ∧
    decode? 0xD53E5120 = some (.mrs (x 0) .afsr1El3) ∧
    decode? 0xD53EA300 = some (.mrs (x 0) .amairEl3) ∧
    sysRegClass .afsr0El2 = .el2 ∧ sysRegClass .afsr1El2 = .el2 ∧
    sysRegClass .amairEl2 = .el2 ∧
    sysRegClass .afsr0El3 = .el3 ∧ sysRegClass .afsr1El3 = .el3 ∧
    sysRegClass .amairEl3 = .el3 ∧
    readSysReg (writeSysReg ({} : MachineState) .afsr0El2
      0x1122334455667788) .afsr0El2 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .afsr1El2
      0x1122334455667788) .afsr1El2 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .amairEl2
      0x1122334455667788) .amairEl2 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .afsr0El3
      0x1122334455667788) .afsr0El3 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .afsr1El3
      0x1122334455667788) .afsr1El3 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .amairEl3
      0x1122334455667788) .amairEl3 = 0x1122334455667788 := by
  native_decide

theorem auxfault_access_traps_nv_and_fgwte3 :
    let rEl0El2 := auxRunWord (auxState .el0 (.mrs (x 0) .afsr0El2))
    let rEl1El2NoNv := auxRunWord (auxState .el1 (.mrs (x 0) .afsr1El2))
    let rEl1El2Nv := auxRunWord (auxState .el1 (.mrs (x 0) .afsr0El2)
      (hcr := hcrNvBit))
    let rEl1AmairNv := auxRunWord (auxState .el1
      (.msr .amairEl2 (x 1)) 0x55 (hcr := hcrNvBit ||| hcrNv2Bit))
    let rEl2Rd := auxRunWord (auxState .el2 (.mrs (x 0) .afsr0El2))
    let rEl2Wr := auxRunWord (auxState .el2 (.msr .amairEl2 (x 1)) 0x55)
    let rEl3Rd := auxRunWord (auxState .el3 (.mrs (x 0) .afsr1El3))
    let rEl3Wr := auxRunWord (auxState .el3 (.msr .amairEl3 (x 1)) 0xAA)
    let rEl0El3 := auxRunWord (auxState .el0 (.mrs (x 0) .afsr0El3))
    let rEl1El3 := auxRunWord (auxState .el1 (.mrs (x 0) .afsr0El3))
    let rEl2El3 := auxRunWord (auxState .el2 (.mrs (x 0) .afsr0El3))
    let rEl3Trap0 := auxRunWord (auxState .el3
      (.msr .afsr0El3 (x 1)) 0x55 (fgwte3 := (1 : UInt64) <<< 1))
    let rEl3Trap1 := auxRunWord (auxState .el3
      (.msr .afsr1El3 (x 1)) 0x55 (fgwte3 := (1 : UInt64) <<< 2))
    let rEl3Trap2 := auxRunWord (auxState .el3
      (.msr .amairEl3 (x 1)) 0x55 (fgwte3 := (1 : UInt64) <<< 3))
    let rEl3RdNoTrap := auxRunWord (auxState .el3
      (.mrs (x 0) .afsr0El3) (fgwte3 := (1 : UInt64) <<< 1))
    let rEl3OtherBit := auxRunWord (auxState .el3
      (.msr .afsr0El3 (x 1)) 0x55 (fgwte3 := (1 : UInt64) <<< 2))
    rEl0El2.sys.currentEl = .el1 ∧ rEl0El2.cpu.pc = 0x400400 ∧
    rEl0El2.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2NoNv.sys.currentEl = .el1 ∧
    rEl1El2NoNv.cpu.pc = 0x400200 ∧
    rEl1El2NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2Nv.sys.currentEl = .el2 ∧ rEl1El2Nv.cpu.pc = 0x800400 ∧
    rEl1El2Nv.sys.esrEl2 = esrForSysRegTrap .afsr0El2 false (x 0) ∧
    rEl1AmairNv.sys.currentEl = .el2 ∧
    rEl1AmairNv.cpu.pc = 0x800400 ∧
    rEl1AmairNv.sys.esrEl2 = esrForSysRegTrap .amairEl2 true (x 1) ∧
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Wr.sys.currentEl = .el2 ∧ rEl2Wr.cpu.pc = 0x2004 ∧
    rEl2Wr.sys.fgt2.amairEl2 = 0x55 ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Wr.sys.currentEl = .el3 ∧ rEl3Wr.cpu.pc = 0x2004 ∧
    rEl3Wr.sys.fgt2.amairEl3 = 0xAA ∧
    rEl0El3.sys.currentEl = .el1 ∧ rEl0El3.cpu.pc = 0x400400 ∧
    rEl0El3.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El3.sys.currentEl = .el1 ∧ rEl1El3.cpu.pc = 0x400200 ∧
    rEl1El3.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2El3.sys.currentEl = .el2 ∧ rEl2El3.cpu.pc = 0x800200 ∧
    rEl2El3.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3Trap0.sys.currentEl = .el3 ∧ rEl3Trap0.cpu.pc = 0x600400 ∧
    rEl3Trap0.sys.esrEl3 = esrForSysRegTrap .afsr0El3 true (x 1) ∧
    rEl3Trap0.sys.fgt2.afsr0El3 = 0 ∧
    rEl3Trap1.sys.currentEl = .el3 ∧ rEl3Trap1.cpu.pc = 0x600400 ∧
    rEl3Trap1.sys.esrEl3 = esrForSysRegTrap .afsr1El3 true (x 1) ∧
    rEl3Trap2.sys.currentEl = .el3 ∧ rEl3Trap2.cpu.pc = 0x600400 ∧
    rEl3Trap2.sys.esrEl3 = esrForSysRegTrap .amairEl3 true (x 1) ∧
    rEl3RdNoTrap.sys.currentEl = .el3 ∧ rEl3RdNoTrap.cpu.pc = 0x2004 ∧
    rEl3OtherBit.sys.currentEl = .el3 ∧
    rEl3OtherBit.cpu.pc = 0x2004 ∧
    rEl3OtherBit.sys.fgt2.afsr0El3 = 0x55 := by
  native_decide

theorem auxfault_vhe_redirect :
    let mHost := auxState .el2 .nop (hcr := hcrE2hBit)
    let mHist := auxState .el2 .nop
    let h0 := writeSysReg mHost .afsr0El1 0x1234
    let h1 := writeSysReg h0 .afsr1El1 0x5678
    let h2 := writeSysReg h1 .amairEl1 0x9ABC
    let g0 := writeSysReg mHist .afsr0El1 0x1234
    let g1 := writeSysReg g0 .afsr1El1 0x5678
    let g2 := writeSysReg g1 .amairEl1 0x9ABC
    readSysReg h2 .afsr0El1 = 0x1234 ∧
    readSysReg h2 .afsr0El2 = 0x1234 ∧
    readSysReg h2 .afsr1El1 = 0x5678 ∧
    readSysReg h2 .afsr1El2 = 0x5678 ∧
    readSysReg h2 .amairEl1 = 0x9ABC ∧
    readSysReg h2 .amairEl2 = 0x9ABC ∧
    readSysReg g2 .afsr0El1 = 0x1234 ∧
    readSysReg g2 .afsr0El2 = 0 ∧
    readSysReg g2 .afsr1El1 = 0x5678 ∧
    readSysReg g2 .afsr1El2 = 0 ∧
    readSysReg g2 .amairEl1 = 0x9ABC ∧
    readSysReg g2 .amairEl2 = 0 ∧
    nv2RedirectOffset? (auxState .el1 .nop (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit))
      .afsr0El1 = some 0x128 ∧
    nv2RedirectOffset? (auxState .el1 .nop (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit))
      .afsr1El1 = some 0x130 ∧
    nv2RedirectOffset? (auxState .el1 .nop (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit))
      .amairEl1 = some 0x148 := by
  native_decide
