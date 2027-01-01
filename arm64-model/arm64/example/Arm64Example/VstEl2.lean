-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SEL2 secure EL2 stage-2 registers VSTTBR_EL2/VSTCR_EL2:
    encodings, full-width storage, NV2 memory offsets 0x30/0x48,
    Secure-state gating at EL1/EL2, EL0/non-Secure undefined behavior,
    EL1 NVx trap to EL2, and SCR_EL3.EEL2 gating of EL3 access. -/

def vstRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def vstState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (security : SecurityState := .secure) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, security := security,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem vst_el2_encodings_storage_and_nv2 :
    encode (.mrs (x 0) .vsttbrEl2) = 0xD53C2600 ∧
    encode (.mrs (x 0) .vstcrEl2) = 0xD53C2640 ∧
    decode? 0xD53C2600 = some (.mrs (x 0) .vsttbrEl2) ∧
    decode? 0xD53C2640 = some (.mrs (x 0) .vstcrEl2) ∧
    sysRegClass .vsttbrEl2 = .el2 ∧
    sysRegClass .vstcrEl2 = .el2 ∧
    readSysReg (writeSysReg ({} : MachineState) .vsttbrEl2
      0x1122334455667788) .vsttbrEl2 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .vstcrEl2
      0x000000000000FF10) .vstcrEl2 = 0x000000000000FF10 ∧
    nv2RedirectOffset? (vstState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit))
      .vsttbrEl2 = some 0x30 ∧
    nv2RedirectOffset? (vstState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit))
      .vstcrEl2 = some 0x48 ∧
    nv2RedirectAddress?
      { (vstState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit)) with
        sys := { (vstState .el1 .nop).sys with
          hcrEl2 := hcrNvBit ||| hcrNv2Bit, vncrEl2 := 0x100000 } }
      .vsttbrEl2 = some 0x100030 ∧
    nv2RedirectAddress?
      { (vstState .el1 .nop (hcr := hcrNvBit ||| hcrNv2Bit)) with
        sys := { (vstState .el1 .nop).sys with
          hcrEl2 := hcrNvBit ||| hcrNv2Bit, vncrEl2 := 0x100000 } }
      .vstcrEl2 = some 0x100048 := by
  native_decide

theorem vst_el2_secure_access_traps :
    let rEl0 := vstRunWord (vstState .el0 (.mrs (x 0) .vsttbrEl2))
    let rEl1Ns := vstRunWord (vstState .el1 (.mrs (x 0) .vsttbrEl2)
      0 0 0 .nonSecure)
    let rEl1NoNv := vstRunWord (vstState .el1 (.mrs (x 0) .vsttbrEl2))
    let rEl1Nv := vstRunWord (vstState .el1 (.msr .vsttbrEl2 (x 1))
      0x55 (hcr := hcrNvBit))
    let rEl1Ok := vstRunWord (vstState .el1 (.msr .vstcrEl2 (x 1)) 0x77)
    let rEl2Ns := vstRunWord (vstState .el2 (.mrs (x 0) .vsttbrEl2)
      0 0 0 .nonSecure)
    let rEl2Ok := vstRunWord (vstState .el2 (.msr .vsttbrEl2 (x 1)) 0xAA)
    let rEl2Rd := vstRunWord (writeSysReg
      (vstState .el2 (.mrs (x 0) .vstcrEl2)) .vstcrEl2 0xFF10)
    let rEl3Off := vstRunWord (vstState .el3 (.mrs (x 0) .vsttbrEl2))
    let rEl3On := vstRunWord (vstState .el3 (.msr .vstcrEl2 (x 1))
      0x1234 (scr := scrEel2Bit))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ns.sys.currentEl = .el1 ∧ rEl1Ns.cpu.pc = 0x400200 ∧
    rEl1Ns.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Nv.sys.currentEl = .el2 ∧ rEl1Nv.cpu.pc = 0x800400 ∧
    rEl1Nv.sys.esrEl2 = esrForSysRegTrap .vsttbrEl2 true (x 1) ∧
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x400200 ∧
    rEl1Ok.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ok.sys.fgt2.vstcrEl2 = 0 ∧
    rEl2Ns.sys.currentEl = .el2 ∧ rEl2Ns.cpu.pc = 0x800200 ∧
    rEl2Ns.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ok.sys.fgt2.vsttbrEl2 = 0xAA ∧
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Rd.cpu.getReg (x 0) = 0xFF10 ∧
    rEl3Off.sys.currentEl = .el3 ∧ rEl3Off.cpu.pc = 0x600200 ∧
    rEl3Off.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3On.sys.currentEl = .el3 ∧ rEl3On.cpu.pc = 0x2004 ∧
    rEl3On.sys.fgt2.vstcrEl2 = 0x1234 := by
  native_decide
