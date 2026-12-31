-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! DBGVCR32_EL2 debug vector-catch save/restore register: encoding,
    32-bit field mask, EL2/EL3 access, MDCR_EL3.TDA EL3 traps, and EL1 NV
    trap-to-EL2 versus UNDEFINED access rules. -/

theorem dbgvcr32_encoding_and_mask :
    encode (.mrs (x 0) .dbgvcr32El2) = 0xD5340700 ∧
    encode (.msr .dbgvcr32El2 (x 1)) = 0xD5140701 ∧
    decode? 0xD5340700 = some (.mrs (x 0) .dbgvcr32El2) ∧
    decode? 0xD5140701 = some (.msr .dbgvcr32El2 (x 1)) ∧
    sysRegClass .dbgvcr32El2 = .el2 ∧
    dbgVcr32Mask = 0xDE0000DE ∧
    readSysReg (writeSysReg ({} : MachineState) .dbgvcr32El2
      0xFFFFFFFFFFFFFFFF) .dbgvcr32El2 = 0xDE0000DE := by
  decide +kernel

def dvcrState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (mdcr3 : UInt64 := 0) (hcr : UInt64 := 0)
    (vcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             mdcrEl3 := mdcr3, hcrEl2 := hcr,
             debug := { bvr := List.replicate dbgNumSlots 0,
                        bcr := List.replicate dbgNumSlots 0,
                        wvr := List.replicate dbgNumSlots 0,
                        wcr := List.replicate dbgNumSlots 0,
                        dbgVcr32El2 := vcr },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dvcrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem dbgvcr32_semantics_and_traps :
    let rd := encode (.mrs (x 0) .dbgvcr32El2)
    let wr := encode (.msr .dbgvcr32El2 (x 1))
    let rEl2Read := dvcrRun (dvcrState .el2 rd (vcr := 0x12345678))
    let rEl2Write := dvcrRun (dvcrState .el2 wr 0xFFFFFFFFFFFFFFFF)
    let rEl3Write := dvcrRun (dvcrState .el3 wr 0xDE000052)
    let rEl2Tda := dvcrRun (dvcrState .el2 rd (mdcr3 := mdcrTdaBit))
    let rEl2WriteTda := dvcrRun
      (dvcrState .el2 wr 0xDE0000DE (mdcr3 := mdcrTdaBit))
    let rEl1Undef := dvcrRun (dvcrState .el1 rd)
    let rEl1TdaUndef := dvcrRun
      (dvcrState .el1 rd (mdcr3 := mdcrTdaBit))
    let rEl1Nv := dvcrRun (dvcrState .el1 rd (hcr := hcrNvBit))
    let rEl1Nv2 := dvcrRun
      (dvcrState .el1 rd (hcr := hcrNvBit ||| hcrNv2Bit))
    let rEl1NvTda := dvcrRun
      (dvcrState .el1 rd (mdcr3 := mdcrTdaBit)
        (hcr := hcrNvBit))
    let rEl1NvWrite := dvcrRun
      (dvcrState .el1 wr 0xDE0000DE (hcr := hcrNvBit))
    let rEl0Undef := dvcrRun
      (dvcrState .el0 rd (hcr := hcrNvBit))
    rEl2Read.sys.currentEl = .el2 ∧
    rEl2Read.cpu.pc = 0x2004 ∧
    rEl2Read.cpu.getReg (x 0) = 0x12000058 ∧
    rEl2Write.sys.currentEl = .el2 ∧
    rEl2Write.cpu.pc = 0x2004 ∧
    rEl2Write.sys.debug.dbgVcr32El2 = 0xDE0000DE ∧
    rEl3Write.sys.currentEl = .el3 ∧
    rEl3Write.cpu.pc = 0x2004 ∧
    rEl3Write.sys.debug.dbgVcr32El2 = 0xDE000052 ∧
    rEl2Tda.sys.currentEl = .el3 ∧
    rEl2Tda.cpu.pc = 0x600400 ∧
    rEl2Tda.sys.esrEl3 = esrForSysRegTrap .dbgvcr32El2 false (x 0) ∧
    rEl2WriteTda.sys.currentEl = .el3 ∧
    rEl2WriteTda.cpu.pc = 0x600400 ∧
    rEl2WriteTda.sys.esrEl3 = esrForSysRegTrap .dbgvcr32El2 true (x 1) ∧
    rEl2WriteTda.sys.debug.dbgVcr32El2 = 0 ∧
    rEl1Undef.sys.currentEl = .el1 ∧
    rEl1Undef.cpu.pc = 0x400200 ∧
    rEl1Undef.sys.elrEl1 = 0x2004 ∧
    rEl1Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1TdaUndef.sys.currentEl = .el1 ∧
    rEl1TdaUndef.cpu.pc = 0x400200 ∧
    rEl1TdaUndef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Nv.sys.currentEl = .el2 ∧
    rEl1Nv.cpu.pc = 0x800400 ∧
    rEl1Nv.sys.elrEl2 = 0x2004 ∧
    rEl1Nv.sys.esrEl2 = esrForSysRegTrap .dbgvcr32El2 false (x 0) ∧
    rEl1Nv2.sys.currentEl = .el2 ∧
    rEl1Nv2.cpu.pc = 0x800400 ∧
    rEl1Nv2.sys.esrEl2 = esrForSysRegTrap .dbgvcr32El2 false (x 0) ∧
    rEl1NvTda.sys.currentEl = .el2 ∧
    rEl1NvTda.cpu.pc = 0x800400 ∧
    rEl1NvTda.sys.esrEl2 = esrForSysRegTrap .dbgvcr32El2 false (x 0) ∧
    rEl1NvWrite.sys.currentEl = .el2 ∧
    rEl1NvWrite.cpu.pc = 0x800400 ∧
    rEl1NvWrite.sys.esrEl2 = esrForSysRegTrap .dbgvcr32El2 true (x 1) ∧
    rEl1NvWrite.sys.debug.dbgVcr32El2 = 0 ∧
    rEl0Undef.sys.currentEl = .el1 ∧
    rEl0Undef.cpu.pc = 0x400400 ∧
    rEl0Undef.sys.elrEl1 = 0x2004 ∧
    rEl0Undef.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide
