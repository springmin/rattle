-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TID1 trap for EL1 REVIDR_EL1/AIDR_EL1/SMIDR_EL1 reads. -/

theorem hcr_tid1_bit :
    hcrTid1Bit = 0x10000 := by
  decide +kernel

theorem tid1_id_codes_and_roundtrips :
    SysRegId.code .revidrEl1 = 0xD53800C0 ∧
    SysRegId.code .aidrEl1 = 0xD53900E0 ∧
    SysRegId.code .smidrEl1 = 0xD53900C0 ∧
    decode? (encode (.mrs (x 5) .revidrEl1)) = some (.mrs (x 5) .revidrEl1) ∧
    decode? (encode (.mrs (x 5) .aidrEl1)) = some (.mrs (x 5) .aidrEl1) ∧
    decode? (encode (.mrs (x 5) .smidrEl1)) = some (.mrs (x 5) .smidrEl1) := by
  decide +kernel

def hcrTid1State (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tid1_pure_matrix :
    sysRegTrapTarget (hcrTid1State .el1 hcrTid1Bit) .revidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid1State .el1 hcrTid1Bit) .aidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid1State .el1 hcrTid1Bit) .smidrEl1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid1State .el1 0) .revidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el1 0) .aidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el1 0) .smidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el1 hcrTid1Bit) .actlrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el1 hcrTid3Bit) .revidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el1 hcrTid1Bit) .idAa64Pfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el0 hcrTid1Bit) .revidrEl1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTid1State .el2 hcrTid1Bit) .revidrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid1State .el3 hcrTid1Bit) .revidrEl1 false = .none := by
  decide +kernel

def tid1ReadState (id : SysRegId) (hcr : UInt64) : MachineState :=
  let mem := (Memory.zero.write32 0x2000 (encode (.mrs (x 0) id))).write32 0x2004 (encode .nop)
  { cpu := { pc := 0x2000, mem := mem }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             revidrEl1 := 0x1111111122222222,
             aidrEl1 := 0x3333333344444444,
             smidrEl1 := 0x5555555566666666,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tid1Step (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_tid1_el1_revidr_traps_el2 :
    let r := tid1Step (tid1ReadState .revidrEl1 hcrTid1Bit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .revidrEl1 false (x 0) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

theorem hcr_tid1_off_el1_reads_ids :
    let a := tid1ReadState .revidrEl1 0
    let b := tid1ReadState .aidrEl1 0
    let c := tid1ReadState .smidrEl1 0
    let ra := tid1Step a
    let rb := tid1Step b
    let rc := tid1Step c
    ra.sys.currentEl = .el1 ∧ ra.cpu.pc = 0x2004 ∧
    ra.cpu.getReg (x 0) = 0x1111111122222222 ∧
    rb.cpu.getReg (x 0) = 0x3333333344444444 ∧
    rc.cpu.getReg (x 0) = 0x5555555566666666 := by
  native_decide

theorem hcr_tid1_el1_aidr_smidr_trap_el2 :
    let rb := tid1Step (tid1ReadState .aidrEl1 hcrTid1Bit)
    let rc := tid1Step (tid1ReadState .smidrEl1 hcrTid1Bit)
    rb.sys.currentEl = .el2 ∧
    rb.sys.esrEl2 = esrForSysRegTrap .aidrEl1 false (x 0) ∧
    rc.sys.currentEl = .el2 ∧
    rc.sys.esrEl2 = esrForSysRegTrap .smidrEl1 false (x 0) := by
  native_decide
