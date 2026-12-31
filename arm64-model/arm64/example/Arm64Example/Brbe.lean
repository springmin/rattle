-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_BRBE subset: BRBCR_EL1/EL2, BRBFCR_EL1, BRBIDR0_EL1 and BRBTS_EL1
    encodings, ID_AA64DFR0_EL1.BRBE reporting, writable masks, host redirect,
    MDCR_EL3.SBRBE lower-EL traps and HDFGRTR/HDFGWTR nBRB fine-grained traps. -/

theorem brbe_register_encodings :
    SysRegId.code .brbcrEl1 = 0xD5319000 ∧
    SysRegId.code .brbcrEl2 = 0xD5349000 ∧
    SysRegId.code .brbfcrEl1 = 0xD5319020 ∧
    SysRegId.code .brbidr0El1 = 0xD5319200 ∧
    SysRegId.code .brbtsEl1 = 0xD5319040 ∧
    encode (.mrs (x 0) .brbcrEl1) = 0xD5319000 ∧
    encode (.mrs (x 0) .brbcrEl2) = 0xD5349000 ∧
    encode (.msr .brbcrEl1 (x 1)) = 0xD5119001 ∧
    decode? 0xD5319000 = some (.mrs (x 0) .brbcrEl1) ∧
    decode? 0xD5349000 = some (.mrs (x 0) .brbcrEl2) ∧
    decode? 0xD5319020 = some (.mrs (x 0) .brbfcrEl1) ∧
    decode? 0xD5319200 = some (.mrs (x 0) .brbidr0El1) ∧
    decode? 0xD5319040 = some (.mrs (x 0) .brbtsEl1) ∧
    decode? (encode (.msr .brbcrEl1 (x 1))) =
      some (.msr .brbcrEl1 (x 1)) := by
  decide +kernel

theorem brbe_id_profile :
    Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 = 0x0010000000000006 ∧
    ((Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 >>> 52) &&& 0xF) = 1 ∧
    ((Chip.cortexA53.idExtRegs.idAa64Dfr0El1 >>> 52) &&& 0xF) = 0 ∧
    Chip.neoverseN2.hasFeature .brbe ∧
    !Chip.cortexA53.hasFeature .brbe ∧
    Chip.neoverseN2.readSysReg? .idAa64Dfr0El1 =
      some 0x0010000000000006 ∧
    Chip.cortexA53.readSysReg? .idAa64Dfr0El1 = some 6 := by
  native_decide

theorem brbe_register_masks_and_host_alias :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .brbcrEl1 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m0 .brbcrEl2 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m0 .brbfcrEl1 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m0 .brbidr0El1 0
    let m5 := writeSysReg m0 .brbtsEl1 0x123456789ABCDEF0
    let host : MachineState :=
      { m0 with cpu := { pc := 0x2000 }
                sys := { currentEl := .el2, pstate := { el := .el2 },
                         hcrEl2 := hcrE2hBit } }
    let hostW := writeSysReg host .brbcrEl1 0x0000000000C0017B
    readSysReg m0 .brbcrEl1 = 0 ∧
    readSysReg m1 .brbcrEl1 = 0x00C0017B ∧
    readSysReg m2 .brbcrEl2 = 0x00C0017B ∧
    readSysReg m3 .brbfcrEl1 = 0x307F0080 ∧
    readSysReg m4 .brbidr0El1 = 0x5040 ∧
    readSysReg m5 .brbtsEl1 = 0x123456789ABCDEF0 ∧
    hostW.sys.fgt2.brbcrEl2 = 0x00C0017B ∧
    hostW.sys.fgt2.brbcrEl1 = 0 ∧
    readSysReg hostW .brbcrEl1 = 0x00C0017B := by
  native_decide

def brbProgram (instr : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode instr)
  m.write32 0x2004 (encode .nop)

def brbState (el : ExceptionLevel) (instr : Instr)
    (mdcr3 : UInt64 := 0) (hdfgrtr : UInt64 := 0)
    (hdfgwtr : UInt64 := 0) (fgt : Bool := false)
    (security : SecurityState := .secure) : MachineState :=
  { cpu := { pc := 0x2000, mem := brbProgram instr }
    sys := { currentEl := el
             pstate := { el := el }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000
             security := security
             mdcrEl3 := mdcr3
             scrEl3 := if fgt then scrFgtenBit else 0
             hdfgrtrEl2 := hdfgrtr
             hdfgwtrEl2 := hdfgwtr } }

def brbStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem brbe_sbrbe_and_fgt_traps :
    let allow := (3 : UInt64) <<< 32
    let trapEl3 := brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1))
    let trapEl2Sbrbe :=
      brbStep (brbState .el2 (.mrs (x 1) .brbcrEl1))
    let allowed :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1) allow)
    let fgtTrap :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1) 0 0 0 true)
    let fgtAllow :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1) allow
        ((1 : UInt64) <<< 60) 0 true)
    let idrTrap :=
      brbStep (brbState .el1 (.mrs (x 1) .brbidr0El1) allow 0 0 true)
    let idrAllow :=
      brbStep (brbState .el1 (.mrs (x 1) .brbidr0El1) allow
        ((1 : UInt64) <<< 59) 0 true)
    let dataTrap :=
      brbStep (brbState .el1 (.msr .brbtsEl1 (x 1)) allow 0 0 true)
    let dataAllow :=
      brbStep (brbState .el1 (.msr .brbtsEl1 (x 1)) allow
        0 ((1 : UInt64) <<< 61) true)
    let sbrbe1Secure :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1) ((1 : UInt64) <<< 32)
        0x2000000000000000 0 false .secure)
    let sbrbe1Nonsecure :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl1) ((1 : UInt64) <<< 32)
        0x2000000000000000 0 false .nonSecure)
    let undefEl0 :=
      brbStep (brbState .el0 (.mrs (x 1) .brbcrEl1))
    let undefEl1Cr2 :=
      brbStep (brbState .el1 (.mrs (x 1) .brbcrEl2))
    let undefWriteIdr :=
      brbStep (brbState .el1 (.msr .brbidr0El1 (x 0)) allow)
    trapEl3.sys.currentEl = .el3 ∧
    trapEl3.sys.esrEl3 = esrForSysRegTrap .brbcrEl1 false (x 1) ∧
    trapEl2Sbrbe.sys.currentEl = .el3 ∧
    trapEl2Sbrbe.sys.esrEl3 = esrForSysRegTrap .brbcrEl1 false (x 1) ∧
    allowed.sys.currentEl = .el1 ∧ allowed.cpu.pc = 0x2004 ∧
    fgtTrap.sys.currentEl = .el2 ∧
    fgtTrap.sys.esrEl2 = esrForSysRegTrap .brbcrEl1 false (x 1) ∧
    fgtAllow.sys.currentEl = .el1 ∧ fgtAllow.cpu.pc = 0x2004 ∧
    idrTrap.sys.currentEl = .el2 ∧
    idrTrap.sys.esrEl2 = esrForSysRegTrap .brbidr0El1 false (x 1) ∧
    idrAllow.sys.currentEl = .el1 ∧
    idrAllow.cpu.getReg (x 1) = 0x5040 ∧
    dataTrap.sys.currentEl = .el2 ∧
    dataTrap.sys.esrEl2 = esrForSysRegTrap .brbtsEl1 true (x 1) ∧
    dataAllow.sys.currentEl = .el1 ∧ dataAllow.cpu.pc = 0x2004 ∧
    sbrbe1Secure.sys.currentEl = .el3 ∧
    sbrbe1Nonsecure.sys.currentEl = .el1 ∧
    undefEl0.sys.currentEl = .el1 ∧
    undefEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefEl1Cr2.sys.currentEl = .el1 ∧
    undefEl1Cr2.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefWriteIdr.sys.currentEl = .el1 ∧
    undefWriteIdr.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide

def brbExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .brbcrEl1 (x 1)))
  let m := m.write32 0x2004 (encode (.msr .brbfcrEl1 (x 1)))
  let m := m.write32 0x2008 (encode (.mrs (x 2) .brbcrEl1))
  let m := m.write32 0x200C (encode (.mrs (x 3) .brbfcrEl1))
  m.write32 0x2010 (encode .nop)

def brbExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := brbExecMem,
             regs := (RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF) }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             mdcrEl3 := (3 : UInt64) <<< 32 } }

def brbExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => brbExecSteps n m'
      | _ => m

theorem brbe_exec_masks :
    let r := brbExecSteps 4 brbExecState
    r.cpu.pc = 0x2010 ∧
    r.cpu.getReg (x 2) = 0x00C0017B ∧
    r.cpu.getReg (x 3) = 0x307F0080 := by
  native_decide
