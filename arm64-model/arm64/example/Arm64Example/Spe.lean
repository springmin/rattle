-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SPE v1.0 subset: PMSCR_EL1/EL2, PMBLIMITR_EL1, PMBPTR_EL1,
    PMBSR_EL1, PMBIDR_EL1 and PMSIDR_EL1 encodings, ID_AA64DFR0_EL1.PMSVer
    reporting, writable masks, E2H host redirect, MDCR_EL3.NSPB traps,
    MDCR_EL2.TPMS/E2PB traps and HDFGRTR/HDFGWTR fine-grained traps. -/

theorem spe_register_encodings :
    SysRegId.code .pmscrEl1 = 0xD5389900 ∧
    SysRegId.code .pmscrEl2 = 0xD53C9900 ∧
    SysRegId.code .pmblimitrEl1 = 0xD5389A00 ∧
    SysRegId.code .pmbptrEl1 = 0xD5389A20 ∧
    SysRegId.code .pmbsrEl1 = 0xD5389A60 ∧
    SysRegId.code .pmbidrEl1 = 0xD5389AE0 ∧
    SysRegId.code .pmsidrEl1 = 0xD53899E0 ∧
    encode (.mrs (x 0) .pmscrEl1) = 0xD5389900 ∧
    encode (.mrs (x 0) .pmscrEl2) = 0xD53C9900 ∧
    encode (.msr .pmblimitrEl1 (x 1)) = 0xD5189A01 ∧
    decode? 0xD5389900 = some (.mrs (x 0) .pmscrEl1) ∧
    decode? 0xD53C9900 = some (.mrs (x 0) .pmscrEl2) ∧
    decode? 0xD5389A00 = some (.mrs (x 0) .pmblimitrEl1) ∧
    decode? 0xD5389A20 = some (.mrs (x 0) .pmbptrEl1) ∧
    decode? 0xD5389A60 = some (.mrs (x 0) .pmbsrEl1) ∧
    decode? 0xD5389AE0 = some (.mrs (x 0) .pmbidrEl1) ∧
    decode? 0xD53899E0 = some (.mrs (x 0) .pmsidrEl1) ∧
    decode? (encode (.msr .pmblimitrEl1 (x 1))) =
      some (.msr .pmblimitrEl1 (x 1)) := by
  decide +kernel

theorem spe_id_profile :
    Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 = 0x0010000100000006 ∧
    ((Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 >>> 32) &&& 0xF) = 1 ∧
    ((Chip.cortexA53.idExtRegs.idAa64Dfr0El1 >>> 32) &&& 0xF) = 0 ∧
    ((Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 >>> 52) &&& 0xF) = 1 ∧
    Chip.neoverseN2.hasFeature .spe ∧
    !Chip.cortexA53.hasFeature .spe ∧
    Chip.neoverseN2.readSysReg? .idAa64Dfr0El1 =
      some 0x0010000100000006 ∧
    Chip.cortexA53.readSysReg? .idAa64Dfr0El1 = some 6 := by
  native_decide

theorem spe_register_masks_and_host_alias :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .pmscrEl1 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m0 .pmscrEl2 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m0 .pmblimitrEl1 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m0 .pmbptrEl1 0x123456789ABCDEF0
    let m5 := writeSysReg m0 .pmbsrEl1 0xFFFFFFFFFFFFFFFF
    let m6 := writeSysReg m0 .pmbidrEl1 0
    let m7 := writeSysReg m0 .pmsidrEl1 0
    let host : MachineState :=
      { m0 with cpu := { pc := 0x2000 }
                sys := { currentEl := .el2, pstate := { el := .el2 },
                         hcrEl2 := hcrE2hBit,
                         mdcrEl3 := (1 : UInt64) <<< 12 } }
    let hostW := writeSysReg host .pmscrEl1 0xFFFFFFFFFFFFFFFF
    readSysReg m1 .pmscrEl1 = 0xFB ∧
    readSysReg m2 .pmscrEl2 = 0xFB ∧
    readSysReg m3 .pmblimitrEl1 = 0xFFFFFFFFFFFFF007 ∧
    readSysReg m4 .pmbptrEl1 = 0x123456789ABCDEF0 ∧
    readSysReg m5 .pmbsrEl1 = 0x00FFFFFFFC0EFFFF ∧
    readSysReg m6 .pmbidrEl1 = 0x120 ∧
    readSysReg m7 .pmsidrEl1 = 0x3844F ∧
    hostW.sys.fgt2.pmscrEl2 = 0xFB ∧
    hostW.sys.fgt2.pmscrEl1 = 0 ∧
    readSysReg hostW .pmscrEl1 = 0xFB := by
  native_decide

def speProgram (instr : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode instr)
  m.write32 0x2004 (encode .nop)

def speState (el : ExceptionLevel) (instr : Instr)
    (mdcr3 : UInt64 := 0) (mdcr2 : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (fgt : Bool := false) (security : SecurityState := .secure) : MachineState :=
  { cpu := { pc := 0x2000, mem := speProgram instr }
    sys := { currentEl := el
             pstate := { el := el }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000
             security := security
             mdcrEl3 := mdcr3
             mdcrEl2 := mdcr2
             scrEl3 := if fgt then scrFgtenBit else 0
             hdfgrtrEl2 := hdfgrtr
             hdfgwtrEl2 := hdfgwtr } }

def speStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem spe_access_traps :
    let allowM3 : UInt64 := (1 : UInt64) <<< 12
    let allowM2 : UInt64 := (3 : UInt64) <<< 12
    let nspbTrap := speStep (speState .el1 (.mrs (x 1) .pmscrEl1))
    let nspbEl2Trap := speStep (speState .el2 (.mrs (x 1) .pmscrEl2))
    let allowed :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) allowM3 allowM2)
    let nspb1NonSecure :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) allowM3 allowM2
        0 0 false .nonSecure)
    let nspb2Secure :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) ((2 : UInt64) <<< 12)
        allowM2)
    let nspb3Secure :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) ((3 : UInt64) <<< 12)
        allowM2)
    let fgtReadTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) allowM3 allowM2
        ((1 : UInt64) <<< 26) 0 true)
    let fgtReadAllow :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl1) allowM3 allowM2
        0 0 true)
    let fgtWriteTrap :=
      speStep (speState .el1 (.msr .pmscrEl1 (x 1)) allowM3 allowM2
        0 ((1 : UInt64) <<< 26) true)
    let tpmsTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmsidrEl1) allowM3
        ((1 : UInt64) <<< 14))
    let e2pb0Trap :=
      speStep (speState .el1 (.mrs (x 1) .pmblimitrEl1) allowM3 0)
    let e2pb3Allow :=
      speStep (speState .el1 (.mrs (x 1) .pmblimitrEl1) allowM3 allowM2)
    let e2pb2Trap :=
      speStep (speState .el1 (.mrs (x 1) .pmbptrEl1) allowM3
        ((2 : UInt64) <<< 12))
    let pmbidrAllow :=
      speStep (speState .el1 (.mrs (x 1) .pmbidrEl1) allowM3 allowM2)
    let undefEl0 :=
      speStep (speState .el0 (.mrs (x 1) .pmscrEl1) allowM3 allowM2)
    let undefEl1Cr2 :=
      speStep (speState .el1 (.mrs (x 1) .pmscrEl2) allowM3 allowM2)
    let undefWriteIdr :=
      speStep (speState .el1 (.msr .pmbidrEl1 (x 0)) allowM3 allowM2)
    nspbTrap.sys.currentEl = .el3 ∧
    nspbTrap.sys.esrEl3 = esrForSysRegTrap .pmscrEl1 false (x 1) ∧
    nspbEl2Trap.sys.currentEl = .el3 ∧
    allowed.sys.currentEl = .el1 ∧ allowed.cpu.pc = 0x2004 ∧
    nspb1NonSecure.sys.currentEl = .el3 ∧
    nspb2Secure.sys.currentEl = .el3 ∧
    nspb3Secure.sys.currentEl = .el3 ∧
    fgtReadTrap.sys.currentEl = .el2 ∧
    fgtReadTrap.sys.esrEl2 = esrForSysRegTrap .pmscrEl1 false (x 1) ∧
    fgtReadAllow.sys.currentEl = .el1 ∧
    fgtWriteTrap.sys.currentEl = .el2 ∧
    fgtWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmscrEl1 true (x 1) ∧
    tpmsTrap.sys.currentEl = .el2 ∧
    tpmsTrap.sys.esrEl2 = esrForSysRegTrap .pmsidrEl1 false (x 1) ∧
    e2pb0Trap.sys.currentEl = .el2 ∧
    e2pb3Allow.sys.currentEl = .el1 ∧
    e2pb2Trap.sys.currentEl = .el2 ∧
    pmbidrAllow.sys.currentEl = .el1 ∧
    pmbidrAllow.cpu.getReg (x 1) = 0x120 ∧
    undefEl0.sys.currentEl = .el1 ∧
    undefEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefEl1Cr2.sys.currentEl = .el1 ∧
    undefEl1Cr2.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefWriteIdr.sys.currentEl = .el1 ∧
    undefWriteIdr.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide

def speExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr .pmscrEl1 (x 1)))
  let m := m.write32 0x2004 (encode (.msr .pmblimitrEl1 (x 1)))
  let m := m.write32 0x2008 (encode (.mrs (x 2) .pmscrEl1))
  let m := m.write32 0x200C (encode (.mrs (x 3) .pmbidrEl1))
  m.write32 0x2010 (encode .nop)

def speExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := speExecMem,
             regs := (RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF) }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             mdcrEl3 := (1 : UInt64) <<< 12,
             mdcrEl2 := (3 : UInt64) <<< 12 } }

def speExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => speExecSteps n m'
      | _ => m

theorem spe_exec_masks :
    let r := speExecSteps 4 speExecState
    r.cpu.pc = 0x2010 ∧
    r.cpu.getReg (x 2) = 0xFB ∧
    r.cpu.getReg (x 3) = 0x120 ∧
    r.sys.fgt2.pmblimitrEl1 = 0xFFFFFFFFFFFFF007 := by
  native_decide
