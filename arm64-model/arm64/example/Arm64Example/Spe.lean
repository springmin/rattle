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
    SysRegId.code .pmsicrEl1 = 0xD5389940 ∧
    SysRegId.code .pmsirrEl1 = 0xD5389960 ∧
    SysRegId.code .pmsfcrEl1 = 0xD5389980 ∧
    SysRegId.code .pmsevfrEl1 = 0xD53899A0 ∧
    SysRegId.code .pmslatfrEl1 = 0xD53899C0 ∧
    SysRegId.code .pmsnevfrEl1 = 0xD5389920 ∧
    encode (.msr .pmsnevfrEl1 (x 1)) = 0xD5189921 ∧
    decode? 0xD5389920 = some (.mrs (x 0) .pmsnevfrEl1) ∧
    decode? (encode (.msr .pmsnevfrEl1 (x 1))) =
      some (.msr .pmsnevfrEl1 (x 1)) ∧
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
    decode? 0xD5389940 = some (.mrs (x 0) .pmsicrEl1) ∧
    decode? 0xD5389960 = some (.mrs (x 0) .pmsirrEl1) ∧
    decode? 0xD5389980 = some (.mrs (x 0) .pmsfcrEl1) ∧
    decode? 0xD53899A0 = some (.mrs (x 0) .pmsevfrEl1) ∧
    decode? 0xD53899C0 = some (.mrs (x 0) .pmslatfrEl1) ∧
    SysRegId.code .pmbsrEl2 = 0xD53C9A60 ∧
    SysRegId.code .pmbsrEl3 = 0xD53E9A60 ∧
    decode? 0xD53C9A60 = some (.mrs (x 0) .pmbsrEl2) ∧
    decode? 0xD53E9A60 = some (.mrs (x 0) .pmbsrEl3) ∧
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
    let f0 := writeSysReg m0 .pmsfcrEl1 0xFFFFFFFFFFFFFFFF
    let f1 := writeSysReg m0 .pmsevfrEl1 0xFFFFFFFFFFFFFFFF
    let f2 := writeSysReg m0 .pmslatfrEl1 0xFFFFFFFFFFFFFFFF
    let f3 := writeSysReg m0 .pmsicrEl1 0xFFFFFFFFFFFFFFFF
    let f4 := writeSysReg m0 .pmsirrEl1 0xFFFFFFFFFFFFFFFF
    let n0 := writeSysReg m0 .pmsnevfrEl1 0xFFFFFFFFFFFFFFFF
    let host : MachineState :=
      { m0 with cpu := { pc := 0x2000 }
                sys := { currentEl := .el2, pstate := { el := .el2 },
                         hcrEl2 := hcrE2hBit,
                         mdcrEl3 := (1 : UInt64) <<< 12 } }
    let hostW := writeSysReg host .pmscrEl1 0xFFFFFFFFFFFFFFFF
    readSysReg m1 .pmscrEl1 = 0x7FB ∧
    readSysReg m2 .pmscrEl2 = 0x7FB ∧
    readSysReg m3 .pmblimitrEl1 = 0xFFFFFFFFFFFFF027 ∧
    readSysReg m4 .pmbptrEl1 = 0x123456789ABCDEF0 ∧
    readSysReg m5 .pmbsrEl1 = 0x00FFFFFFFC0FFFFF ∧
    readSysReg m6 .pmbidrEl1 = 0x120 ∧
    readSysReg m7 .pmsidrEl1 = 0x3844F ∧
    readSysReg f0 .pmsfcrEl1 = 0x0007000F ∧
    readSysReg f1 .pmsevfrEl1 = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg f2 .pmslatfrEl1 = 0xFFFF ∧
    readSysReg f3 .pmsicrEl1 = 0xFFFFFFFF ∧
    readSysReg f4 .pmsirrEl1 = 0xFFFFFF01 ∧
    readSysReg n0 .pmsnevfrEl1 = 0xFFFFFFFFFFFFFFFF ∧
    hostW.sys.fgt2.pmscrEl2 = 0x7FB ∧
    hostW.sys.fgt2.pmscrEl1 = 0 ∧
    readSysReg hostW .pmscrEl1 = 0x7FB := by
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
    let allowM2 : UInt64 := (1 : UInt64) <<< 12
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
    let fgtFcrTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmsfcrEl1) allowM3 allowM2
        ((1 : UInt64) <<< 28) 0 true)
    let tpmsFcrTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmsfcrEl1) allowM3
        ((1 : UInt64) <<< 14))
    let tpmsIcrTrap :=
      speStep (speState .el1 (.msr (.pmsicrEl1) (x 1)) allowM3
        ((1 : UInt64) <<< 14))
    let tpmsIrrTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmsirrEl1) allowM3
        ((1 : UInt64) <<< 14))
    let tpmsEvfrTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmsevfrEl1) allowM3
        ((1 : UInt64) <<< 14))
    let tpmsLatTrap :=
      speStep (speState .el1 (.mrs (x 1) .pmslatfrEl1) allowM3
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
    fgtFcrTrap.sys.currentEl = .el2 ∧
    fgtFcrTrap.sys.esrEl2 = esrForSysRegTrap .pmsfcrEl1 false (x 1) ∧
    tpmsFcrTrap.sys.currentEl = .el2 ∧
    tpmsFcrTrap.sys.esrEl2 = esrForSysRegTrap .pmsfcrEl1 false (x 1) ∧
    tpmsIcrTrap.sys.currentEl = .el2 ∧
    tpmsIcrTrap.sys.esrEl2 = esrForSysRegTrap .pmsicrEl1 true (x 1) ∧
    tpmsIrrTrap.sys.currentEl = .el2 ∧
    tpmsIrrTrap.sys.esrEl2 = esrForSysRegTrap .pmsirrEl1 false (x 1) ∧
    tpmsEvfrTrap.sys.currentEl = .el2 ∧
    tpmsEvfrTrap.sys.esrEl2 = esrForSysRegTrap .pmsevfrEl1 false (x 1) ∧
    tpmsLatTrap.sys.currentEl = .el2 ∧
    tpmsLatTrap.sys.esrEl2 = esrForSysRegTrap .pmslatfrEl1 false (x 1) ∧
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
    r.cpu.getReg (x 2) = 0x7FB ∧
    r.cpu.getReg (x 3) = 0x120 ∧
    r.sys.fgt2.pmblimitrEl1 = 0xFFFFFFFFFFFFF027 := by
  native_decide

theorem spe_filters_and_sampling_interval :
    let m0 : MachineState :=
      { sys := { currentEl := .el1, pstate := { el := .el1 } } }
    let m1 := writeSysReg m0 .pmscrEl1 2
    let m1 := writeSysReg m1 .pmsirrEl1 0x100
    let m1 := writeSysReg m1 .pmsicrEl1 5
    let mA := speAdvanceTick m1 3
    let mB := speAdvanceTick m1 5
    let mOff := writeSysReg m1 .pmscrEl1 0
    let mOffA := speAdvanceTick mOff 3
    let full :=
      let t := writeSysReg m0 .pmsfcrEl1 7
      let t := writeSysReg t .pmsevfrEl1 0x5
      let t := writeSysReg t .pmslatfrEl1 10
      writeSysReg t .pmsfcrEl1 0x00010007
    let feOnly :=
      let t := writeSysReg m0 .pmsfcrEl1 1
      writeSysReg t .pmsevfrEl1 0x5
    let ftOnly := writeSysReg m0 .pmsfcrEl1 0x00010002
    let flOnly :=
      let t := writeSysReg m0 .pmsfcrEl1 4
      writeSysReg t .pmslatfrEl1 10
    readSysReg mA .pmsicrEl1 = 2 ∧
    readSysReg mB .pmsicrEl1 = 0x100 ∧
    readSysReg mOffA .pmsicrEl1 = 5 ∧
    speSamplingEnabled m1 ∧ !speSamplingEnabled mOff ∧
    speAcceptSample feOnly 0x7 0 0 ∧
    !speAcceptSample feOnly 0x4 0 0 ∧
    speAcceptSample ftOnly 0 1 0 ∧
    !speAcceptSample ftOnly 0 2 0 ∧
    speAcceptSample flOnly 0 0 10 ∧
    !speAcceptSample flOnly 0 0 9 ∧
    speAcceptSample full 0x7 1 10 ∧
    !speAcceptSample full 0x4 1 10 ∧
    !speAcceptSample full 0x7 2 10 ∧
    !speAcceptSample full 0x7 1 9 := by
  native_decide


def speBufBase : MachineState :=
  { cpu := { mem := Memory.zero }
    sys := { currentEl := .el1, pstate := { el := .el1 } }
    timer := { cntpct := 0x1122334455667788 }
    vtimer := { cntpct := 0x0102030405060708 } }

def speBufState (limit enableWord : UInt64) (ptr : UInt64) : MachineState :=
  let m0 := writeSysReg speBufBase .pmscrEl1 2
  let m1 := writeSysReg m0 .pmblimitrEl1 (limit ||| enableWord)
  let m2 := writeSysReg m1 .pmbptrEl1 ptr
  let m3 := writeSysReg m2 .pmsirrEl1 0x100
  writeSysReg m3 .pmsicrEl1 5

theorem spe_buffer_record_writes :
    let base := speBufState 0x3000 1 0x2000
    let mNoTs := speAdvanceTick base 5
    let baseTs := writeSysReg base .pmscrEl1 0x62
    let mTs := speAdvanceTick baseTs 5
    let baseVirt := writeSysReg base .pmscrEl1 0x22
    let mTsVirt := speAdvanceTick baseVirt 5
    let baseGuest :=
      let m := writeSysReg base .pmscrEl1 0xE2
      { m with sys := { m.sys with
        scrEl3 := scrEcvenBit, cnthctlEl2 := cnthctlEcvBit,
        cntpoffEl2 := 0x1000 } }
    let mTsGuest := speAdvanceTick baseGuest 5
    let baseCtx := writeSysReg
      (writeSysReg base .pmscrEl1 0x2A) .contextidrEl1 0xA1B2C3D4
    let mCtx := speAdvanceTick baseCtx 5
    let baseCtxNoTs := writeSysReg
      (writeSysReg base .pmscrEl1 0x0A) .contextidrEl1 0xA1B2C3D4
    let mCtxNoTs := speAdvanceTick baseCtxNoTs 5
    let baseOff := writeSysReg base .pmblimitrEl1 0x3000
    let mOff := speAdvanceTick baseOff 5
    let baseDisc := writeSysReg base .pmblimitrEl1 0x3005
    let mDisc := speAdvanceTick baseDisc 5
    let baseFilt := writeSysReg (writeSysReg base .pmsfcrEl1 1) .pmsevfrEl1 1
    let mFilt := speAdvanceTick baseFilt 5
    let baseFull := speBufState 0x2000 1 0x1F00
    let mFull1 := speAdvanceTick baseFull 5
    let mFull2 := speAdvanceTick mFull1 0x100
    let mFull3 := speAdvanceTick mFull2 0x100
    mNoTs.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    mNoTs.sys.fgt2.pmsicrEl1 = 0x100 ∧
    mNoTs.sys.fgt2.pmbsrEl1 = 0 ∧
    mNoTs.cpu.mem.read64 0x2000 = 0x0000000000B00048 ∧
    mNoTs.cpu.mem.read64 0x2008 = 0x0000000062200000 ∧
    mNoTs.cpu.mem.read64 0x2010 = 0x1 ∧
    mNoTs.cpu.mem.read64 0x2018 = 0 ∧
    mTs.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    mTs.cpu.mem.read64 0x2000 = 0x0000000000B00048 ∧
    mTs.cpu.mem.read64 0x2008 = 0x0000000062200000 ∧
    mTs.cpu.mem.read64 0x2010 = 0x2233445566778871 ∧
    mTs.cpu.mem.read64 0x2018 = 0x11 ∧
    mTsVirt.cpu.mem.read64 0x2010 = 0x0203040506070871 ∧
    mTsVirt.cpu.mem.read64 0x2018 = 0x1 ∧
    mTsGuest.cpu.mem.read64 0x2010 = 0x2233445566678871 ∧
    mTsGuest.cpu.mem.read64 0x2018 = 0x11 ∧
    mCtx.sys.fgt2.pmbptrEl1 = 0x2028 ∧
    mCtx.cpu.mem.read64 0x2000 = 0xB0A1B2C3D4640048 ∧
    mCtx.cpu.mem.read64 0x2008 = 0x2000000000000000 ∧
    mCtx.cpu.mem.read64 0x2010 = 0x0708710000000062 ∧
    mCtx.cpu.mem.read64 0x2018 = 0x0000010203040506 ∧
    mCtx.cpu.mem.read64 0x2020 = 0 ∧
    mCtxNoTs.sys.fgt2.pmbptrEl1 = 0x2028 ∧
    mCtxNoTs.cpu.mem.read64 0x2000 = 0xB0A1B2C3D4640048 ∧
    mCtxNoTs.cpu.mem.read64 0x2008 = 0x2000000000000000 ∧
    mCtxNoTs.cpu.mem.read64 0x2010 = 0x0000010000000062 ∧
    mCtxNoTs.cpu.mem.read64 0x2018 = 0 ∧
    mCtxNoTs.cpu.mem.read64 0x2020 = 0 ∧
    mOff.sys.fgt2.pmbptrEl1 = 0x2000 ∧ mOff.sys.fgt2.pmbsrEl1 = 0 ∧
    mOff.cpu.mem.read64 0x2000 = 0 ∧
    mDisc.sys.fgt2.pmbptrEl1 = 0x2000 ∧ mDisc.sys.fgt2.pmbsrEl1 = 0 ∧
    mDisc.cpu.mem.read64 0x2000 = 0 ∧
    mFilt.sys.fgt2.pmbptrEl1 = 0x2000 ∧ mFilt.sys.fgt2.pmbsrEl1 = 0 ∧
    mFilt.cpu.mem.read64 0x2000 = 0 ∧
    mFull1.sys.fgt2.pmbptrEl1 = 0x1F20 ∧
    mFull1.cpu.mem.read64 0x1F00 = 0x0000000000B00048 ∧
    mFull2.sys.fgt2.pmbptrEl1 = 0x1F20 ∧
    mFull2.sys.fgt2.pmbsrEl1 = 0x20001 ∧
    mFull2.cpu.mem.read64 0x1F20 = 0 ∧
    mFull3.sys.fgt2.pmbptrEl1 = 0x1F20 ∧
    mFull3.sys.fgt2.pmbsrEl1 = 0x20001 ∧
    mFull3.cpu.mem.read64 0x1F20 = 0 := by
  native_decide


def speExcBase (el : ExceptionLevel) (pm : Bool := false) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el, pm := pm }
             vbarEl1 := 0x400000
             vbarEl2 := 0x800000
             vbarEl3 := 0x600000 } }

theorem spe_profiling_exception_and_pmbirq :
    let base := speExcBase .el1
    let pmbirq := speServicePending
      (writeSysReg (writeSysReg base .pmscrEl1 0) .pmbsrEl1 0x20000)
    let el1Start :=
      let m := writeSysReg base .mdcrEl3 ((1 : UInt64) <<< 51)
      let m := writeSysReg m .pmscrEl1 0x700
      writeSysReg m .pmbsrEl1 0x20000
    let el1Exc := speServicePending el1Start
    let maskedKe := speServicePending
      (let m := writeSysReg base .mdcrEl3 ((1 : UInt64) <<< 51)
       let m := writeSysReg m .pmscrEl1 0x300
       writeSysReg m .pmbsrEl1 0x20000)
    let maskedPm := speServicePending
      (let m := writeSysReg base .mdcrEl3 ((1 : UInt64) <<< 51)
       let m := writeSysReg m .pmscrEl1 0x700
       let m := writeSysReg m .pmbsrEl1 0x20000
       { m with sys := { m.sys with pstate :=
           { m.sys.pstate with pm := true } } })
    let el0Start :=
      let m := writeSysReg (speExcBase .el0) .mdcrEl3 ((1 : UInt64) <<< 51)
      let m := writeSysReg m .pmscrEl1 0x700
      writeSysReg m .pmbsrEl1 0x20000
    let el0Exc := speServicePending el0Start
    let baseNs := speExcBase .el1
    let nsBase := { baseNs with
      sys := { baseNs.sys with security := .nonSecure } }
    let el2Start :=
      let m := writeSysReg nsBase .mdcrEl3 ((1 : UInt64) <<< 51)
      let m := writeSysReg m .pmscrEl2 0x700
      writeSysReg m .pmbsrEl2 0x20000
    let el2Exc := speServicePending el2Start
    let el2Masked :=
      let m := writeSysReg (speExcBase .el2) .mdcrEl3 ((1 : UInt64) <<< 51)
      let m1 := { m with
        sys := { m.sys with security := .nonSecure } }
      let m := { m1 with
        sys := { m1.sys with
          pstate := { m1.sys.pstate with pm := false } } }
      let m := writeSysReg m .pmscrEl2 0x300
      speServicePending (writeSysReg m .pmbsrEl2 0x20000)
    let el3Start :=
      let m := writeSysReg base .mdcrEl3 ((3 : UInt64) <<< 51)
      writeSysReg m .pmbsrEl3 0x20000
    let el3Exc := speServicePending el3Start
    let bufEl3Base :=
      let m := writeSysReg speBufBase .mdcrEl3 ((3 : UInt64) <<< 51)
      let m := writeSysReg m .pmscrEl1 2
      let m := writeSysReg m .pmblimitrEl1 0x2001
      let m := writeSysReg m .pmbptrEl1 0x1F00
      let m := writeSysReg m .pmsirrEl1 0x100
      writeSysReg m .pmsicrEl1 5
    let full1 := speAdvanceTick bufEl3Base 5
    let full2 := speAdvanceTick full1 0x100
    let spsrPm := writeSysReg base .spsrEl1 ((1 : UInt64) <<< 32)
    let bs2 := writeSysReg base .pmbsrEl2 0xFFFFFFFFFFFFFFFF
    let bs3 := writeSysReg base .pmbsrEl3 0xFFFFFFFFFFFFFFFF
    pmbirq.gic.pendingIrq? = some 20 ∧
    pmbirq.sys.currentEl = .el1 ∧ pmbirq.cpu.pc = 0x2000 ∧
    el1Exc.sys.currentEl = .el1 ∧
    el1Exc.sys.esrEl1 = esrForProfilingException 1 false ∧
    el1Exc.sys.elrEl1 = 0x2000 ∧
    el1Exc.cpu.pc = 0x400000 ∧
    el1Exc.sys.pstate.pm = true ∧
    el1Exc.sys.pstate.i = true ∧
    el1Exc.sys.spsrEl1.pm = false ∧
    el1Exc.gic.pendingIrq? = none ∧
    maskedKe.sys.currentEl = .el1 ∧ maskedKe.cpu.pc = 0x2000 ∧
    maskedKe.sys.esrEl1 = 0 ∧ maskedKe.gic.pendingIrq? = none ∧
    maskedPm.sys.currentEl = .el1 ∧ maskedPm.cpu.pc = 0x2000 ∧
    maskedPm.sys.esrEl1 = 0 ∧ maskedPm.gic.pendingIrq? = none ∧
    el0Exc.sys.currentEl = .el1 ∧
    el0Exc.sys.esrEl1 = esrForProfilingException 1 false ∧
    el0Exc.sys.elrEl1 = 0x2000 ∧
    el0Exc.cpu.pc = 0x400400 ∧
    el0Exc.sys.pstate.pm = true ∧
    el0Exc.sys.spsrEl1.el = .el0 ∧
    el2Exc.sys.currentEl = .el2 ∧
    el2Exc.sys.esrEl2 = esrForProfilingException 1 false ∧
    el2Exc.sys.elrEl2 = 0x2000 ∧
    el2Exc.cpu.pc = 0x800400 ∧
    el2Exc.sys.pstate.pm = true ∧
    el2Masked.sys.currentEl = .el2 ∧ el2Masked.cpu.pc = 0x2000 ∧
    el2Masked.sys.esrEl2 = 0 ∧
    el3Exc.sys.currentEl = .el3 ∧
    el3Exc.sys.esrEl3 = esrForProfilingException 1 false ∧
    el3Exc.sys.elrEl3 = 0x2000 ∧
    el3Exc.cpu.pc = 0x600400 ∧
    el3Exc.sys.pstate.pm = true ∧
    full1.sys.fgt2.pmbsrEl1 = 0 ∧
    full2.sys.fgt2.pmbsrEl3 = 0x20001 ∧
    full2.sys.fgt2.pmbsrEl1 = 0 ∧
    spsrPm.sys.spsrEl1.pm ∧
    readSysReg spsrPm .spsrEl1 = ((1 : UInt64) <<< 32) ∧
    readSysReg bs2 .pmbsrEl2 = 0x00FFFFFFFC0FFFFF ∧
    readSysReg bs3 .pmbsrEl3 = 0x00FFFFFFFC0FFFFF := by
  native_decide


theorem spe_nevfr_access_traps_and_filter :
    let allowM3 : UInt64 := (3 : UInt64) <<< 32
    let allowM2 : UInt64 := (1 : UInt64) <<< 12
    let nbspAllow : UInt64 := allowM3 ||| allowM2
    let nbspEnPmsn : UInt64 := nbspAllow ||| ((1 : UInt64) <<< 36)
    let undefEl0 := speStep
      (speState .el0 (.mrs (x 1) .pmsnevfrEl1) nbspEnPmsn)
    let enpmsnTrapEl1 := speStep
      (speState .el1 (.mrs (x 1) .pmsnevfrEl1) nbspAllow)
    let enpmsnAllowEl1 := speStep
      (speState .el1 (.mrs (x 1) .pmsnevfrEl1) nbspEnPmsn)
    let enpmsnTrapEl2 := speStep
      (speState .el2 (.mrs (x 1) .pmsnevfrEl1) nbspAllow)
    let enpmsnAllowEl2 := speStep
      (speState .el2 (.mrs (x 1) .pmsnevfrEl1) nbspEnPmsn)
    let tpmsRead := speStep
      (speState .el1 (.mrs (x 1) .pmsnevfrEl1) allowM3 mdcrEl2TpmsBit)
    let tpmsWrite := speStep
      (speState .el1 (.msr .pmsnevfrEl1 (x 1)) allowM3 mdcrEl2TpmsBit)
    let fgtReadTrap := speStep
      (speState .el1 (.mrs (x 1) .pmsnevfrEl1) nbspEnPmsn 0 0 0 true)
    let fgtReadAllow := speStep
      (speState .el1 (.mrs (x 1) .pmsnevfrEl1) nbspEnPmsn 0
        ((1 : UInt64) <<< 62) 0 true)
    let fgtWriteTrap := speStep
      (speState .el1 (.msr .pmsnevfrEl1 (x 1)) nbspEnPmsn 0 0 0 true)
    let fgtWriteAllow := speStep
      (speState .el1 (.msr .pmsnevfrEl1 (x 1)) nbspEnPmsn 0 0
        ((1 : UInt64) <<< 62) true)
    let m0 : MachineState :=
      { sys := { currentEl := .el1, pstate := { el := .el1 } } }
    let fne := writeSysReg (writeSysReg m0 .pmsfcrEl1 8) .pmsnevfrEl1 5
    let fneOff := writeSysReg m0 .pmsnevfrEl1 5
    let feFne :=
      let m := writeSysReg m0 .pmsfcrEl1 9
      let m := writeSysReg m .pmsevfrEl1 1
      writeSysReg m .pmsnevfrEl1 2
    let fneZero := writeSysReg m0 .pmsfcrEl1 8
    undefEl0.sys.currentEl = .el1 ∧
    undefEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    enpmsnTrapEl1.sys.currentEl = .el3 ∧
    enpmsnTrapEl1.sys.esrEl3 = esrForSysRegTrap .pmsnevfrEl1 false (x 1) ∧
    enpmsnAllowEl1.sys.currentEl = .el1 ∧
    enpmsnAllowEl1.cpu.pc = 0x2004 ∧
    enpmsnTrapEl2.sys.currentEl = .el3 ∧
    enpmsnTrapEl2.sys.esrEl3 = esrForSysRegTrap .pmsnevfrEl1 false (x 1) ∧
    enpmsnAllowEl2.sys.currentEl = .el2 ∧
    enpmsnAllowEl2.cpu.pc = 0x2004 ∧
    tpmsRead.sys.currentEl = .el2 ∧
    tpmsRead.sys.esrEl2 = esrForSysRegTrap .pmsnevfrEl1 false (x 1) ∧
    tpmsWrite.sys.currentEl = .el2 ∧
    tpmsWrite.sys.esrEl2 = esrForSysRegTrap .pmsnevfrEl1 true (x 1) ∧
    fgtReadTrap.sys.currentEl = .el2 ∧
    fgtReadTrap.sys.esrEl2 = esrForSysRegTrap .pmsnevfrEl1 false (x 1) ∧
    fgtReadAllow.sys.currentEl = .el1 ∧ fgtReadAllow.cpu.pc = 0x2004 ∧
    fgtWriteTrap.sys.currentEl = .el2 ∧
    fgtWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmsnevfrEl1 true (x 1) ∧
    fgtWriteAllow.sys.currentEl = .el1 ∧ fgtWriteAllow.cpu.pc = 0x2004 ∧
    !speAcceptSample fne 4 0 0 ∧
    speAcceptSample fne 2 0 0 ∧
    speAcceptSample fne 0 0 0 ∧
    speAcceptSample fneOff 4 0 0 ∧
    speAcceptSample feFne 1 0 0 ∧
    !speAcceptSample feFne 2 0 0 ∧
    !speAcceptSample feFne 3 0 0 ∧
    !speAcceptSample feFne 0 0 0 ∧
    speAcceptSample fneZero 4 0 0 := by
  native_decide


theorem spe_context_el2_packets_and_vhe_alias :
    let m0 : MachineState := {}
    let m := writeSysReg m0 .contextidrEl2 0xA1B2C3D4
    let host : MachineState :=
      { cpu := { pc := 0x2000 }
        sys := { currentEl := .el2, pstate := { el := .el2 },
                 hcrEl2 := hcrE2hBit } }
    let vheW := writeSysReg host .contextidrEl1 0x55667788
    encode (.mrs (x 0) .contextidrEl2) = 0xD53CD020 ∧
    encode (.msr .contextidrEl2 (x 1)) = 0xD51CD021 ∧
    decode? 0xD53CD020 = some (.mrs (x 0) .contextidrEl2) ∧
    decode? 0xD51CD021 = some (.msr .contextidrEl2 (x 1)) ∧
    sysRegClass .contextidrEl2 = .el2 ∧
    readSysReg m .contextidrEl2 = 0xA1B2C3D4 ∧
    vheW.sys.fgt2.contextidrEl2 = 0x55667788 ∧
    readSysReg vheW .contextidrEl2 = 0x55667788 ∧
    readSysReg vheW .contextidrEl1 = 0x55667788 := by
  native_decide

theorem spe_context_packet_records :
    let base := speBufState 0x3000 1 0x2000
    let el2State :=
      let m := { base with
        sys := { base.sys with
          currentEl := .el2, pstate := { el := .el2 }
          fgt2 := { base.sys.fgt2 with
            pmscrEl1 := 0, pmscrEl2 := 0x2A,
            contextidrEl2 := 0xA1B2C3D4 } } }
      m
    let rEl2 := speAdvanceTick el2State 5
    let suppressState :=
      let m := { base with
        sys := { base.sys with
          currentEl := .el2, pstate := { el := .el2 }
          contextidrEl1 := 0xDEADBEEF
          fgt2 := { base.sys.fgt2 with
            pmscrEl1 := 0x0A, pmscrEl2 := 0x22,
            contextidrEl2 := 0xA1B2C3D4 } } }
      m
    let rSuppress := speAdvanceTick suppressState 5
    let dualBase := writeSysReg
      (writeSysReg base .pmscrEl1 0x2A) .contextidrEl1 0xA1B2C3D4
    let dualState := { dualBase with
      sys := { dualBase.sys with
        fgt2 := { dualBase.sys.fgt2 with
          pmscrEl2 := 0x08, contextidrEl2 := 0x55667788 } } }
    let rDual := speAdvanceTick dualState 5
    rEl2.sys.fgt2.pmbptrEl1 = 0x2028 ∧
    rEl2.cpu.mem.read64 0x2000 = 0xB0A1B2C3D4650048 ∧
    rEl2.cpu.mem.read64 0x2008 = 0x4000000000000000 ∧
    rEl2.cpu.mem.read64 0x2010 = 0x0708710000000062 ∧
    rEl2.cpu.mem.read64 0x2018 = 0x0000010203040506 ∧
    rEl2.cpu.mem.read64 0x2020 = 0 ∧
    rSuppress.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    rSuppress.cpu.mem.read64 0x2000 = 0x0000000000B00048 ∧
    rSuppress.cpu.mem.read64 0x2008 = 0x0000000062400000 ∧
    rSuppress.cpu.mem.read64 0x2010 = 0x0203040506070871 ∧
    rSuppress.cpu.mem.read64 0x2018 = 0x1 ∧
    rDual.sys.fgt2.pmbptrEl1 = 0x2030 ∧
    rDual.cpu.mem.read64 0x2000 = 0x65A1B2C3D4640048 ∧
    rDual.cpu.mem.read64 0x2008 = 0x000000B055667788 ∧
    rDual.cpu.mem.read64 0x2010 = 0x0000622000000000 ∧
    rDual.cpu.mem.read64 0x2018 = 0x0405060708710000 ∧
    rDual.cpu.mem.read64 0x2020 = 0x0000000000010203 ∧
    rDual.cpu.mem.read64 0x2028 = 0 := by
  native_decide


theorem spe_sample_collision_reports_coll :
    let base := speBufState 0x3000 1 0x2000
    let collide := speAdvanceTick base (5 + 0x100)
    let noCollide := speAdvanceTick base (5 + 0xFF)
    let el3Base := { base with sys := { base.sys with
      mdcrEl3 := (3 : UInt64) <<< 51 } }
    let el3Collide := speAdvanceTick el3Base (5 + 0x100)
    readSysReg collide .pmbsrEl1 = 0x10000 ∧
    collide.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    readSysReg noCollide .pmbsrEl1 = 0 ∧
    noCollide.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    readSysReg el3Collide .pmbsrEl3 = 0x10000 ∧
    readSysReg el3Collide .pmbsrEl1 = 0 := by
  native_decide

theorem spe_pc_virtual_address_packet :
    let mk (el : ExceptionLevel) (security : SecurityState) : MachineState :=
      { cpu := { pc := 0x00123456789ABCDE }
        sys := { currentEl := el, pstate := { el := el },
                 security := security } }
    spePcVirtualAddress (mk .el0 .secure) = 0x00123456789ABCDE ∧
    spePcVirtualAddress (mk .el1 .secure) = 0x20123456789ABCDE ∧
    spePcVirtualAddress (mk .el2 .secure) = 0x40123456789ABCDE ∧
    spePcVirtualAddress (mk .el3 .secure) = 0x60123456789ABCDE ∧
    spePcVirtualAddress (mk .el0 .nonSecure) = 0x80123456789ABCDE ∧
    spePcVirtualAddress (mk .el1 .nonSecure) = 0xA0123456789ABCDE ∧
    spePcVirtualAddress (mk .el1 .root) = 0xB0123456789ABCDE ∧
    let m0 := speBufState 0x3000 1 0x2000
    let m := { m0 with
      cpu := { m0.cpu with pc := 0x00123456789ABCDE }
      sys := { m0.sys with security := .nonSecure } }
    let r := speAdvanceTick m 5
    r.sys.fgt2.pmbptrEl1 = 0x2020 ∧
    r.cpu.mem.read64 0x2000 = 0x56789ABCDEB00048 ∧
    r.cpu.mem.read64 0x2008 = 0x0000000062A01234 ∧
    r.cpu.mem.read64 0x2010 = 0x1 := by
  native_decide
