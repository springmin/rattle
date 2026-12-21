-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Pointer authentication: encoding/decoding, APIA/APIB/APDA/APDB/APGA key
    registers and traps, deterministic signing/authentication, XPAC stripping,
    and SCTLR/HCR/SCR enable and trap controls. -/

def pa (op : PauthOp) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauth op rd rn rm)))

def pauthEncodingSamples : List (Instr × UInt32) :=
  [ (pa .pacia (x 5) (x 6) (x 0), 0xDAC100C5)
  , (pa .pacib (x 5) (x 6) (x 0), 0xDAC104C5)
  , (pa .pacda (x 5) (x 6) (x 0), 0xDAC108C5)
  , (pa .pacdb (x 5) (x 6) (x 0), 0xDAC10CC5)
  , (pa .autia (x 5) (x 6) (x 0), 0xDAC110C5)
  , (pa .autib (x 5) (x 6) (x 0), 0xDAC114C5)
  , (pa .autda (x 5) (x 6) (x 0), 0xDAC118C5)
  , (pa .autdb (x 5) (x 6) (x 0), 0xDAC11CC5)
  , (pa .paciza (x 5) (x 31) (x 0), 0xDAC123E5)
  , (pa .pacizb (x 5) (x 31) (x 0), 0xDAC127E5)
  , (pa .pacdza (x 5) (x 31) (x 0), 0xDAC12BE5)
  , (pa .pacdzb (x 5) (x 31) (x 0), 0xDAC12FE5)
  , (pa .autiza (x 5) (x 31) (x 0), 0xDAC133E5)
  , (pa .autizb (x 5) (x 31) (x 0), 0xDAC137E5)
  , (pa .autdza (x 5) (x 31) (x 0), 0xDAC13BE5)
  , (pa .autdzb (x 5) (x 31) (x 0), 0xDAC13FE5)
  , (pa .xpaci (x 5) (x 0) (x 0), 0xDAC143E5)
  , (pa .xpacd (x 5) (x 0) (x 0), 0xDAC147E5)
  , (pa .pacga (x 5) (x 6) (x 7), 0x9AC730C5)
  ]

theorem pauth_encodings :
    pauthEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (pa .pacia (x 0) (x 1) (x 0)) = 0xDAC10020 ∧
    encode (pa .pacib (x 0) (x 1) (x 0)) = 0xDAC10420 ∧
    encode (pa .autia (x 0) (x 1) (x 0)) = 0xDAC11020 ∧
    encode (pa .xpaci (x 0) (x 0) (x 0)) = 0xDAC143E0 ∧
    encode (pa .xpacd (x 0) (x 0) (x 0)) = 0xDAC147E0 ∧
    decode? 0xDAC10020 = some (pa .pacia (x 0) (x 1) (x 0)) ∧
    decode? 0xDAC143E0 = some (pa .xpaci (x 0) (x 0) (x 0)) ∧
    decode? 0xDAC147E0 = some (pa .xpacd (x 0) (x 0) (x 0)) := by
  decide +kernel

def pauthSysRegSamples : List (SysRegId × UInt32) :=
  [ (.apiaKeyLoEl1, 0xD5382100), (.apiaKeyHiEl1, 0xD5382120)
  , (.apibKeyLoEl1, 0xD5382140), (.apibKeyHiEl1, 0xD5382160)
  , (.apdaKeyLoEl1, 0xD5382200), (.apdaKeyHiEl1, 0xD5382220)
  , (.apdbKeyLoEl1, 0xD5382240), (.apdbKeyHiEl1, 0xD5382260)
  , (.apgaKeyLoEl1, 0xD5382300), (.apgaKeyHiEl1, 0xD5382320)
  ]

theorem pauth_key_sysreg_encodings :
    pauthSysRegSamples.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1))) = true ∧
    decode? 0xD5382105 = some (.mrs (x 5) .apiaKeyLoEl1) ∧
    encode (.msr .apiaKeyHiEl1 (x 7)) = 0xD5182127 := by
  decide +kernel

theorem pauth_key_sysreg_rw_mask :
    readSysReg ({} : MachineState) .apiaKeyLoEl1 = 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .apiaKeyLoEl1
      0x1122334455667788) .apiaKeyLoEl1 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .apibKeyHiEl1
      0x99AABBCCDDEEFF00) .apibKeyHiEl1 = 0x99AABBCCDDEEFF00 ∧
    readSysReg (writeSysReg ({} : MachineState) .apdaKeyLoEl1
      0xCAFEBABE12345678) .apdaKeyLoEl1 = 0xCAFEBABE12345678 ∧
    readSysReg (writeSysReg ({} : MachineState) .apdbKeyHiEl1
      0x0123456789ABCDEF) .apdbKeyHiEl1 = 0x0123456789ABCDEF ∧
    readSysReg (writeSysReg ({} : MachineState) .apgaKeyLoEl1
      0xDEADBEEFCAFEF00D) .apgaKeyLoEl1 = 0xDEADBEEFCAFEF00D := by
  decide +kernel

abbrev pauthTrapSys (el : ExceptionLevel) (hcr scr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, scrEl3 := scr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem pauth_control_bits_msr_rw :
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1
      (sctlrEnIaBit ||| sctlrEnIbBit ||| sctlrEnDaBit ||| sctlrEnDbBit))
      .sctlrEl1 = (sctlrEnIaBit ||| sctlrEnIbBit ||| sctlrEnDaBit ||| sctlrEnDbBit) ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl2 sctlrEnIaBit)
      .sctlrEl2 = sctlrEnIaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl3 sctlrEnIbBit)
      .sctlrEl3 = sctlrEnIbBit ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2
      (hcrApiBit ||| hcrApkBit)) .hcrEl2 = (hcrApiBit ||| hcrApkBit) ∧
    readSysReg (writeSysReg ({} : MachineState) .scrEl3
      (scrApiBit ||| scrApkBit)) .scrEl3 = (scrApiBit ||| scrApkBit) ∧
    (hcrEl2ValidMask &&& (hcrApiBit ||| hcrApkBit)) =
      (hcrApiBit ||| hcrApkBit) := by
  decide +kernel

theorem pauth_key_and_instruction_trap_matrix :
    sysRegTrapTarget (pauthTrapSys .el1 0 0) .apiaKeyLoEl1 false = .toEl2 ∧
    sysRegTrapTarget (pauthTrapSys .el1 hcrApkBit scrApkBit)
      .apiaKeyLoEl1 true = .none ∧
    sysRegTrapTarget (pauthTrapSys .el1 hcrApkBit 0)
      .apiaKeyHiEl1 false = .toEl3 ∧
    sysRegTrapTarget (pauthTrapSys .el0 hcrApkBit scrApkBit)
      .apdbKeyLoEl1 false = .toEl1 ∧
    sysRegTrapTarget (pauthTrapSys .el2 0 0) .apgaKeyHiEl1 true = .toEl3 ∧
    sysRegTrapTarget (pauthTrapSys .el3 0 0) .apiaKeyLoEl1 false = .none ∧
    pauthTrapTarget? (pauthTrapSys .el1 0 scrApiBit) .pacia = none ∧
    pauthTrapTarget? (pauthTrapSys .el1 0 scrApiBit) .pacga = some .el2 ∧
    pauthTrapTarget? (pauthTrapSys .el1 hcrApiBit 0) .pacia = none ∧
    pauthTrapTarget? (pauthTrapSys .el1 hcrApiBit 0) .pacga = some .el3 ∧
    pauthTrapTarget? (pauthTrapSys .el1 hcrApiBit scrApiBit) .pacia = none ∧
    pauthTrapTarget? (pauthTrapSys .el1 hcrApiBit scrApiBit) .pacga = none ∧
    pauthTrapTarget? (pauthTrapSys .el0
      (hcrE2hBit ||| hcrTgeBit) scrApiBit) .pacga = none ∧
    pauthTrapTarget? (pauthTrapSys .el3 0 0) .pacga = none := by
  decide +kernel

def pauthEn (enIA enIB enDA enDB : Bool) : PauthState :=
  { apiaLo := 0x1111222233334444, apiaHi := 0xAAAABBBBCCCCDDDD
    apibLo := 0x5555666677778888, apibHi := 0xEEEEFFFF00001111
    apdaLo := 0x2222333344445555, apdaHi := 0xBBBBCCCCDDDDEEEE
    apdbLo := 0x6666777788889999, apdbHi := 0xFFFF000011112222
    apgaLo := 0x13579BDF2468ACE0, apgaHi := 0xFEDCBA9876543210
    enIA := enIA, enIB := enIB, enDA := enDA, enDB := enDB }

abbrev pauthPureState (enIA enIB enDA enDB : Bool) (ptr modv : UInt64) : State :=
  { pc := 0x2000
    pauth := pauthEn enIA enIB enDA enDB
    regs := ((RegFile.zero.set (x 0) ptr).set (x 1) modv).set
      (x 2) ptr }

def pauthRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem pauth_sign_auth_roundtrip_and_xpac :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let kh := (pauthEn true true true true).apiaHi
    let kl := (pauthEn true true true true).apiaLo
    let s0 := pauthPureState true true true true ptr modv
    let sPac := pauthRun s0 (pa .pacia (x 0) (x 1) (x 0))
    let sAut := pauthRun sPac (pa .autia (x 0) (x 1) (x 0))
    let sStrip := pauthRun sPac (pa .xpaci (x 0) (x 0) (x 0))
    let sZero := pauthRun s0 (pa .paciza (x 2) (x 0) (x 0))
    let sZeroAuth := pauthRun sZero (pa .autiza (x 2) (x 0) (x 0))
    let sDis := pauthRun (pauthPureState false false false false ptr modv)
      (pa .pacia (x 0) (x 1) (x 0))
    sPac.getReg (x 0) = pauthAddPac ptr modv kh kl ∧
    sPac.getReg (x 0) ≠ ptr ∧
    sAut.getReg (x 0) = ptr ∧
    sStrip.getReg (x 0) = ptr ∧
    sZero.getReg (x 2) = pauthAddPac ptr 0 kh kl ∧
    sZeroAuth.getReg (x 2) = ptr ∧
    sDis.getReg (x 0) = ptr := by
  native_decide

theorem pauth_auth_failure_and_key_selection :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let s0 := pauthPureState true true true true ptr modv
    let sPac := pauthRun s0 (pa .pacia (x 0) (x 1) (x 0))
    let badA := pauthRun ({ sPac with regs := sPac.regs.set (x 1) 0 } )
      (pa .autia (x 0) (x 1) (x 0))
    let badB := pauthRun ({ sPac with regs := sPac.regs.set (x 1) 0 } )
      (pa .autib (x 0) (x 1) (x 0))
    let sBPac := pauthRun s0 (pa .pacib (x 0) (x 1) (x 0))
    let sBAut := pauthRun sBPac (pa .autib (x 0) (x 1) (x 0))
    let sBAutA := pauthRun sBPac (pa .autia (x 0) (x 1) (x 0))
    let sDPac := pauthRun s0 (pa .pacda (x 0) (x 1) (x 0))
    let sDAut := pauthRun sDPac (pa .autda (x 0) (x 1) (x 0))
    let sDAutI := pauthRun sDPac (pa .autia (x 0) (x 1) (x 0))
    let sDisD := pauthRun (pauthPureState true true false true ptr modv)
      (pa .pacda (x 0) (x 1) (x 0))
    ((badA.getReg (x 0) >>> 61) &&& 3) = 1 ∧
    badA.getReg (x 0) ≠ ptr ∧
    ((badB.getReg (x 0) >>> 61) &&& 3) = 2 ∧
    badB.getReg (x 0) ≠ ptr ∧
    sBPac.getReg (x 0) ≠ ptr ∧
    sBAut.getReg (x 0) = ptr ∧
    sBAutA.getReg (x 0) ≠ ptr ∧
    sDPac.getReg (x 0) ≠ ptr ∧
    sDAut.getReg (x 0) = ptr ∧
    sDAutI.getReg (x 0) ≠ ptr ∧
    sDisD.getReg (x 0) = ptr := by
  native_decide

theorem pauth_pacga_and_strip_helpers :
    let p : PauthState := pauthEn true true true true
    let x : UInt64 := 0x123456789ABCDEF0
    let y : UInt64 := 0x0FEDCBA987654321
    let pac := pauthComputePac x y p.apgaHi p.apgaLo
    let signed := pauthAddPac 0x0000123456789ABC 0x1234 p.apiaHi p.apiaLo
    p.execPauth .pacga 0 x y = (pac &&& 0xFFFFFFFF00000000) ∧
    (p.execPauth .pacga 0 x y &&& 0xFFFFFFFF) = 0 ∧
    pauthStripPointer signed = 0x0000123456789ABC ∧
    pauthStripPointer 0xFFFFFFFFFFFFF000 = 0xFFFFFFFFFFFFF000 ∧
    pauthAddPac 0x0000123456789ABC 0x1234 p.apiaHi p.apiaLo ≠
      pauthAddPac 0x0000123456789ABC 0x1234 p.apibHi p.apibLo ∧
    pauthAddPac 0x0000123456789ABC 0x1234 p.apiaHi p.apiaLo ≠
      pauthAddPac 0x0000123456789ABC 0x1235 p.apiaHi p.apiaLo := by
  native_decide

abbrev pauthSysState (w : UInt32) (hcr scr sctlr : UInt64)
    (ptr modv : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.write32 Memory.zero 0x2000 w
             regs := ((RegFile.zero.set (x 0) ptr).set (x 1) modv)
             pauth := pauthEn false false false false }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             hcrEl2 := hcr, scrEl3 := scr, sctlrEl1 := sctlr } }

theorem pauth_system_sign_roundtrip :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let wPac := encode (pa .pacia (x 0) (x 1) (x 0))
    let wAut := encode (pa .autia (x 0) (x 1) (x 0))
    let m0 := { pauthSysState wPac hcrApiBit scrApiBit sctlrEnIaBit ptr modv with
      cpu := { (pauthSysState wPac hcrApiBit scrApiBit sctlrEnIaBit ptr modv).cpu with
        mem := Memory.write32
          (Memory.write32 Memory.zero 0x2000 wPac) 0x2004 wAut } }
    let m1 : MachineState := match stepSystemWithSysRegs m0 with
      | .running x => x | _ => {}
    let m2 : MachineState := match stepSystemWithSysRegs m1 with
      | .running x => x | _ => {}
    let kh := (pauthEn true true true true).apiaHi
    let kl := (pauthEn true true true true).apiaLo
    m1.cpu.pauth.enIA = true ∧
    m1.cpu.getReg (x 0) = pauthAddPac ptr modv kh kl ∧
    m1.cpu.pc = 0x2004 ∧
    m2.cpu.getReg (x 0) = ptr ∧
    m2.cpu.pc = 0x2008 := by
  native_decide

theorem pauth_system_api_traps :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let wPac := encode (pa .pacia (x 0) (x 1) (x 0))
    let wPacga := encode (pa .pacga (x 2) (x 0) (x 1))
    let toEl2 : MachineState := match
      stepSystemWithSysRegs
        (pauthSysState wPac 0 scrApiBit sctlrEnIaBit ptr modv) with
      | .running m => m | _ => {}
    let toEl3 : MachineState := match
      stepSystemWithSysRegs
        (pauthSysState wPac hcrApiBit 0 sctlrEnIaBit ptr modv) with
      | .running m => m | _ => {}
    let nop : MachineState := match
      stepSystemWithSysRegs
        (pauthSysState wPac 0 0 0 ptr modv) with
      | .running m => m | _ => {}
    let pacgaTrap : MachineState := match
      stepSystemWithSysRegs
        (pauthSysState wPacga 0 scrApiBit 0 ptr modv) with
      | .running m => m | _ => {}
    toEl2.sys.currentEl = .el2 ∧
    toEl2.cpu.pc = 0x800400 ∧
    toEl2.sys.esrEl2 = esrForPacTrap ∧
    toEl2.sys.elrEl2 = 0x2000 ∧
    toEl3.sys.currentEl = .el3 ∧
    toEl3.cpu.pc = 0x600400 ∧
    toEl3.sys.esrEl3 = esrForPacTrap ∧
    toEl3.sys.elrEl3 = 0x2000 ∧
    nop.sys.currentEl = .el1 ∧
    nop.cpu.pc = 0x2004 ∧
    nop.cpu.getReg (x 0) = ptr ∧
    pacgaTrap.sys.currentEl = .el2 ∧
    pacgaTrap.cpu.pc = 0x800400 ∧
    pacgaTrap.sys.esrEl2 = esrForPacTrap := by
  native_decide

theorem pauth_system_key_msr_mrs_and_trap :
    let wMrs := encode (.mrs (x 0) .apiaKeyLoEl1)
    let wMsr := encode (.msr .apiaKeyHiEl1 (x 3))
    let m0 := pauthSysState wMrs hcrApkBit scrApkBit 0 0 0
    let mRead : MachineState := match stepSystemWithSysRegs m0 with
      | .running m => m | _ => {}
    let m1 := { m0 with
      cpu := { m0.cpu with
        mem := Memory.write32
          (Memory.write32 Memory.zero 0x2000 wMrs) 0x2004 wMsr
        regs := (RegFile.zero.set (x 3) 0xDEADBEEFCAFEF00D) }
      sys := { m0.sys with hcrEl2 := hcrApkBit, scrEl3 := scrApkBit } }
    let mAfterRead : MachineState := match stepSystemWithSysRegs m1 with
      | .running m => m | _ => {}
    let mAfterWrite : MachineState := match
      stepSystemWithSysRegs mAfterRead with
      | .running m => m | _ => {}
    let trapEl2 : MachineState := match
      stepSystemWithSysRegs
        { m0 with sys := { m0.sys with hcrEl2 := 0, scrEl3 := scrApkBit } } with
      | .running m => m | _ => {}
    mRead.cpu.getReg (x 0) = (pauthEn true true true true).apiaLo ∧
    mRead.cpu.pc = 0x2004 ∧
    mAfterRead.cpu.getReg (x 0) = (pauthEn true true true true).apiaLo ∧
    mAfterRead.cpu.pc = 0x2004 ∧
    mAfterWrite.cpu.pauth.apiaHi = 0xDEADBEEFCAFEF00D ∧
    mAfterWrite.cpu.pc = 0x2008 ∧
    trapEl2.sys.currentEl = .el2 ∧
    trapEl2.cpu.pc = 0x800400 ∧
    trapEl2.sys.esrEl2 = esrForSysRegTrap .apiaKeyLoEl1 false (x 0) ∧
    trapEl2.sys.elrEl2 = 0x2004 := by
  native_decide
