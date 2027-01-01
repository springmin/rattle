-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_PAuth_LR: two-modifier 171615 instructions, SPPC return-address
    signing/authentication and returns, PACM/PSTATE.PACM control and
    SCTLR2/HCRX enable gating, SPSR bit 35, exception clearing and ERET
    restoration. -/

def pl (op : PauthOp) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauth op rd rn rm)))

def pli (isRet isKeyB : Bool) (imm16 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthSppcImm isRet isKeyB imm16)))

def plr (isKeyB : Bool) (rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthRetSppcReg isKeyB rm)))

def pacmInstr : Instr :=
  .vFp (.misc (.smeZtOp .pauthPacm))

def plEncodingSamples : List (Instr × UInt32) :=
  [ (pl .pacia171615 (x 17) (x 16) (x 15), 0xDAC18BFE)
  , (pl .pacib171615 (x 17) (x 16) (x 15), 0xDAC18FFE)
  , (pl .autia171615 (x 17) (x 16) (x 15), 0xDAC1BBFE)
  , (pl .autib171615 (x 17) (x 16) (x 15), 0xDAC1BFFE)
  , (pl .paciasppc (x 30) (x 31) (x 0), 0xDAC1A3FE)
  , (pl .pacibsppc (x 30) (x 31) (x 0), 0xDAC1A7FE)
  , (pl .pacnbiasppc (x 30) (x 31) (x 0), 0xDAC183FE)
  , (pl .pacnbibsppc (x 30) (x 31) (x 0), 0xDAC187FE)
  , (pl .autiasppcr (x 30) (x 31) (x 5), 0xDAC190BE)
  , (pl .autibsppcr (x 30) (x 31) (x 5), 0xDAC194BE)
  , (pli false false 0, 0xF380001F)
  , (pli false false 1, 0xF380003F)
  , (pli false true 0, 0xF3A0001F)
  , (pli false true 1, 0xF3A0003F)
  , (pli true false 0, 0x5500001F)
  , (pli true false 1, 0x5500003F)
  , (pli true true 0, 0x5520001F)
  , (pli true true 1, 0x5520003F)
  , (plr false (x 0), 0xD65F0BE0)
  , (plr false (x 5), 0xD65F0BE5)
  , (plr true (x 0), 0xD65F0FE0)
  , (plr true (x 5), 0xD65F0FE5)
  , (pacmInstr, 0xD50324FF)
  ]

theorem pauth_lr_encodings :
    plEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (plr false (x 31)) = 0 ∧
    encode (plr true (x 31)) = 0 ∧
    encode (pli false false 0x10000) = 0 ∧
    decode? 0xD65F0BFF = some (.vFp (.misc (.smeZtOp (.pauthRet false false)))) ∧
    decode? 0xD50324FF = some (.vFp (.misc (.smeZtOp .pauthPacm))) := by
  decide +kernel

def plKeys (enIA enIB : Bool) : PauthState :=
  { apiaLo := 0x1111222233334444, apiaHi := 0xAAAABBBBCCCCDDDD
    apibLo := 0x5555666677778888, apibHi := 0xEEEEFFFF00001111
    apdaLo := 0x2222333344445555, apdaHi := 0xBBBBCCCCDDDDEEEE
    apdbLo := 0x6666777788889999, apdbHi := 0xFFFF000011112222
    apgaLo := 0x13579BDF2468ACE0, apgaHi := 0xFEDCBA9876543210
    enIA := enIA, enIB := enIB, enDA := true, enDB := true }

def plRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem pauth_lr_modifier_helpers :
    let m1 : UInt64 := 0x0011223344556677
    let m2 : UInt64 := 0x8899AABBCCDDEEFF
    let ptr : UInt64 := 0x0000123456789ABC
    let kh : UInt64 := 0xAAAABBBBCCCCDDDD
    let kl : UInt64 := 0x1111222233334444
    pauthCombineModifiers m1 m2 =
      (((m2 >>> 5) &&& (0xFFFFFFFF : UInt64)) <<< 32) |||
        ((m1 >>> 4) &&& (0xFFFFFFFF : UInt64)) ∧
    pauthAddPacMode2 {} false ptr m1 m2 kh kl =
      pauthAddPacMode {} false ptr (pauthCombineModifiers m1 m2) kh kl ∧
    (pauthAuthPointerMode2 {} false
        (pauthAddPacMode2 {} false ptr m1 m2 kh kl)
        m1 m2 kh kl 0).value = ptr := by
  native_decide

theorem pauth_lr_171615_and_sppc_exec :
    let ptr : UInt64 := 0x0000123456789ABC
    let m1 : UInt64 := 0x0000000011112233
    let m2 : UInt64 := 0x0000000044556677
    let sp : UInt64 := 0x00007FFF00001234
    let k := plKeys true true
    let s0 : State :=
      { pc := 0x2000, sp := sp, pauth := k
        regs := (((RegFile.zero.set (x 17) ptr).set (x 16) m1).set
          (x 15) m2).set (x 30) ptr }
    let sA := plRun s0 (pl .pacia171615 (x 17) (x 16) (x 15))
    let sA1 := plRun
      { sA with regs := (sA.regs.set (x 16) m1).set (x 15) m2 }
      (pl .autia171615 (x 17) (x 16) (x 15))
    let sB := plRun s0 (pl .pacib171615 (x 17) (x 16) (x 15))
    let sB1 := plRun
      { sB with regs := (sB.regs.set (x 16) m1).set (x 15) m2 }
      (pl .autib171615 (x 17) (x 16) (x 15))
    let sppcA := plRun s0 (pl .paciasppc (x 30) (x 31) (x 0))
    let sppcB := plRun s0 (pl .pacibsppc (x 30) (x 31) (x 0))
    let nbiA := plRun s0 (pl .pacnbiasppc (x 30) (x 31) (x 0))
    let nbiB := plRun s0 (pl .pacnbibsppc (x 30) (x 31) (x 0))
    let sAuthA := plRun
      { sppcA with pc := 0x2004, regs := sppcA.regs.set (x 16) m1 }
      (pli false false 1)
    let sAuthB := plRun
      { sppcB with pc := 0x2004, regs := sppcB.regs.set (x 16) m1 }
      (pli false true 1)
    let sAuthBad := plRun
      { sppcA with pc := 0x2004, regs := sppcA.regs.set (x 16) m1 }
      (pli false false 2)
    let sAuthReg := plRun
      { sppcA with regs := sppcA.regs.set (x 7) 0x2000 }
      (pl .autiasppcr (x 30) (x 31) (x 7))
    let sAuthRegB := plRun
      { sppcB with regs := sppcB.regs.set (x 7) 0x2000 }
      (pl .autibsppcr (x 30) (x 31) (x 7))
    let signedA := pauthAddPacMode2 {} false ptr sp 0x2000 k.apiaHi k.apiaLo
    let signedB := pauthAddPacMode2 {} false ptr sp 0x2000 k.apibHi k.apibLo
    let sRetBase : State :=
      { s0 with pc := 0x2004, regs := s0.regs.set (x 30) signedA }
    let rRetA := plRun sRetBase (pli true false 1)
    let rRetB := plRun
      { sRetBase with regs := s0.regs.set (x 30) signedB }
      (pli true true 1)
    let rRetAreg := plRun
      { sRetBase with regs := (s0.regs.set (x 30) signedA).set (x 7) 0x2000 }
      (plr false (x 7))
    let rRetBreg := plRun
      { sRetBase with regs := (s0.regs.set (x 30) signedB).set (x 7) 0x2000 }
      (plr true (x 7))
    sA.getReg (x 17) =
      pauthAddPacMode2 {} false ptr m1 m2 k.apiaHi k.apiaLo ∧
    sA.getReg (x 17) ≠ pauthAddPac ptr m1 k.apiaHi k.apiaLo ∧
    sA1.getReg (x 17) = ptr ∧
    sB.getReg (x 17) =
      pauthAddPacMode2 {} false ptr m1 m2 k.apibHi k.apibLo ∧
    sB1.getReg (x 17) = ptr ∧
    sppcA.getReg (x 30) = signedA ∧
    sppcB.getReg (x 30) = signedB ∧
    nbiA.getReg (x 30) = signedA ∧
    nbiB.getReg (x 30) = signedB ∧
    sAuthA.getReg (x 30) = ptr ∧ sAuthA.pc = 0x2008 ∧
    sAuthB.getReg (x 30) = ptr ∧ sAuthB.pc = 0x2008 ∧
    sAuthBad.getReg (x 30) ≠ ptr ∧
    sAuthReg.getReg (x 30) = ptr ∧
    sAuthRegB.getReg (x 30) = ptr ∧
    rRetA.pc = ptr ∧ rRetA.getReg (x 30) = signedA ∧
    rRetB.pc = ptr ∧ rRetB.getReg (x 30) = signedB ∧
    rRetAreg.pc = ptr ∧ rRetBreg.pc = ptr := by
  native_decide

theorem pauth_lr_pacm_pure_exec :
    let ptr : UInt64 := 0x0000123456789ABC
    let m1 : UInt64 := 0x0000000011112233
    let m2 : UInt64 := 0x0000000044556677
    let sp : UInt64 := 0x00007FFF00001234
    let k := plKeys true true
    let base : State :=
      { pc := 0x2000, sp := sp, pauth := k
        regs := (((RegFile.zero.set (x 17) ptr).set (x 16) m1).set
          (x 15) m2).set (x 30) ptr }
    let on := plRun { base with pacm := false, pacmEnabled := true } pacmInstr
    let off := plRun { base with pacm := true, pacmEnabled := false } pacmInstr
    let spOff := plRun { base with pacm := false }
      (pl .paciasp (x 30) (x 31) (x 0))
    let spOn := plRun { base with pacm := true }
      (pl .paciasp (x 30) (x 31) (x 0))
    let spSigned := pauthAddPacMode2 {} false ptr sp 0x2000 k.apiaHi k.apiaLo
    let autSpOn := plRun
      { base with pacm := true, regs := (base.regs.set (x 30) spSigned).set (x 16) 0x2000 }
      (pl .autiasp (x 30) (x 31) (x 0))
    let s1716Off := plRun { base with pacm := false }
      (pl .pacia1716 (x 17) (x 16) (x 0))
    let s1716On := plRun { base with pacm := true }
      (pl .pacia1716 (x 17) (x 16) (x 0))
    let signed1716 := pauthAddPacMode2 {} false ptr m1 m2 k.apiaHi k.apiaLo
    let aut1716On := plRun
      { base with pacm := true, regs := (((base.regs.set (x 17) signed1716).set (x 16) m1).set (x 15) m2) }
      (pl .autia1716 (x 17) (x 16) (x 0))
    on.pacm = true ∧ on.pc = 0x2004 ∧
    off.pacm = false ∧ off.pc = 0x2004 ∧
    spOff.getReg (x 30) = pauthAddPac ptr sp k.apiaHi k.apiaLo ∧
    spOn.getReg (x 30) = spSigned ∧
    spOn.getReg (x 30) ≠ spOff.getReg (x 30) ∧
    autSpOn.getReg (x 30) = ptr ∧
    s1716Off.getReg (x 17) = pauthAddPac ptr m1 k.apiaHi k.apiaLo ∧
    s1716On.getReg (x 17) = signed1716 ∧
    s1716On.getReg (x 17) ≠ s1716Off.getReg (x 17) ∧
    aut1716On.getReg (x 17) = ptr := by
  native_decide

def plSystemState (el : ExceptionLevel) (scr hcrx : UInt64)
    (sctlr2El1 sctlr2El2 sctlr2El3 : UInt64)
    (hcr : UInt64 := 0) (pstate : PState := {}) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := pstate,
             scrEl3 := scr, hcrxEl2 := hcrx, hcrEl2 := hcr,
             fgt2 := { sctlr2El1 := sctlr2El1,
                       sctlr2El2 := sctlr2El2,
                       sctlr2El3 := sctlr2El3 } } }

theorem pauth_lr_pacm_enable_gating_and_psr :
    let scrBoth := scrHxenBit ||| scrSctlr2enBit
    let hcrxBoth := hcrxSctlr2enBit ||| hcrxPacmenBit
    let el1On := plSystemState .el1 scrBoth hcrxBoth
      sctlr2EnPacmBit 0 0
    let el1NoHcrxPacm := plSystemState .el1 scrBoth hcrxSctlr2enBit
      sctlr2EnPacmBit 0 0
    let el1NoSctlr2Bit := plSystemState .el1 scrBoth hcrxBoth
      sctlr2EnPacm0Bit 0 0
    let el2On := plSystemState .el2 scrSctlr2enBit hcrxBoth 0
      sctlr2EnPacmBit 0
    let el2NoScr := plSystemState .el2 0 hcrxBoth 0
      sctlr2EnPacmBit 0
    let el3On := plSystemState .el3 0 0 0 0 sctlr2EnPacmBit
    let el3Off := plSystemState .el3 0 0 0 0 sctlr2EnPacm0Bit
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    let el0HostOn := plSystemState .el0 scrSctlr2enBit hcrxBoth 0
      sctlr2EnPacm0Bit 0 hostHcr
    let el0HostOff := plSystemState .el0 scrSctlr2enBit hcrxBoth 0
      sctlr2EnPacmBit 0 hostHcr
    let el0GuestOn := plSystemState .el0 scrBoth hcrxBoth
      sctlr2EnPacm0Bit 0 0
    let mSpsr := plSystemState .el1 scrBoth hcrxBoth 0 0 0
    let mSpsrWritten := writeSysReg mSpsr .spsrEl1 spsrPacmBit
    let mExc := plSystemState .el1 scrBoth hcrxBoth 0 0 0
      (pstate := { el := .el1, pacm := true })
    let mExcTaken := takeException mExc .synchronous .lowerA64
    let spsrOn : PState := { el := .el1, pacm := true }
    let mEretOn := plSystemState .el1 scrBoth hcrxBoth
      sctlr2EnPacmBit 0 0 (pstate := { el := .el1 })
    let mEretOff := plSystemState .el1 scrBoth hcrxSctlr2enBit
      sctlr2EnPacmBit 0 0 (pstate := { el := .el1 })
    let rEretOn := eretWithTarget
      { mEretOn with sys := { mEretOn.sys with
          spsrEl1 := spsrOn, elrEl1 := 0x2004,
          currentEl := .el1, pstate := { el := .el1 } } } 0x3000
    let rEretOff := eretWithTarget
      { mEretOff with sys := { mEretOff.sys with
          spsrEl1 := spsrOn, elrEl1 := 0x2004,
          currentEl := .el1, pstate := { el := .el1 } } } 0x3000
    isPacmEnabled el1On = true ∧
    isPacmEnabled el1NoHcrxPacm = false ∧
    isPacmEnabled el1NoSctlr2Bit = false ∧
    isPacmEnabled el2On = true ∧
    isPacmEnabled el2NoScr = false ∧
    isPacmEnabledAt el3On .el3 = true ∧
    isPacmEnabledAt el3Off .el3 = false ∧
    isPacmEnabledAt el0HostOn .el0 = true ∧
    isPacmEnabledAt el0HostOff .el0 = false ∧
    isPacmEnabledAt el0GuestOn .el0 = true ∧
    (packPState { pacm := true } &&& spsrPacmBit) != 0 ∧
    (packPState { pacm := false } &&& spsrPacmBit) == 0 ∧
    mSpsrWritten.sys.spsrEl1.pacm = true ∧
    mExcTaken.sys.pstate.pacm = false ∧
    mExcTaken.sys.spsrEl1.pacm = true ∧
    rEretOn.sys.pstate.pacm = true ∧
    rEretOff.sys.pstate.pacm = false := by
  native_decide

def plOutcome : SystemOutcome → MachineState
  | .running m => m
  | _ => {}

theorem pauth_lr_pacm_system_step :
    let mOn : MachineState :=
      { cpu := { pc := 0x2000,
                 mem := Memory.write32 Memory.zero 0x2000 (encode pacmInstr) }
        sys := { currentEl := .el3, pstate := { el := .el3 },
                 fgt2 := { sctlr2El3 := sctlr2EnPacmBit } } }
    let mOff : MachineState :=
      { cpu := { pc := 0x2000,
                 mem := Memory.write32 Memory.zero 0x2000 (encode pacmInstr) }
        sys := { currentEl := .el3, pstate := { el := .el3 },
                 fgt2 := { sctlr2El3 := 0 } } }
    let rOn := plOutcome (stepSystem mOn)
    let rOff := plOutcome (stepSystem mOff)
    rOn.cpu.pc = 0x2004 ∧ rOn.sys.pstate.pacm = true ∧
    rOff.cpu.pc = 0x2004 ∧ rOff.sys.pstate.pacm = false := by
  native_decide

theorem pauth_lr_bti_sppc_compatibility :
    let m0 := plSystemState .el1 0 0 0 0 0
      (pstate := { el := .el1, btype := 3 })
    let mBtClear := { m0 with sys := { m0.sys with sctlrEl1 := 0 } }
    let mBtSet := { m0 with sys := { m0.sys with sctlrEl1 := sctlrBt1Bit } }
    btiTargetCompatible mBtClear 0xDAC1A3FE = true ∧
    btiTargetCompatible mBtClear 0xDAC1A7FE = true ∧
    btiTargetCompatible mBtSet 0xDAC1A3FE = false ∧
    btiTargetCompatible mBtSet 0xDAC1A7FE = false ∧
    btiTargetCompatible mBtClear 0xDAC183FE = false ∧
    btiTargetCompatible mBtClear 0xDAC187FE = false := by
  native_decide
