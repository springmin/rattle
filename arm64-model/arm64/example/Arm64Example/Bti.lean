-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_BTI / PSTATE.BTYPE: BTI hint encodings, SPSR.BTYPE pack/unpack,
    branch-type propagation for BR/BLR/RET/PAuth branches, guarded-page GP
    bit decoding via the stage-1 MMU, BTI target compatibility including
    implicit PACIASP/PACIBSP and BRK/HLT rules, and BranchTarget exceptions
    (EC=0x0D) with EL0/EL2/EL3 routing. -/

abbrev btiInstr (op : BtiOp) : Instr :=
  .vFp (.misc (.smeZtOp (.bti op)))

theorem bti_encodings :
    encode (btiInstr .none) = 0xD503241F ∧
    encode (btiInstr .c) = 0xD503245F ∧
    encode (btiInstr .j) = 0xD503249F ∧
    encode (btiInstr .jc) = 0xD50324DF ∧
    decode? 0xD503241F = some (btiInstr .none) ∧
    decode? 0xD503245F = some (btiInstr .c) ∧
    decode? 0xD503249F = some (btiInstr .j) ∧
    decode? 0xD50324DF = some (btiInstr .jc) ∧
    decode? (encode (btiInstr .none)) = some (btiInstr .none) ∧
    decode? (encode (btiInstr .c)) = some (btiInstr .c) ∧
    decode? (encode (btiInstr .j)) = some (btiInstr .j) ∧
    decode? (encode (btiInstr .jc)) = some (btiInstr .jc) ∧
    spsrBtypeShift = 10 ∧
    spsrBtypeMask = 0xC00 ∧
    sctlrBt0Bit = (1 : UInt64) <<< 35 ∧
    sctlrBt1Bit = (1 : UInt64) <<< 36 ∧
    esrForBranchTargetBase = 0x36000000 ∧
    guardedPageBit = (1 : UInt64) <<< 50 := by
  decide +kernel

theorem bti_pstate_btype_pack_unpack :
    let m0 : MachineState := {}
    let p3 : PState := { btype := 3 }
    let packed := packPState p3
    let w := writeSysReg m0 .spsrEl1 packed
    let p2 : PState := { btype := 2 }
    (packed &&& spsrBtypeMask) = (3 : UInt64) <<< 10 ∧
    ((packed >>> 10) &&& (3 : UInt64)).toUInt32 = 3 ∧
    w.sys.spsrEl1.btype = 3 ∧
    readSysReg w .spsrEl1 = packed ∧
    (writeSysReg m0 .spsrEl1 0xC00).sys.spsrEl1.btype = 3 ∧
    (writeSysReg m0 .spsrEl1 (packPState p2)).sys.spsrEl1.btype = 2 ∧
    (writeSysReg m0 .spsrEl2 (packPState p2)).sys.spsrEl2.btype = 2 ∧
    (writeSysReg m0 .spsrEl3 (packPState p2)).sys.spsrEl3.btype = 2 ∧
    -- Exception entry saves PSTATE.BTYPE in SPSR and clears PSTATE.BTYPE.
    let mEntry :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el1, pstate := { el := .el1, btype := 3 },
                 vbarEl1 := 0x400000 } }
    let entered := takeException mEntry .synchronous .currentSP0 0
    entered.sys.spsrEl1.btype = 3 ∧
    entered.sys.pstate.btype = 0 ∧
    -- ERET copies SPSR.BTYPE back to PSTATE.BTYPE.
    let mRet :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el1, pstate := { el := .el1 },
                 vbarEl1 := 0x400000, elrEl1 := 0x3000,
                 spsrEl1 := { el := .el1, btype := 2 } } }
    (eret mRet).sys.pstate.btype = 2 ∧
    (eret mRet).cpu.pc = 0x3000 ∧
    esrForBranchTarget 0 = 0x36000000 ∧
    esrForBranchTarget 1 = 0x36000001 ∧
    esrForBranchTarget 2 = 0x36000002 ∧
    esrForBranchTarget 3 = 0x36000003 := by
  decide +kernel

theorem bti_compatibility_rules :
    btiHintCompatible 0 0 = true ∧
    btiHintCompatible 1 0 = false ∧
    btiHintCompatible 1 1 = true ∧
    btiHintCompatible 1 2 = true ∧
    btiHintCompatible 2 1 = true ∧
    btiHintCompatible 2 2 = false ∧
    btiHintCompatible 2 3 = true ∧
    btiHintCompatible 3 1 = false ∧
    btiHintCompatible 3 2 = true ∧
    btiHintCompatible 3 3 = true ∧
    esrForBranchTarget 2 = 0x36000002 := by
  decide +kernel

def btiMemory (guardMask : UInt64) : Memory :=
  let base := Memory.zero
  let m1 := (base.write64 0x10000 0x11003)
  let m2 := (m1.write64 0x11000 0x12003)
  let m3 := (m2.write64 0x12000 0x13003)
  (List.range 8).foldl (fun m n =>
    let page : UInt64 := UInt64.ofNat n * 0x1000
    let guarded := ((guardMask >>> UInt64.ofNat n) &&& (1 : UInt64)) != 0
    let desc : UInt64 := page ||| (3 : UInt64) ||| ((1 : UInt64) <<< 10) |||
      (if guarded then guardedPageBit else (0 : UInt64))
    m.write64 (0x13000 + UInt64.ofNat n * 8) desc) m3

abbrev btiMachine (el : ExceptionLevel) (pc : UInt64) (w : UInt32)
    (btype : UInt32 := 0) (sctlr1 sctlr2 sctlr3 : UInt64 := 0)
    (guardMask : UInt64 := 0) (x0 : UInt64 := 0)
    (pstate : PState := {}) (elr1 : UInt64 := 0) (spsr1 : PState := {})
    (scr hcr : UInt64 := 0) : MachineState :=
  let mem0 := btiMemory guardMask
  let mem1 := mem0.write32 pc w
  { cpu := { pc := pc, mem := mem1, regs := RegFile.zero.set (x 0) x0 }
    sys := { currentEl := el
             pstate := { pstate with el := el, i := true, btype := btype }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2, sctlrEl3 := sctlr3
             ttbr0El1 := 0x10000
             scrEl3 := scr, hcrEl2 := hcr
             elrEl1 := elr1, spsrEl1 := spsr1 } }

abbrev btiStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

abbrev btiBranchState (guarded : Bool) (x0 x16 x30 : UInt64) : State :=
  { pc := 0x2000
    inGuardedPage := guarded
    regs := ((RegFile.zero.set (x 0) x0).set (x 16) x16).set (x 30) x30 }

abbrev btiRunState (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := s.mem.write32 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem bti_branch_next_types :
    let sG := btiBranchState true 0x3000 0x4000 0x5000
    let sU := btiBranchState false 0x3000 0x4000 0x5000
    let rBRG := btiRunState sG (.br (x 0))
    let rBRX16G := btiRunState sG (.br (x 16))
    let rBRU := btiRunState sU (.br (x 0))
    let rBLRG := btiRunState sG (.blr (x 0))
    let rBLRU := btiRunState sU (.blr (x 0))
    let rRET := btiRunState sU (.ret (x 30))
    let rB := btiRunState sU (.b 0)
    let rBL := btiRunState sU (.bl 0)
    let rBtiG := btiRunState sG (btiInstr .c)
    let pBraa := .vFp (.misc (.smeZtOp (.pauthBranch .braa (x 0) (x 16))))
    let pBlraa := .vFp (.misc (.smeZtOp (.pauthBranch .blraa (x 0) (x 16))))
    let pRetaa := .vFp (.misc (.smeZtOp (.pauthRet false false)))
    let rBraa := btiRunState sG pBraa
    let rBlraa := btiRunState sG pBlraa
    let rRetaa := btiRunState sG pRetaa
    rBRG.pc = 0x3000 ∧ rBRG.btype = 3 ∧
    rBRX16G.pc = 0x4000 ∧ rBRX16G.btype = 1 ∧
    rBRU.pc = 0x3000 ∧ rBRU.btype = 1 ∧
    rBLRG.pc = 0x3000 ∧ rBLRG.btype = 2 ∧
    rBLRU.pc = 0x3000 ∧ rBLRU.btype = 2 ∧
    rRET.pc = 0x5000 ∧ rRET.btype = 0 ∧
    rB.btype = 0 ∧ rBL.btype = 0 ∧
    rBtiG.pc = 0x2004 ∧ rBtiG.btype = 0 ∧
    rBraa.pc = 0x3000 ∧ rBraa.btype = 3 ∧
    rBlraa.pc = 0x3000 ∧ rBlraa.btype = 2 ∧
    rRetaa.pc = 0x5000 ∧ rRetaa.btype = 0 ∧
    btiBrNextBType sG (x 16) = 1 ∧
    btiBrNextBType sG (x 17) = 1 ∧
    btiBrNextBType sG (x 0) = 3 ∧
    btiBrNextBType sU (x 0) = 1 := by
  native_decide

theorem bti_guarded_page_rules :
    let mGuard := btiMachine .el1 0x2000 0xD503201F 0 1 0 0 4
    let mNoMmu := btiMachine .el1 0x2000 0xD503201F 0 0 0 0 4
    let mNoGuard := btiMachine .el1 0x2000 0xD503201F 0 1 0 0 0
    let mc2 := btiMachine .el1 0x2000 0 2 1 0 0 4
    let mc3NoBt := btiMachine .el1 0x2000 0 3 1 0 0 4
    let mc3Bt := btiMachine .el1 0x2000 0 3 (1 ||| sctlrBt1Bit) 0 0 4
    let mc0Bt0 := btiMachine .el0 0x2000 0 3 (1 ||| sctlrBt0Bit) 0 0 4
    let mc0Bt1 := btiMachine .el0 0x2000 0 3 (1 ||| sctlrBt1Bit) 0 0 4
    guardedPageAt mGuard 0x2000 = true ∧
    guardedPageAt mGuard 0x3000 = false ∧
    guardedPageAt mNoMmu 0x2000 = false ∧
    guardedPageAt mNoGuard 0x2000 = false ∧
    (syncBtiToCpu mGuard).cpu.inGuardedPage = true ∧
    btiTargetCompatible mc2 0xD503201F = false ∧
    btiTargetCompatible mc2 0xD503241F = false ∧
    btiTargetCompatible mc2 0xD503245F = true ∧
    btiTargetCompatible mc2 0xD503249F = false ∧
    btiTargetCompatible mc2 0xD50324DF = true ∧
    btiTargetCompatible mc2 0xD503233F = true ∧
    btiTargetCompatible mc2 0xD503237F = true ∧
    btiTargetCompatible mc3NoBt 0xD503233F = true ∧
    btiTargetCompatible mc3Bt 0xD503233F = false ∧
    btiTargetCompatible mc3Bt 0xD503237F = false ∧
    btiTargetCompatible mc0Bt0 0xD503233F = false ∧
    btiTargetCompatible mc0Bt1 0xD503233F = true ∧
    btiTargetCompatible mc2 0xD4200000 = true ∧
    btiTargetCompatible mc2 0xD4400000 = true := by
  native_decide

theorem bti_precheck_targets :
    let rTrap := btiStep (btiMachine .el1 0x2000 0xD503201F 2 1 0 0 4)
    let rBtiC := btiStep (btiMachine .el1 0x2000 0xD503245F 2 1 0 0 4)
    let rBtiJ := btiStep (btiMachine .el1 0x2000 0xD503249F 2 1 0 0 4)
    let rBtiJC := btiStep (btiMachine .el1 0x2000 0xD50324DF 2 1 0 0 4)
    let rUnguarded := btiStep (btiMachine .el1 0x2000 0xD503201F 2 1 0 0 0)
    let rNoMmu := btiStep (btiMachine .el1 0x2000 0xD503201F 2 0 0 0 4)
    rTrap.sys.currentEl = .el1 ∧
    rTrap.sys.esrEl1 = 0x36000002 ∧
    rTrap.sys.elrEl1 = 0x2000 ∧
    rTrap.cpu.pc = 0x400000 ∧
    rTrap.sys.pstate.btype = 0 ∧
    rTrap.sys.spsrEl1.btype = 2 ∧
    rBtiC.cpu.pc = 0x2004 ∧ rBtiC.sys.pstate.btype = 0 ∧
    rBtiJ.sys.esrEl1 = 0x36000002 ∧ rBtiJ.cpu.pc = 0x400000 ∧
    rBtiJC.cpu.pc = 0x2004 ∧ rBtiJC.sys.pstate.btype = 0 ∧
    rUnguarded.cpu.pc = 0x2004 ∧ rUnguarded.sys.pstate.btype = 0 ∧
    rNoMmu.cpu.pc = 0x2004 := by
  native_decide

theorem bti_pac_implicit_targets :
    let rPaciaNoBt := btiStep (btiMachine .el1 0x2000 0xD503233F 3 1 0 0 4)
    let rPaciaBt := btiStep (btiMachine .el1 0x2000 0xD503233F 3 (1 ||| sctlrBt1Bit) 0 0 4)
    let rPacibNoBt := btiStep (btiMachine .el1 0x2000 0xD503237F 3 1 0 0 4)
    let rPacibBt := btiStep (btiMachine .el1 0x2000 0xD503237F 3 (1 ||| sctlrBt1Bit) 0 0 4)
    rPaciaNoBt.cpu.pc = 0x2004 ∧ rPaciaNoBt.sys.pstate.btype = 0 ∧
    rPaciaBt.sys.esrEl1 = 0x36000003 ∧
    rPaciaBt.sys.elrEl1 = 0x2000 ∧
    rPaciaBt.cpu.pc = 0x400000 ∧
    rPaciaBt.sys.spsrEl1.btype = 3 ∧
    rPacibNoBt.cpu.pc = 0x2004 ∧
    rPacibBt.sys.esrEl1 = 0x36000003 ∧
    rPacibBt.sys.elrEl1 = 0x2000 ∧
    rPacibBt.cpu.pc = 0x400000 := by
  native_decide

theorem bti_exception_routing :
    let rEl0 := btiStep (btiMachine .el0 0x2000 0xD503201F 1 1 0 0 4)
    let rEl0Tge := btiStep (btiMachine .el0 0x2000 0xD503201F 1 1 0 0 4 0 {}
      (hcr := hcrTgeBit))
    let rEl2 := btiStep (btiMachine .el2 0x2000 0xD503201F 2 1 0 0 4)
    let rEl3 := btiStep (btiMachine .el3 0x2000 0xD503201F 3 1 0 0 4)
    rEl0.sys.currentEl = .el1 ∧
    rEl0.sys.esrEl1 = 0x36000001 ∧
    rEl0.sys.elrEl1 = 0x2000 ∧
    rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.spsrEl1.btype = 1 ∧
    rEl0Tge.sys.currentEl = .el2 ∧
    rEl0Tge.sys.esrEl2 = 0x36000001 ∧
    rEl0Tge.sys.elrEl2 = 0x2000 ∧
    rEl0Tge.cpu.pc = 0x800400 ∧
    rEl0Tge.sys.spsrEl2.btype = 1 ∧
    rEl2.sys.currentEl = .el2 ∧
    rEl2.sys.esrEl2 = 0x36000002 ∧
    rEl2.sys.elrEl2 = 0x2000 ∧
    rEl2.cpu.pc = 0x800000 ∧
    rEl2.sys.pstate.btype = 0 ∧
    rEl3.sys.currentEl = .el3 ∧
    rEl3.sys.esrEl3 = 0x36000003 ∧
    rEl3.sys.elrEl3 = 0x2000 ∧
    rEl3.cpu.pc = 0x600000 := by
  native_decide

theorem bti_branch_target_cycle :
    let mBranch0 := btiMachine .el1 0x2000 (encode (.br (x 0))) 0 1 0 0 12
      (x0 := 0x3000) (pstate := { spSel := true })
    let mBranch := { mBranch0 with
      cpu := { mBranch0.cpu with
        mem := mBranch0.cpu.mem.write32 0x3000 0xD503245F } }
    let afterBranch := btiStep mBranch
    let afterTarget := btiStep afterBranch
    afterBranch.cpu.pc = 0x3000 ∧
    afterBranch.sys.pstate.btype = 3 ∧
    afterTarget.sys.currentEl = .el1 ∧
    afterTarget.sys.esrEl1 = 0x36000003 ∧
    afterTarget.sys.elrEl1 = 0x3000 ∧
    afterTarget.cpu.pc = 0x400200 ∧
    afterTarget.sys.spsrEl1.btype = 3 := by
  native_decide

theorem bti_eret_restores_btype :
    let mEret0 := btiMachine .el1 0x2000 (encode .eret) 0 1 0 0 8 0 {}
      (elr1 := 0x3000) (spsr1 := { el := .el1, btype := 3 })
    let mEret := { mEret0 with
      cpu := { mEret0.cpu with mem := mEret0.cpu.mem.write32 0x3000 0xD503245F } }
    let afterEret := btiStep mEret
    let afterTarget := btiStep afterEret
    afterEret.cpu.pc = 0x3000 ∧
    afterEret.sys.pstate.btype = 3 ∧
    afterEret.sys.pstate.spSel = false ∧
    afterTarget.sys.currentEl = .el1 ∧
    afterTarget.sys.esrEl1 = 0x36000003 ∧
    afterTarget.sys.elrEl1 = 0x3000 ∧
    afterTarget.cpu.pc = 0x400000 ∧
    afterTarget.sys.spsrEl1.btype = 3 := by
  native_decide
