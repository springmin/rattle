-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_PAN / FEAT_PAN3 / FEAT_UAO / FEAT_SSBS / FEAT_DIT:
    PAN/UAO/DIT/SSBS system registers and `MSR <pstate>, #imm`,
    SPSR bits, exception-entry and ERET behaviour, PAN and EPAN data
    permission checks (including TLB hits), UAO-aware LDTR/STTR family,
    and the AArch64.IsUnprivAccessPriv helper. -/

abbrev msrPstate (field : PstateImmField) (imm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.msrPstateImm field imm)))

abbrev unprivInstr (isLoad : Bool) (bits : UInt32) (signed dest64 : Bool)
    (rt rn : Reg) (imm9 : UInt32 := 0) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivMem isLoad bits signed dest64 false false false rt rn imm9)))

theorem pstate_reg_encodings :
    encode (.mrs (x 0) .pan) = 0xD5384260 ∧
    encode (.msr .pan (x 1)) = 0xD5184261 ∧
    encode (.mrs (x 0) .uao) = 0xD5384280 ∧
    encode (.msr .uao (x 1)) = 0xD5184281 ∧
    encode (.mrs (x 0) .dit) = 0xD53B42A0 ∧
    encode (.msr .dit (x 1)) = 0xD51B42A1 ∧
    encode (.mrs (x 0) .ssbs) = 0xD53B42C0 ∧
    encode (.msr .ssbs (x 1)) = 0xD51B42C1 ∧
    encode (msrPstate .pan 0) = 0xD500409F ∧
    encode (msrPstate .pan 1) = 0xD500419F ∧
    encode (msrPstate .uao 0) = 0xD500407F ∧
    encode (msrPstate .uao 1) = 0xD500417F ∧
    encode (msrPstate .dit 0) = 0xD503405F ∧
    encode (msrPstate .dit 1) = 0xD503415F ∧
    encode (msrPstate .ssbs 0) = 0xD503403F ∧
    encode (msrPstate .ssbs 1) = 0xD503413F ∧
    decode? 0xD5384260 = some (.mrs (x 0) .pan) ∧
    decode? 0xD5184261 = some (.msr .pan (x 1)) ∧
    decode? 0xD5384280 = some (.mrs (x 0) .uao) ∧
    decode? 0xD5184281 = some (.msr .uao (x 1)) ∧
    decode? 0xD53B42A0 = some (.mrs (x 0) .dit) ∧
    decode? 0xD51B42A1 = some (.msr .dit (x 1)) ∧
    decode? 0xD53B42C0 = some (.mrs (x 0) .ssbs) ∧
    decode? 0xD51B42C1 = some (.msr .ssbs (x 1)) ∧
    decode? 0xD500409F = some (msrPstate .pan 0) ∧
    decode? 0xD500419F = some (msrPstate .pan 1) ∧
    decode? 0xD500407F = some (msrPstate .uao 0) ∧
    decode? 0xD500417F = some (msrPstate .uao 1) ∧
    decode? 0xD503405F = some (msrPstate .dit 0) ∧
    decode? 0xD503415F = some (msrPstate .dit 1) ∧
    decode? 0xD503403F = some (msrPstate .ssbs 0) ∧
    decode? 0xD503413F = some (msrPstate .ssbs 1) ∧
    spsrPanBit = (1 : UInt64) <<< 22 ∧
    spsrUaoBit = (1 : UInt64) <<< 23 ∧
    spsrDitBit = (1 : UInt64) <<< 24 ∧
    spsrSsbsBit = (1 : UInt64) <<< 12 ∧
    sctlrSpanBit = (1 : UInt64) <<< 23 ∧
    sctlrDssbsBit = (1 : UInt64) <<< 44 ∧
    sctlrEpanBit = (1 : UInt64) <<< 57 := by
  decide +kernel

theorem pstate_unpriv_mem_encodings :
    encode (unprivInstr true 64 false true (x 0) (x 1)) = 0xF8400820 ∧
    encode (unprivInstr false 64 false true (x 0) (x 1)) = 0xF8000820 ∧
    encode (unprivInstr true 32 false false (x 0) (x 1)) = 0xB8400820 ∧
    encode (unprivInstr false 32 false false (x 0) (x 1)) = 0xB8000820 ∧
    encode (unprivInstr true 8 false false (x 0) (x 1)) = 0x38400820 ∧
    encode (unprivInstr false 8 false false (x 0) (x 1)) = 0x38000820 ∧
    encode (unprivInstr true 16 false false (x 0) (x 1)) = 0x78400820 ∧
    encode (unprivInstr false 16 false false (x 0) (x 1)) = 0x78000820 ∧
    encode (unprivInstr true 8 true true (x 0) (x 1)) = 0x38800820 ∧
    encode (unprivInstr true 8 true false (x 0) (x 1)) = 0x38C00820 ∧
    encode (unprivInstr true 16 true true (x 0) (x 1)) = 0x78800820 ∧
    encode (unprivInstr true 16 true false (x 0) (x 1)) = 0x78C00820 ∧
    encode (unprivInstr true 32 true true (x 0) (x 1)) = 0xB8800820 ∧
    encode (unprivInstr true 64 false true (x 0) (x 1) 8) = 0xF8408820 ∧
    encode (unprivInstr false 64 false true (x 0) (x 1) 0x1F8) = 0xF81F8820 ∧
    decode? 0xF8400820 = some (unprivInstr true 64 false true (x 0) (x 1)) ∧
    decode? 0xF8000820 = some (unprivInstr false 64 false true (x 0) (x 1)) ∧
    decode? 0xB8400820 = some (unprivInstr true 32 false false (x 0) (x 1)) ∧
    decode? 0xB8000820 = some (unprivInstr false 32 false false (x 0) (x 1)) ∧
    decode? 0x38400820 = some (unprivInstr true 8 false false (x 0) (x 1)) ∧
    decode? 0x38000820 = some (unprivInstr false 8 false false (x 0) (x 1)) ∧
    decode? 0x78400820 = some (unprivInstr true 16 false false (x 0) (x 1)) ∧
    decode? 0x78000820 = some (unprivInstr false 16 false false (x 0) (x 1)) ∧
    decode? 0x38800820 = some (unprivInstr true 8 true true (x 0) (x 1)) ∧
    decode? 0x38C00820 = some (unprivInstr true 8 true false (x 0) (x 1)) ∧
    decode? 0x78800820 = some (unprivInstr true 16 true true (x 0) (x 1)) ∧
    decode? 0x78C00820 = some (unprivInstr true 16 true false (x 0) (x 1)) ∧
    decode? 0xB8800820 = some (unprivInstr true 32 true true (x 0) (x 1)) ∧
    decode? 0xF8408820 = some (unprivInstr true 64 false true (x 0) (x 1) 8) ∧
    decode? 0xF81F8820 = some (unprivInstr false 64 false true (x 0) (x 1) 0x1F8) ∧
    -- Unscaled LDR/STUR encodings remain distinct from LDTR/STTR.
    decode? 0xF8400020 = some (.ldur64 (x 0) (x 1) 0) ∧
    decode? 0xF8000020 = some (.stur64 (x 0) (x 1) 0) := by
  decide +kernel

theorem pstate_register_rw_and_spsr :
    readSysReg (writeSysReg ({} : MachineState) .pan 0xFFFFFFFF) .pan = spsrPanBit ∧
    (writeSysReg ({} : MachineState) .pan spsrPanBit).sys.pstate.pan = true ∧
    (writeSysReg ({} : MachineState) .pan spsrPanBit).cpu.pan = true ∧
    readSysReg (writeSysReg ({} : MachineState) .pan 0) .pan = 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .uao 0xFFFFFFFF) .uao = spsrUaoBit ∧
    (writeSysReg ({} : MachineState) .uao spsrUaoBit).sys.pstate.uao = true ∧
    (writeSysReg ({} : MachineState) .uao spsrUaoBit).cpu.uao = true ∧
    readSysReg (writeSysReg ({} : MachineState) .dit 0xFFFFFFFF) .dit = spsrDitBit ∧
    (writeSysReg ({} : MachineState) .dit spsrDitBit).sys.pstate.dit = true ∧
    (writeSysReg ({} : MachineState) .dit spsrDitBit).cpu.dit = true ∧
    readSysReg (writeSysReg ({} : MachineState) .ssbs 0xFFFFFFFF) .ssbs = spsrSsbsBit ∧
    (writeSysReg ({} : MachineState) .ssbs spsrSsbsBit).sys.pstate.ssbs = true ∧
    (writeSysReg ({} : MachineState) .ssbs spsrSsbsBit).cpu.ssbs = true ∧
    (packPState { pan := true, uao := true, dit := true, ssbs := true } &&&
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)) =
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit) ∧
    (writeSysReg ({} : MachineState) .spsrEl1
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl1.pan = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl1.uao = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl1.dit = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl1.ssbs = true ∧
    (writeSysReg ({} : MachineState) .spsrEl2
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl2.pan = true ∧
    (writeSysReg ({} : MachineState) .spsrEl2
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl2.ssbs = true ∧
    (writeSysReg ({} : MachineState) .spsrEl3
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl3.dit = true ∧
    (writeSysReg ({} : MachineState) .spsrEl3
      (spsrPanBit ||| spsrUaoBit ||| spsrDitBit ||| spsrSsbsBit)).sys.spsrEl3.uao = true ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.pan = false ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.uao = false ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.dit = false ∧
    (writeSysReg ({} : MachineState) .spsrEl1 0).sys.spsrEl1.ssbs = false := by
  decide +kernel

theorem pstate_sysreg_access_rules :
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .pan false = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      .uao true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      .dit true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      .ssbs false = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el2, pstate := { el := .el2 } } } : MachineState)
      .pan true = .none ∧
    sysRegTrapTarget
      ({ sys := { currentEl := .el3, pstate := { el := .el3 } } } : MachineState)
      .uao false = .none ∧
    let panTrap := trapSysRegAccess
      ({ cpu := { pc := 0x2000 },
         sys := { currentEl := .el0, pstate := { el := .el0 },
                  vbarEl1 := 0x400000, vbarEl2 := 0x800000 } } : MachineState)
      ({} : State) .pan false (x 0)
    let uaoTrap := trapSysRegAccess
      ({ cpu := { pc := 0x2000 },
         sys := { currentEl := .el0, pstate := { el := .el0 },
                  hcrEl2 := hcrTgeBit,
                  vbarEl1 := 0x400000, vbarEl2 := 0x800000 } } : MachineState)
      ({} : State) .uao true (x 1)
    (panTrap.map (fun m => m.sys.currentEl)) = some .el1 ∧
    (panTrap.map (fun m => m.sys.esrEl1)) = some esrForUndefinedInstruction ∧
    (panTrap.map (fun m => m.cpu.pc)) = some 0x400400 ∧
    (uaoTrap.map (fun m => m.sys.currentEl)) = some .el2 ∧
    (uaoTrap.map (fun m => m.sys.esrEl2)) = some esrForUndefinedInstruction ∧
    (uaoTrap.map (fun m => m.cpu.pc)) = some 0x800400 ∧
    (accessTrapOfMisc?
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      (.smeZtOp (.msrPstateImm .pan 1))).isSome = true ∧
    (accessTrapOfMisc?
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      (.smeZtOp (.msrPstateImm .uao 1))).isSome = true ∧
    (accessTrapOfMisc?
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      (.smeZtOp (.msrPstateImm .dit 1))).isSome = false ∧
    (accessTrapOfMisc?
      ({ sys := { currentEl := .el0, pstate := { el := .el0 } } } : MachineState)
      (.smeZtOp (.msrPstateImm .ssbs 1))).isSome = false ∧
    (accessTrapOfMisc?
      ({ sys := { currentEl := .el1, pstate := { el := .el1 } } } : MachineState)
      (.smeZtOp (.msrPstateImm .pan 1))).isSome = false := by
  decide +kernel

abbrev pstateRunSysN : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => pstateRunSysN n m'
      | _ => m

def pstateMsrProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (msrPstate .pan 1))
  let mem := mem.write32 0x2004 (encode (msrPstate .uao 1))
  let mem := mem.write32 0x2008 (encode (msrPstate .dit 1))
  let mem := mem.write32 0x200C (encode (msrPstate .ssbs 1))
  let mem := mem.write32 0x2010 (encode (.mrs (x 0) .pan))
  let mem := mem.write32 0x2014 (encode (.mrs (x 1) .uao))
  let mem := mem.write32 0x2018 (encode (.mrs (x 2) .dit))
  let mem := mem.write32 0x201C (encode (.mrs (x 3) .ssbs))
  let mem := mem.write32 0x2020 (encode (msrPstate .pan 0))
  let mem := mem.write32 0x2024 (encode (msrPstate .uao 0))
  let mem := mem.write32 0x2028 (encode (msrPstate .dit 0))
  let mem := mem.write32 0x202C (encode (msrPstate .ssbs 0))
  mem.write32 0x2030 (encode (.nop))

abbrev pstateMsrStart : MachineState :=
  { cpu := { pc := 0x2000, mem := pstateMsrProgram }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000 } }

abbrev pstateRegProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .pan (x 1)))
  let mem := mem.write32 0x2004 (encode (.msr .uao (x 2)))
  let mem := mem.write32 0x2008 (encode (.msr .dit (x 3)))
  let mem := mem.write32 0x200C (encode (.msr .ssbs (x 4)))
  mem.write32 0x2010 (encode (.nop))

abbrev pstateRegStart (el : ExceptionLevel) : MachineState :=
  { cpu := { pc := 0x2000, mem := pstateRegProgram
             regs := (((RegFile.zero.set (x 1) spsrPanBit).set (x 2) spsrUaoBit).set (x 3) spsrDitBit).set (x 4) spsrSsbsBit }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

abbrev pstateEl0Program : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (msrPstate .dit 1))
  let mem := mem.write32 0x2004 (encode (msrPstate .ssbs 1))
  mem.write32 0x2008 (encode (msrPstate .pan 1))

abbrev pstateEl0Start : MachineState :=
  { cpu := { pc := 0x2000, mem := pstateEl0Program }
    sys := { currentEl := .el0, pstate := { el := .el0, i := false },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000 } }

theorem pstate_msr_immediate_and_register_execution :
    let r1 := pstateRunSysN 1 pstateMsrStart
    let r2 := pstateRunSysN 2 pstateMsrStart
    let r3 := pstateRunSysN 3 pstateMsrStart
    let r4 := pstateRunSysN 4 pstateMsrStart
    let r8 := pstateRunSysN 8 pstateMsrStart
    let r12 := pstateRunSysN 12 pstateMsrStart
    let g4 := pstateRunSysN 4 (pstateRegStart .el1)
    let e2 := pstateRunSysN 2 pstateEl0Start
    let e3 := pstateRunSysN 3 pstateEl0Start
    r1.sys.pstate.pan = true ∧ r1.cpu.pan = true ∧ r1.cpu.pc = 0x2004 ∧
    r2.sys.pstate.uao = true ∧ r2.cpu.uao = true ∧ r2.cpu.pc = 0x2008 ∧
    r3.sys.pstate.dit = true ∧ r3.cpu.dit = true ∧ r3.cpu.pc = 0x200C ∧
    r4.sys.pstate.ssbs = true ∧ r4.cpu.ssbs = true ∧ r4.cpu.pc = 0x2010 ∧
    r8.cpu.getReg (x 0) = spsrPanBit ∧
    r8.cpu.getReg (x 1) = spsrUaoBit ∧
    r8.cpu.getReg (x 2) = spsrDitBit ∧
    r8.cpu.getReg (x 3) = spsrSsbsBit ∧
    r12.sys.pstate.pan = false ∧ r12.cpu.pan = false ∧
    r12.sys.pstate.uao = false ∧ r12.cpu.uao = false ∧
    r12.sys.pstate.dit = false ∧ r12.cpu.dit = false ∧
    r12.sys.pstate.ssbs = false ∧ r12.cpu.ssbs = false ∧
    r12.cpu.pc = 0x2030 ∧
    g4.sys.pstate.pan = true ∧ g4.cpu.pan = true ∧
    g4.sys.pstate.uao = true ∧ g4.cpu.uao = true ∧
    g4.sys.pstate.dit = true ∧ g4.cpu.dit = true ∧
    g4.sys.pstate.ssbs = true ∧ g4.cpu.ssbs = true ∧
    g4.cpu.pc = 0x2010 ∧
    -- EL0 may write DIT/SSBS but PAN traps as undefined to EL1.
    e2.sys.pstate.dit = true ∧ e2.sys.pstate.ssbs = true ∧
    e2.cpu.pc = 0x2008 ∧ e2.sys.currentEl = .el0 ∧
    e3.sys.currentEl = .el1 ∧ e3.cpu.pc = 0x400400 ∧
    e3.sys.esrEl1 = esrForUndefinedInstruction ∧ e3.sys.elrEl1 = 0x2008 ∧
    e3.sys.pstate.dit = true ∧ e3.sys.pstate.ssbs = false ∧
    e3.sys.pstate.uao = false ∧ e3.sys.spsrEl1.dit = true ∧
    e3.sys.spsrEl1.ssbs = true := by
  native_decide

theorem pstate_exception_entry_and_eret :
    let mEntry :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, pan := true, uao := true,
                             dit := true, ssbs := false },
                 sctlrEl1 := sctlrDssbsBit, vbarEl1 := 0x400000 } }
    let e1 := takeException mEntry .synchronous .lowerA64
    let mPreserve :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, pan := false, uao := true,
                             dit := false, ssbs := true },
                 sctlrEl1 := sctlrSpanBit, vbarEl1 := 0x400000 } }
    let e2 := takeException mPreserve .synchronous .lowerA64
    let mPanKeep :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, pan := true, uao := false,
                             dit := false, ssbs := true },
                 sctlrEl1 := sctlrSpanBit ||| sctlrDssbsBit,
                 vbarEl1 := 0x400000 } }
    let e3 := takeException mPanKeep .synchronous .lowerA64
    let mEl2 :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, pan := false, uao := true,
                             dit := true, ssbs := true },
                 hcrEl2 := hcrE2hBit ||| hcrTgeBit,
                 sctlrEl2 := 0, vbarEl2 := 0x800000 } }
    let eEl2 := takeExceptionToEl2 mEl2 .synchronous .lowerA64 0
    let mEl2Span :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, pan := false, uao := true,
                             dit := false, ssbs := false },
                 hcrEl2 := hcrE2hBit ||| hcrTgeBit,
                 sctlrEl2 := sctlrSpanBit ||| sctlrDssbsBit,
                 vbarEl2 := 0x800000 } }
    let eEl2Span := takeExceptionToEl2 mEl2Span .synchronous .lowerA64 0
    let mEl3 :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, pan := true, uao := true,
                             dit := true, ssbs := false },
                 sctlrEl3 := sctlrDssbsBit, vbarEl3 := 0x600000 } }
    let eEl3 := takeExceptionToEl3 mEl3 .synchronous .lowerA64 0
    let mRet :=
      { ({} : MachineState) with
        cpu := { pc := 0x2000 }
        sys := { currentEl := .el1, pstate := { el := .el1, uao := true },
                 vbarEl1 := 0x400000, elrEl1 := 0x3000,
                 spsrEl1 := { el := .el0, pan := true, uao := true,
                              dit := true, ssbs := true } } }
    let r := eret mRet
    -- EL1 entry sets PAN (SPAN=0), clears UAO, loads SSBS=DSSBS, preserves DIT.
    e1.sys.spsrEl1.pan = true ∧ e1.sys.spsrEl1.uao = true ∧
    e1.sys.spsrEl1.dit = true ∧ e1.sys.spsrEl1.ssbs = false ∧
    e1.sys.pstate.pan = true ∧ e1.sys.pstate.uao = false ∧
    e1.sys.pstate.dit = true ∧ e1.sys.pstate.ssbs = true ∧
    e1.sys.pstate.tco = true ∧ e1.sys.pstate.btype = 0 ∧
    e1.sys.pstate.d = true ∧ e1.sys.pstate.a = true ∧
    e1.sys.pstate.i = true ∧ e1.sys.pstate.f = true ∧
    e1.sys.currentEl = .el1 ∧ e1.cpu.pc = 0x400400 ∧
    -- SPAN=1 preserves PAN; DSSBS=0 clears SSBS.
    e2.sys.spsrEl1.pan = false ∧ e2.sys.spsrEl1.uao = true ∧
    e2.sys.spsrEl1.ssbs = true ∧
    e2.sys.pstate.pan = false ∧ e2.sys.pstate.uao = false ∧
    e2.sys.pstate.ssbs = false ∧
    -- SPAN=1 preserves PAN=1; DSSBS=1 sets SSBS.
    e3.sys.pstate.pan = true ∧ e3.sys.pstate.ssbs = true ∧
    e3.sys.spsrEl1.pan = true ∧
    -- VHE host EL2 entry with SPAN=0 sets PAN and clears UAO.
    eEl2.sys.currentEl = .el2 ∧ eEl2.sys.spsrEl2.pan = false ∧
    eEl2.sys.spsrEl2.uao = true ∧ eEl2.sys.spsrEl2.dit = true ∧
    eEl2.sys.pstate.pan = true ∧ eEl2.sys.pstate.uao = false ∧
    eEl2.sys.pstate.dit = true ∧ eEl2.sys.pstate.ssbs = false ∧
    eEl2.cpu.pc = 0x800400 ∧
    -- Host EL2 with SPAN=1/DSSBS=1 preserves PAN=0 and sets SSBS.
    eEl2Span.sys.pstate.pan = false ∧ eEl2Span.sys.pstate.ssbs = true ∧
    eEl2Span.sys.pstate.uao = false ∧
    -- EL3 entry preserves PAN, clears UAO, loads DSSBS, preserves DIT.
    eEl3.sys.currentEl = .el3 ∧ eEl3.sys.security = .secure ∧
    eEl3.sys.spsrEl3.pan = true ∧ eEl3.sys.spsrEl3.uao = true ∧
    eEl3.sys.pstate.pan = true ∧ eEl3.sys.pstate.uao = false ∧
    eEl3.sys.pstate.ssbs = true ∧ eEl3.sys.pstate.dit = true ∧
    -- ERET restores PAN/UAO/DIT/SSBS from SPSR_EL1.
    r.sys.currentEl = .el0 ∧ r.cpu.pc = 0x3000 ∧
    r.sys.pstate.pan = true ∧ r.sys.pstate.uao = true ∧
    r.sys.pstate.dit = true ∧ r.sys.pstate.ssbs = true := by
  decide +kernel

theorem pstate_unpriv_privilege_helper :
    let base (el : ExceptionLevel) (hcr : UInt64) (uao : Bool) : MachineState :=
      { sys := { currentEl := el,
                 pstate := { el := el, uao := uao }, hcrEl2 := hcr } }
    aarch64IsUnprivAccessPriv (base .el0 0 false) = false ∧
    aarch64IsUnprivAccessPriv (base .el0 0 true) = false ∧
    aarch64IsUnprivAccessPriv (base .el1 0 false) = false ∧
    aarch64IsUnprivAccessPriv (base .el1 (hcrNvBit ||| hcrNv1Bit) false) = true ∧
    aarch64IsUnprivAccessPriv (base .el1 (hcrNvBit ||| hcrNv2Bit) false) = false ∧
    aarch64IsUnprivAccessPriv (base .el1
      (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) false) = true ∧
    aarch64IsUnprivAccessPriv (base .el1 0 true) = true ∧
    aarch64IsUnprivAccessPriv (base .el2 (hcrE2hBit ||| hcrTgeBit) false) = false ∧
    aarch64IsUnprivAccessPriv (base .el2 (hcrE2hBit ||| hcrTgeBit) true) = true ∧
    aarch64IsUnprivAccessPriv (base .el2 hcrE2hBit false) = true ∧
    aarch64IsUnprivAccessPriv (base .el2 0 false) = true ∧
    aarch64IsUnprivAccessPriv (base .el3 0 false) = true ∧
    aarch64IsUnprivAccessPriv (base .el3 0 true) = true ∧
    unprivAccessPrivilege (base .el1 0 false) = .user ∧
    unprivAccessPrivilege (base .el1 0 true) = .kernel ∧
    unprivAccessPrivilege (base .el2 (hcrE2hBit ||| hcrTgeBit) false) = .user ∧
    unprivAccessPrivilege (base .el2 (hcrE2hBit ||| hcrTgeBit) true) = .kernel ∧
    unprivAccessPrivilege (base .el0 0 true) = .user ∧
    unprivAccessPrivilege (base .el3 0 false) = .kernel := by
  decide +kernel

theorem pstate_pan_epan_permission_matrix :
    let userPage : UInt64 := 0x8443
    let privPage : UInt64 := 0x8403
    let userRO : UInt64 := 0x84C3
    let noExec : UInt64 := (0x8403 : UInt64) ||| ((1 : UInt64) <<< 54)
    checkPermissionWithPanNv1 userPage .read .kernel false false false = true ∧
    checkPermissionWithPanNv1 userPage .read .kernel false true false = false ∧
    checkPermissionWithPanNv1 userPage .read .kernel false true true = false ∧
    checkPermissionWithPanNv1 userPage .read .user false true false = true ∧
    checkPermissionWithPanNv1 userPage .write .kernel false false false = true ∧
    checkPermissionWithPanNv1 userPage .write .kernel false true false = false ∧
    checkPermissionWithPanNv1 userPage .execute .kernel false true false = true ∧
    checkPermissionWithPanNv1 privPage .read .kernel false true false = true ∧
    checkPermissionWithPanNv1 privPage .write .kernel false true false = true ∧
    checkPermissionWithPanNv1 privPage .read .user false true false = false ∧
    checkPermissionWithPanNv1 userRO .read .kernel false true false = false ∧
    checkPermissionWithPanNv1 userRO .read .user false true false = true ∧
    checkPermissionWithPanNv1 userRO .write .user false true false = false ∧
    checkPermissionWithPanNv1 privPage .read .kernel false true true = false ∧
    checkPermissionWithPanNv1 privPage .read .kernel false false true = true ∧
    checkPermissionWithPanNv1 noExec .read .kernel false true false = true ∧
    checkPermissionWithPanNv1 noExec .read .kernel false true true = true ∧
    -- NV1 permission decode ignores EL0 permissions, so PAN does not block.
    checkPermissionWithPanNv1 userPage .read .kernel true true false = true ∧
    -- Effective PAN gates by EL/regime and NV1.
    let panSys (el : ExceptionLevel) (hcr : UInt64) (pan : Bool) : MachineState :=
      { sys := { currentEl := el, pstate := { el := el, pan := pan },
                 hcrEl2 := hcr } }
    dataPanEnabled (panSys .el1 0 true) = true ∧
    dataPanEnabled (panSys .el1 0 false) = false ∧
    dataPanEnabled (panSys .el1 (hcrNvBit ||| hcrNv1Bit) true) = false ∧
    dataPanEnabled (panSys .el1 hcrNvBit true) = true ∧
    dataPanEnabled (panSys .el2 hcrE2hBit true) = true ∧
    dataPanEnabled (panSys .el2 (hcrE2hBit ||| hcrTgeBit) true) = true ∧
    dataPanEnabled (panSys .el2 0 true) = false ∧
    dataPanEnabled (panSys .el3 0 true) = false ∧
    dataPanEnabled (panSys .el0 0 true) = false ∧
    dataEpanEnabled (panSys .el1 0 true) = false ∧
    dataEpanEnabled
      ({ sys := { currentEl := .el1, pstate := { el := .el1, pan := true },
                  sctlrEl1 := sctlrEpanBit } } : MachineState) = true ∧
    dataEpanEnabled
      ({ sys := { currentEl := .el1, pstate := { el := .el1, pan := false },
                  sctlrEl1 := sctlrEpanBit } } : MachineState) = false := by
  decide +kernel

def pstateMmuMem (leaf : UInt64) (instr : UInt32) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x8000 0x1122334455667788
  let mem := mem.write32 0x400000 instr
  mem.write32 0x400004 (encode .nop)

abbrev pstateMmuState (leaf : UInt64) (instr : UInt32)
    (pan uao : Bool) (sctlr1 : UInt64 := 1) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
             mem := pstateMmuMem leaf instr,
             regs := ((RegFile.zero.set (x 1) 0x1000).set (x 2) 0).set (x 3) 0xCAFEBABEDEADBEEF }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true,
                         pan := pan, uao := uao },
             vbarEl1 := 0x500000, sctlrEl1 := sctlr1, ttbr0El1 := 0x1000 } }

abbrev pstateMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def pstateLeafUser : UInt64 := 0x8443
def pstateLeafPriv : UInt64 := 0x8403
def pstateLeafUserRO : UInt64 := 0x84C3
def pstateLeafNoExec : UInt64 := (0x8403 : UInt64) ||| ((1 : UInt64) <<< 54)

theorem pstate_pan_mmu_execution :
    let wLdr := encode (.ldr64 (x 2) (x 1) 0)
    let wStr := encode (.str64 (x 3) (x 1) 0)
    let rUser := pstateMmuStep (pstateMmuState pstateLeafUser wLdr false false)
    let rUserPan := pstateMmuStep (pstateMmuState pstateLeafUser wLdr true false)
    let rPrivPan := pstateMmuStep (pstateMmuState pstateLeafPriv wLdr true false)
    let rNoExecNoEpan :=
      pstateMmuStep (pstateMmuState pstateLeafNoExec wLdr true false 1)
    let rNoExecEpan :=
      pstateMmuStep (pstateMmuState pstateLeafNoExec wLdr true false
        (1 ||| sctlrEpanBit))
    let rExecDisabledEpan :=
      pstateMmuStep (pstateMmuState pstateLeafPriv wLdr true false
        (1 ||| sctlrEpanBit))
    let rStorePan :=
      pstateMmuStep (pstateMmuState pstateLeafUser wStr true false)
    let rTlbPan := pstateMmuStep
      { (pstateMmuState pstateLeafPriv wLdr true false) with
        tlb := ({} : TlbState).insert 0x1000 0x8000 0x443 }
    let rTlbNoPan := pstateMmuStep
      { (pstateMmuState pstateLeafPriv wLdr false false) with
        tlb := ({} : TlbState).insert 0x1000 0x8000 0x443 }
    rUser.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rUser.cpu.pc = 0x400004 ∧ rUser.tlb.entries.length = 1 ∧
    rUserPan.cpu.pc = 0x500200 ∧ rUserPan.sys.farEl1 = 0x1000 ∧
    rUserPan.sys.elrEl1 = 0x400000 ∧ rUserPan.sys.esrEl1 = 0x9000000F ∧
    rUserPan.cpu.getReg (x 2) = 0 ∧ rUserPan.sys.spsrEl1.pan = true ∧
    rPrivPan.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rPrivPan.cpu.pc = 0x400004 ∧
    rNoExecNoEpan.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rNoExecEpan.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rNoExecEpan.cpu.pc = 0x400004 ∧
    rExecDisabledEpan.cpu.pc = 0x500200 ∧
    rExecDisabledEpan.sys.esrEl1 = 0x9000000F ∧
    rExecDisabledEpan.cpu.getReg (x 2) = 0 ∧
    rStorePan.cpu.pc = 0x500200 ∧
    rStorePan.cpu.mem.read64 0x8000 = 0x1122334455667788 ∧
    rTlbPan.cpu.pc = 0x500200 ∧ rTlbPan.sys.esrEl1 = 0x9000000F ∧
    rTlbPan.cpu.getReg (x 2) = 0 ∧
    rTlbNoPan.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rTlbNoPan.cpu.pc = 0x400004 := by
  native_decide

theorem pstate_uao_ldtr_sttr_execution :
    let wLdtr := encode (unprivInstr true 64 false true (x 2) (x 1))
    let wSttr := encode (unprivInstr false 64 false true (x 3) (x 1))
    let wLdtrsbW := encode (unprivInstr true 8 true false (x 2) (x 1))
    let wLdtrsbX := encode (unprivInstr true 8 true true (x 2) (x 1))
    let wSttrb := encode (unprivInstr false 8 false false (x 3) (x 1))
    let rLdtrUser := pstateMmuStep
      (pstateMmuState pstateLeafUser wLdtr true false)
    let rLdtrUaoPan0 := pstateMmuStep
      (pstateMmuState pstateLeafUser wLdtr false true)
    let rLdtrUaoPan1 := pstateMmuStep
      (pstateMmuState pstateLeafUser wLdtr true true)
    let rLdtrPriv := pstateMmuStep
      (pstateMmuState pstateLeafPriv wLdtr false false)
    let rLdtrUaoPriv := pstateMmuStep
      (pstateMmuState pstateLeafPriv wLdtr false true)
    let rSttrUser := pstateMmuStep
      (pstateMmuState pstateLeafUser wSttr false false)
    let rSttrUaoPan := pstateMmuStep
      (pstateMmuState pstateLeafUser wSttr true true)
    let rLdtrsbW := pstateMmuStep
      (pstateMmuState pstateLeafUser wLdtrsbW false false)
    let rLdtrsbX := pstateMmuStep
      (pstateMmuState pstateLeafUser wLdtrsbX false false)
    let rSttrb := pstateMmuStep
      (pstateMmuState pstateLeafUser wSttrb false false)
    -- UAO=0: privileged LDTR uses EL0 permissions, not blocked by PAN.
    rLdtrUser.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rLdtrUser.cpu.pc = 0x400004 ∧
    -- UAO=1: LDTR behaves as privileged LDR; PAN blocks user pages.
    rLdtrUaoPan0.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rLdtrUaoPan0.cpu.pc = 0x400004 ∧
    rLdtrUaoPan1.cpu.pc = 0x500200 ∧
    rLdtrUaoPan1.sys.esrEl1 = 0x9000000F ∧
    rLdtrUaoPan1.cpu.getReg (x 2) = 0 ∧
    -- UAO=0 uses unprivileged permission: private page faults.
    rLdtrPriv.cpu.pc = 0x500200 ∧
    rLdtrPriv.sys.esrEl1 = 0x9000000F ∧
    rLdtrPriv.cpu.getReg (x 2) = 0 ∧
    rLdtrUaoPriv.cpu.getReg (x 2) = 0x1122334455667788 ∧
    rLdtrUaoPriv.cpu.pc = 0x400004 ∧
    -- STTR obeys UAO/PAN and writes through the translation.
    rSttrUser.cpu.pc = 0x400004 ∧
    rSttrUser.cpu.mem.read64 0x8000 = 0xCAFEBABEDEADBEEF ∧
    rSttrUaoPan.cpu.pc = 0x500200 ∧
    rSttrUaoPan.sys.esrEl1 = 0x9000000F ∧
    rSttrUaoPan.cpu.mem.read64 0x8000 = 0x1122334455667788 ∧
    -- Signed/byte unprivileged loads.
    rLdtrsbW.cpu.getReg (x 2) = 0xFFFFFF88 ∧
    rLdtrsbX.cpu.getReg (x 2) = 0xFFFFFFFFFFFFFF88 ∧
    rSttrb.cpu.pc = 0x400004 ∧
    (rSttrb.cpu.mem.read8 0x8000).toUInt64 = 0xEF := by
  native_decide

abbrev pstatePureStep (s : State) : State :=
  match step s with
  | .running s' => s'
  | _ => {}

theorem pstate_unpriv_pure_fallback :
    let base : State :=
      { regs := (((RegFile.zero.set (x 1) 0x8000).set (x 2) 0).set (x 4) 0xAB),
        mem := (Memory.zero.write8 0x8001 0x80).write8 0x8002 0x34
          |>.write8 0x8003 0x12 }
    let sLd := pstatePureStep
      { base with
        pc := 0x2000,
        mem := base.mem.write32 0x2000
          (encode (unprivInstr true 8 true false (x 2) (x 1) 1)) }
    let sLdh := pstatePureStep
      { base with
        pc := 0x2004,
        mem := base.mem.write32 0x2004
          (encode (unprivInstr true 16 false false (x 3) (x 1) 2)) }
    let sSt := pstatePureStep
      { base with
        pc := 0x2008,
        mem := base.mem.write32 0x2008
          (encode (unprivInstr false 8 false false (x 4) (x 1) 4)) }
    sLd.getReg (x 2) = 0xFFFFFF80 ∧
    sLd.pc = 0x2004 ∧
    sLdh.getReg (x 3) = 0x1234 ∧
    sLdh.pc = 0x2008 ∧
    sSt.pc = 0x200C ∧
    (sSt.mem.read8 0x8004).toUInt64 = 0xAB ∧
    (sSt.mem.read8 0x8001).toUInt64 = 0x80 := by
  native_decide
