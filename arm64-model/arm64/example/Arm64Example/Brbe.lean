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
    Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 = 0x0010000100000006 ∧
    ((Chip.neoverseN2.idExtRegs.idAa64Dfr0El1 >>> 52) &&& 0xF) = 1 ∧
    ((Chip.cortexA53.idExtRegs.idAa64Dfr0El1 >>> 52) &&& 0xF) = 0 ∧
    Chip.neoverseN2.hasFeature .brbe ∧
    !Chip.cortexA53.hasFeature .brbe ∧
    Chip.neoverseN2.readSysReg? .idAa64Dfr0El1 =
      some 0x0010000100000006 ∧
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

/-! FEAT_BRBE record/injection registers and BRB INJ / BRB IALL semantics. -/

theorem brbe_record_and_inj_encodings :
    SysRegId.code (.brbInj .inf) = 0xD5319100 ∧
    SysRegId.code (.brbInj .src) = 0xD5319120 ∧
    SysRegId.code (.brbInj .tgt) = 0xD5319140 ∧
    SysRegId.code (.brbRec .inf 0) = 0xD5318000 ∧
    SysRegId.code (.brbRec .inf 15) = 0xD5318F00 ∧
    SysRegId.code (.brbRec .inf 16) = 0xD5318080 ∧
    SysRegId.code (.brbRec .src 17) = 0xD53181A0 ∧
    SysRegId.code (.brbRec .tgt 31) = 0xD5318FC0 ∧
    encode (.mrs (x 0) (.brbInj .inf)) = 0xD5319100 ∧
    encode (.msr (.brbRec .tgt 31) (x 1)) = 0xD5118FC1 ∧
    decode? 0xD5319100 = some (.mrs (x 0) (.brbInj .inf)) ∧
    decode? 0xD5319120 = some (.mrs (x 0) (.brbInj .src)) ∧
    decode? 0xD5319140 = some (.mrs (x 0) (.brbInj .tgt)) ∧
    decode? 0xD5318000 = some (.mrs (x 0) (.brbRec .inf 0)) ∧
    decode? 0xD53181A0 = some (.mrs (x 0) (.brbRec .src 17)) ∧
    decode? 0xD5318FC0 = some (.mrs (x 0) (.brbRec .tgt 31)) ∧
    decode? (encode (.msr (.brbRec .tgt 31) (x 1))) =
      some (.msr (.brbRec .tgt 31) (x 1)) ∧
    encode (.vFp (.misc (.barrierOp .brb 4))) = 0xD509729F ∧
    encode (.vFp (.misc (.barrierOp .brb 5))) = 0xD50972BF ∧
    decode? 0xD509729F = some (.vFp (.misc (.barrierOp .brb 4))) ∧
    decode? 0xD50972BF = some (.vFp (.misc (.barrierOp .brb 5))) := by
  decide +kernel

theorem brbe_injection_fields_and_visibility :
    let m0 : MachineState := {}
    let all := writeSysReg m0 (.brbInj .inf) 0xFFFFFFFFFFFFFFFF
    let v2 := writeSysReg m0 (.brbInj .inf) 0x0000000000000202
    let v1 := writeSysReg m0 (.brbInj .inf) 0x0000000000000241
    let s1 := writeSysReg v1 (.brbInj .src) 0x1111111111111111
    let t1 := writeSysReg v1 (.brbInj .tgt) 0x2222222222222222
    let s2 := writeSysReg v2 (.brbInj .src) 0x3333333333333333
    let t2 := writeSysReg v2 (.brbInj .tgt) 0x4444444444444444
    let v3 := writeSysReg m0 (.brbInj .inf) 0x0000000000000343
    let t3a := writeSysReg v3 (.brbInj .src) 0xAAAAAAAAAAAAAAAA
    let t3 := writeSysReg t3a (.brbInj .tgt) 0xBBBBBBBBBBBBBBBB
    readSysReg all (.brbInj .inf) = 0x0000400000003FC3 ∧
    readSysReg v2 (.brbInj .inf) = 0x202 ∧
    readSysReg v1 (.brbInj .inf) = 0x241 ∧
    readSysReg s1 (.brbInj .src) = 0 ∧
    readSysReg t1 (.brbInj .tgt) = 0x2222222222222222 ∧
    readSysReg s2 (.brbInj .src) = 0x3333333333333333 ∧
    readSysReg t2 (.brbInj .tgt) = 0 ∧
    readSysReg t3a (.brbInj .src) = 0xAAAAAAAAAAAAAAAA ∧
    readSysReg t3 (.brbInj .tgt) = 0xBBBBBBBBBBBBBBBB ∧
    brbInfCanonical 0x0000400000003FE0 = 0 := by
  native_decide

def brbInjProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr (.brbInj .inf) (x 1)))
  let m := m.write32 0x2004 (encode (.msr (.brbInj .src) (x 2)))
  let m := m.write32 0x2008 (encode (.msr (.brbInj .tgt) (x 3)))
  let m := m.write32 0x200C (encode (.vFp (.misc (.barrierOp .brb 5))))
  let m := m.write32 0x2010 (encode (.msr (.brbInj .inf) (x 11)))
  let m := m.write32 0x2014 (encode (.msr (.brbInj .src) (x 12)))
  let m := m.write32 0x2018 (encode (.msr (.brbInj .tgt) (x 13)))
  let m := m.write32 0x201C (encode (.vFp (.misc (.barrierOp .brb 5))))
  let m := m.write32 0x2020 (encode (.mrs (x 4) (.brbRec .inf 0)))
  let m := m.write32 0x2024 (encode (.mrs (x 5) (.brbRec .src 0)))
  let m := m.write32 0x2028 (encode (.mrs (x 6) (.brbRec .tgt 0)))
  let m := m.write32 0x202C (encode (.mrs (x 7) (.brbRec .inf 1)))
  let m := m.write32 0x2030 (encode (.mrs (x 8) (.brbRec .src 1)))
  let m := m.write32 0x2034 (encode (.mrs (x 9) (.brbRec .tgt 1)))
  let m := m.write32 0x2038 (encode (.vFp (.misc (.barrierOp .brb 4))))
  let m := m.write32 0x203C (encode (.mrs (x 10) (.brbRec .inf 0)))
  let m := m.write32 0x2040 (encode (.mrs (x 14) (.brbRec .src 1)))
  m.write32 0x2044 (encode .nop)

def brbInjState : MachineState :=
  { cpu := { pc := 0x2000, mem := brbInjProgram,
             regs :=
               RegFile.set
                 (RegFile.set
                   (RegFile.set
                     (RegFile.set
                       (RegFile.set
                         (RegFile.set RegFile.zero (x 1) 0x243)
                         (x 2) 0x1111111111111111)
                       (x 3) 0x2222222222222222)
                     (x 11) 0x543)
                   (x 12) 0x3333333333333333)
                 (x 13) 0x4444444444444444 },
    sys := { currentEl := .el1, pstate := { el := .el1 },
             mdcrEl3 := (3 : UInt64) <<< 32 } }

def brbInjSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => brbInjSteps n m'
      | _ => m

theorem brbe_inj_iall_record_buffer :
    let r := brbInjSteps 18 brbInjState
    r.cpu.pc = 0x2048 ∧
    r.cpu.getReg (x 4) = 0x543 ∧
    r.cpu.getReg (x 5) = 0x3333333333333333 ∧
    r.cpu.getReg (x 6) = 0x4444444444444444 ∧
    r.cpu.getReg (x 7) = 0x243 ∧
    r.cpu.getReg (x 8) = 0x1111111111111111 ∧
    r.cpu.getReg (x 9) = 0x2222222222222222 ∧
    r.cpu.getReg (x 10) = 0 ∧
    r.cpu.getReg (x 14) = 0 ∧
    r.sys.fgt2.brbe.infInject = 0 ∧
    r.sys.fgt2.brbe.inf.getD 0 0 = 0 ∧
    r.sys.fgt2.brbe.src.getD 1 0 = 0 ∧
    r.sys.fgt2.brbe.tgt.getD 1 0 = 0 := by
  native_decide

def brbBranchState (instr : Instr) (fcr : UInt64 := 0x7E0000) : MachineState :=
  let mem := (Memory.zero.write32 0x2000 (encode instr)).write32 0x2008 (encode .nop)
  let m0 : MachineState :=
    { cpu := { pc := 0x2000, mem := mem }
      sys := { currentEl := .el1, pstate := { el := .el1 },
               mdcrEl3 := (3 : UInt64) <<< 32 } }
  let m1 := writeSysReg m0 .brbcrEl1 2
  writeSysReg m1 .brbfcrEl1 fcr

def brbBranchStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => m

theorem brbe_branch_recording_and_filter :
    let blRec := brbBranchStep (brbBranchState (.bl 2))
    let dirRec := brbBranchStep (brbBranchState (.b 2) 0x20000)
    let filtered := brbBranchStep (brbBranchState (.b 2) 0)
    let pausedState := writeSysReg (brbBranchState (.b 2) 0x20000) .brbfcrEl1 0x80
    let paused := brbBranchStep pausedState
    blRec.cpu.pc = 0x2008 ∧
    readSysReg blRec (.brbRec .inf 0) = 0x0000400000000243 ∧
    readSysReg blRec (.brbRec .src 0) = 0x2000 ∧
    readSysReg blRec (.brbRec .tgt 0) = 0x2008 ∧
    dirRec.cpu.pc = 0x2008 ∧
    readSysReg dirRec (.brbRec .inf 0) = 0x0000400000000043 ∧
    readSysReg dirRec (.brbRec .src 0) = 0x2000 ∧
    readSysReg dirRec (.brbRec .tgt 0) = 0x2008 ∧
    filtered.cpu.pc = 0x2008 ∧
    readSysReg filtered (.brbRec .inf 0) = 0 ∧
    paused.cpu.pc = 0x2008 ∧
    readSysReg paused (.brbRec .inf 0) = 0 := by
  native_decide

theorem brbe_record_traps_and_instructions :
    let undefWriteRec := brbStep
      (brbState .el1 (.msr (.brbRec .inf 0) (x 1)) ((3 : UInt64) <<< 32))
    let undefEl0Inj := brbStep
      (brbState .el0 (.mrs (x 1) (.brbInj .inf)) ((3 : UInt64) <<< 32))
    let allow := (3 : UInt64) <<< 32
    let sbrbeInjTrap := brbStep
      (brbState .el1 (.mrs (x 1) (.brbInj .src)))
    let fgtInjTrap := brbStep
      (brbState .el1 (.mrs (x 1) (.brbInj .src)) allow 0 0 true)
    let fgtInjAllow := brbStep
      (brbState .el1 (.mrs (x 1) (.brbInj .src)) allow
        ((1 : UInt64) <<< 61) 0 true)
    let fgtRecTrap := brbStep
      (brbState .el1 (.mrs (x 1) (.brbRec .tgt 7)) allow 0 0 true)
    let fgtRecAllow := brbStep
      (brbState .el1 (.mrs (x 1) (.brbRec .tgt 7)) allow
        ((1 : UInt64) <<< 61) 0 true)
    let iall := encode (.vFp (.misc (.barrierOp .brb 4)))
    let inj := encode (.vFp (.misc (.barrierOp .brb 5)))
    -- Use hand-built states so HFGITR_EL2 can be set for instruction traps.
    let mk (el : ExceptionLevel) (instr : Instr) (mdcr3 : UInt64 := 0)
        (fgt : Bool := false) (hfgitr : UInt64 := 0) (hdfgrtr : UInt64 := 0)
        (hdfgwtr : UInt64 := 0) : MachineState :=
      { cpu := { pc := 0x2000, mem := brbProgram instr }
        sys := { currentEl := el, pstate := { el := el },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 vbarEl3 := 0x600000, mdcrEl3 := mdcr3,
                 scrEl3 := if fgt then scrFgtenBit else 0,
                 hfgitrEl2 := hfgitr,
                 hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr } }
    let iallTrapFgt := brbStep
      (mk .el1 (.vFp (.misc (.barrierOp .brb 4))) 0 true 0)
    let iallAllowFgt := brbStep
      (mk .el1 (.vFp (.misc (.barrierOp .brb 4))) allow true
        ((1 : UInt64) <<< 56))
    let injTrapFgt := brbStep
      (mk .el1 (.vFp (.misc (.barrierOp .brb 5))) allow true
        ((1 : UInt64) <<< 56))
    let injAllowFgt := brbStep
      (mk .el1 (.vFp (.misc (.barrierOp .brb 5))) allow true
        (((1 : UInt64) <<< 56) ||| ((1 : UInt64) <<< 55)))
    let iallTrapSbrbe := brbStep
      (mk .el1 (.vFp (.misc (.barrierOp .brb 4))) 0 false
        ((1 : UInt64) <<< 56))
    let undefEl0Iall := brbStep
      (mk .el0 (.vFp (.misc (.barrierOp .brb 4))) allow true
        ((1 : UInt64) <<< 56))
    undefWriteRec.sys.currentEl = .el1 ∧
    undefWriteRec.sys.esrEl1 = esrForUndefinedInstruction ∧
    undefEl0Inj.sys.currentEl = .el1 ∧
    undefEl0Inj.sys.esrEl1 = esrForUndefinedInstruction ∧
    sbrbeInjTrap.sys.currentEl = .el3 ∧
    sbrbeInjTrap.sys.esrEl3 = esrForSysRegTrap (.brbInj .src) false (x 1) ∧
    fgtInjTrap.sys.currentEl = .el2 ∧
    fgtInjTrap.sys.esrEl2 = esrForSysRegTrap (.brbInj .src) false (x 1) ∧
    fgtInjAllow.sys.currentEl = .el1 ∧
    fgtRecTrap.sys.currentEl = .el2 ∧
    fgtRecTrap.sys.esrEl2 = esrForSysRegTrap (.brbRec .tgt 7) false (x 1) ∧
    fgtRecAllow.sys.currentEl = .el1 ∧
    iallTrapFgt.sys.currentEl = .el2 ∧
    iallTrapFgt.sys.esrEl2 = esrForSysInstrTrapWord iall ∧
    iallAllowFgt.sys.currentEl = .el1 ∧
    injTrapFgt.sys.currentEl = .el2 ∧
    injTrapFgt.sys.esrEl2 = esrForSysInstrTrapWord inj ∧
    injAllowFgt.sys.currentEl = .el1 ∧
    iallTrapSbrbe.sys.currentEl = .el3 ∧
    iallTrapSbrbe.sys.esrEl3 = esrForSysInstrTrapWord iall ∧
    undefEl0Iall.sys.currentEl = .el1 ∧
    undefEl0Iall.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide
