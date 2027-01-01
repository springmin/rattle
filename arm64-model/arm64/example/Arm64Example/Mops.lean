-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-! FEAT_MOPS memory copy and set instructions:
    CPYFP/CPYFM/CPYFE, CPYP/CPYM/CPYE, SETP/SETM/SETE and
    SETGP/SETGM/SETGE with Option A stage semantics, register updates,
    NZCV option signalling, MTE tag setting for SETG*, MOPS enable
    checks (SCTLR_ELx.MSCEn/HCRX_EL2.MSCEn/MCE2) and EC=0x27
    mismatched-parameter exceptions. -/

def mopsInstr (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (rd rs rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mops kind stage options rd rs rn)))

def mopsEncodingSamples : List (Instr × UInt32) :=
  [ (mopsInstr .cpyf .prologue 0 (x 0) (x 1) (x 2), 0x19010440)
  , (mopsInstr .cpyf .main 0 (x 0) (x 1) (x 2), 0x19410440)
  , (mopsInstr .cpyf .epilogue 0 (x 0) (x 1) (x 2), 0x19810440)
  , (mopsInstr .cpy .prologue 0 (x 0) (x 1) (x 2), 0x1D010440)
  , (mopsInstr .cpy .main 0 (x 0) (x 1) (x 2), 0x1D410440)
  , (mopsInstr .cpy .epilogue 0 (x 0) (x 1) (x 2), 0x1D810440)
  , (mopsInstr .set .prologue 0 (x 0) (x 2) (x 1), 0x19C20420)
  , (mopsInstr .set .main 0 (x 0) (x 2) (x 1), 0x19C24420)
  , (mopsInstr .set .epilogue 0 (x 0) (x 2) (x 1), 0x19C28420)
  , (mopsInstr .setg .prologue 0 (x 0) (x 2) (x 1), 0x1DC20420)
  , (mopsInstr .setg .main 0 (x 0) (x 2) (x 1), 0x1DC24420)
  , (mopsInstr .setg .epilogue 0 (x 0) (x 2) (x 1), 0x1DC28420)
  , (mopsInstr .cpyf .prologue 0x8 (x 0) (x 1) (x 2), 0x19018440)
  , (mopsInstr .cpyf .prologue 0x4 (x 0) (x 1) (x 2), 0x19014440)
  , (mopsInstr .cpyf .prologue 0x1 (x 0) (x 1) (x 2), 0x19011440)
  , (mopsInstr .cpyf .prologue 0x3 (x 0) (x 1) (x 2), 0x19013440)
  , (mopsInstr .cpyf .prologue 0xC (x 0) (x 1) (x 2), 0x1901C440)
  , (mopsInstr .set .prologue 2 (x 0) (x 2) (x 1), 0x19C22420)
  , (mopsInstr .set .prologue 1 (x 0) (x 2) (x 1), 0x19C21420)
  , (mopsInstr .set .prologue 3 (x 0) (x 2) (x 1), 0x19C23420)
  ]

theorem mops_encodings :
    mopsEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0xFB200C01 = none := by
  decide +kernel

def mopsFillMem (base : UInt64) (n : Nat) (mem : Memory) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | k + 1, m => go k (m.write8 (base + UInt64.ofNat k)
        (UInt8.ofNat ((k + 3) % 256)))
  go n mem

def mopsReadBytes (mem : Memory) (base : UInt64) (n : Nat) : List Nat :=
  let rec go (mem : Memory) : Nat → List Nat
    | 0 => []
    | k + 1 => go mem k ++ [(mem.read8 (base + UInt64.ofNat k)).toNat]
  go mem n

def mopsWriteInstrs (mem : Memory) (base : UInt64) (ws : List UInt32) :
    Memory :=
  let rec go : UInt64 → List UInt32 → Memory → Memory
    | _, [], m => m
    | addr, w :: rest, m => go (addr + 4) rest (m.write32 addr w)
  go base ws mem

def mopsRunN : Nat → State → State
  | 0, s => s
  | n + 1, s =>
      match step s with
      | .running s' => mopsRunN n s'
      | _ => s

abbrev mopsCpyfProg : State :=
  { pc := 0x2000
    mem := mopsWriteInstrs (mopsFillMem 0x3000 100 Memory.zero) 0x2000
      [ encode (mopsInstr .cpyf .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .epilogue 0 (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) 0x5000).set (x 1) 0x3000).set (x 2) 100 }

abbrev mopsOverlapProg : State :=
  { pc := 0x2000
    mem := mopsWriteInstrs (mopsFillMem 0x4000 100 Memory.zero) 0x2000
      [ encode (mopsInstr .cpy .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .epilogue 0 (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) 0x4004).set (x 1) 0x4000).set (x 2) 16 }

theorem mops_copy_semantics :
    let s3 := mopsRunN 3 mopsCpyfProg
    let s1 := mopsRunN 1 mopsCpyfProg
    let s2 := mopsRunN 2 mopsCpyfProg
    let o1 := mopsRunN 1 mopsOverlapProg
    let o3 := mopsRunN 3 mopsOverlapProg
    s1.getReg (x 0) = 0x5064 ∧
    s1.getReg (x 1) = 0x3064 ∧
    s1.getReg (x 2) = (0 : UInt64) - 36 ∧
    s1.flags.n = false ∧ s1.flags.z = false ∧
    s1.flags.c = false ∧ s1.flags.v = false ∧
    s2.getReg (x 2) = (0 : UInt64) - 36 ∧
    s3.getReg (x 2) = 0 ∧
    s3.getReg (x 0) = 0x5064 ∧
    s3.getReg (x 1) = 0x3064 ∧
    mopsReadBytes s3.mem 0x5000 100 = mopsReadBytes s3.mem 0x3000 100 ∧
    o1.getReg (x 0) = 0x4004 ∧
    o1.getReg (x 1) = 0x4000 ∧
    o1.getReg (x 2) = 0 ∧
    o1.flags.c = false ∧
    o3.getReg (x 2) = 0 ∧
    mopsReadBytes o3.mem 0x4004 16 = [3, 4, 5, 6, 7, 8, 9, 10, 11,
      12, 13, 14, 15, 16, 17, 18] := by
  native_decide

abbrev mopsSetProg (kind : MopsKind) (dst size : UInt64) : State :=
  { pc := 0x2000
    mem := mopsWriteInstrs Memory.zero 0x2000
      [ encode (mopsInstr kind .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr kind .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr kind .epilogue 0 (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) dst).set (x 1) 0x5A).set (x 2) size }

def mopsTaggedDst : UInt64 := 0x0A00000000006000

theorem mops_set_and_setg_semantics :
    let s := mopsRunN 3 (mopsSetProg .set 0x6000 100)
    let s1 := mopsRunN 1 (mopsSetProg .set 0x6000 100)
    let g := mopsRunN 3 (mopsSetProg .setg mopsTaggedDst 96)
    s1.getReg (x 0) = 0x6064 ∧
    s1.getReg (x 1) = 0x5A ∧
    s1.getReg (x 2) = (0 : UInt64) - 36 ∧
    s1.flags.c = false ∧
    s.getReg (x 0) = 0x6064 ∧
    s.getReg (x 1) = 0x5A ∧
    s.getReg (x 2) = 0 ∧
    mopsReadBytes s.mem 0x6000 100 = List.replicate 100 90 ∧
    g.getReg (x 0) = mopsTaggedDst + 96 ∧
    g.getReg (x 2) = 0 ∧
    -- SETG sets allocation tags from the logical address tag (bits [59:56]).
    g.getMteTag mopsTaggedDst = 10 ∧
    g.getMteTag (mopsTaggedDst + 80) = 10 ∧
    g.getMteTag (mopsTaggedDst + 96) = 0 ∧
    g.mem.read8 mopsTaggedDst = 90 ∧
    g.mem.read8 (mopsTaggedDst + 96) = 0 ∧
    mopsReadBytes g.mem mopsTaggedDst 96 = List.replicate 96 90 := by
  native_decide

abbrev mopsCtrl (el : ExceptionLevel) (scr hcrx s1 s2 : UInt64) :
    MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             scrEl3 := scr, hcrxEl2 := hcrx,
             sctlrEl1 := s1, sctlrEl2 := s2 } }

theorem mops_enable_checks_and_traps :
    let scrH := scrHxenBit
    let hx := hcrxMscenBit ||| hcrxMce2Bit
    mopsEnabledAt (mopsCtrl .el1 scrH hx 0 0) = true ∧
    mopsEnabledAt (mopsCtrl .el1 scrH 0 0 0) = false ∧
    mopsEnabledAt (mopsCtrl .el1 0 hx 0 0) = false ∧
    mopsEnabledAt (mopsCtrl .el0 scrH hx sctlrMscenBit 0) = true ∧
    mopsEnabledAt (mopsCtrl .el0 scrH hx 0 0) = false ∧
    mopsEnabledAt
      { sys := { currentEl := .el0, pstate := { el := .el0, i := true },
                 hcrEl2 := hcrE2hBit ||| hcrTgeBit,
                 sctlrEl2 := sctlrMscenBit } } = true ∧
    mopsEnabledAt
      { sys := { currentEl := .el0, pstate := { el := .el0, i := true },
                 hcrEl2 := hcrE2hBit ||| hcrTgeBit } } = false ∧
    mopsEnabledAt (mopsCtrl .el2 0 0 0 0) = true ∧
    mopsEnabledAt (mopsCtrl .el3 0 0 0 0) = true ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrxEl2 hx) .hcrxEl2 =
      hx ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1 sctlrMscenBit)
      .sctlrEl1 = sctlrMscenBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl2 sctlrMscenBit)
      .sctlrEl2 = sctlrMscenBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl3 sctlrMscenBit)
      .sctlrEl3 = sctlrMscenBit := by
  decide +kernel

abbrev mopsSysBase (mode : UInt32) (rd rs rn : Reg) (x0v x1v x2v : UInt64)
    (flags : Flags) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (mopsInstr .set .main mode rd rs rn))
             regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set
               (x 2) x2v
             flags := flags }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000,
             scrEl3 := scrHxenBit, hcrxEl2 := hcrxMscenBit,
             sctlrEl1 := sctlrMscenBit } }

abbrev mopsSysSet (rd rs rn : Reg) (x0v x1v x2v : UInt64)
    (flags : Flags) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (mopsInstr .set .main 0 rd rs rn))
             regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set
               (x 2) x2v
             flags := flags }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000,
             scrEl3 := scrHxenBit, hcrxEl2 := hcrxMscenBit,
             sctlrEl1 := sctlrMscenBit } }

abbrev mopsSysCpyf (options : UInt32) (rd rs rn : Reg)
    (x0v x1v x2v : UInt64) (flags : Flags) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (mopsInstr .cpyf .main options rd rs rn))
             regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set
               (x 2) x2v
             flags := flags }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000,
             scrEl3 := scrHxenBit, hcrxEl2 := hcrxMscenBit,
             sctlrEl1 := sctlrMscenBit } }

theorem mops_system_traps_and_mismatch :
    let mDisabled := { mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11
      ((0 : UInt64) - 4) {} with
      sys := { (mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11
        ((0 : UInt64) - 4) {}).sys with hcrxEl2 := 0 } }
    let mInvalid := mopsSysSet (x 0) (x 0) (x 2) 0x7004 0x11 4 {}
    let rDisabled : MachineState :=
      match stepSystemWithSysRegs mDisabled with
      | .running m => m | _ => {}
    let rInvalid : MachineState :=
      match stepSystemWithSysRegs mInvalid with
      | .running m => m | _ => {}
    let rWrongSet : MachineState :=
      match stepSystemWithSysRegs
        (mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11 ((0 : UInt64) - 4)
          { c := true }) with
      | .running m => m | _ => {}
    let rWrongCpy : MachineState :=
      match stepSystemWithSysRegs
        (mopsSysCpyf 5 (x 0) (x 1) (x 2) 0x7000 0x3000
          ((0 : UInt64) - 4) { c := true }) with
      | .running m => m | _ => {}
    let rBadSet : MachineState :=
      match stepSystemWithSysRegs
        (mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11 4 {}) with
      | .running m => m | _ => {}
    let rZero : MachineState :=
      match stepSystemWithSysRegs
        (mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11 0 { c := true }) with
      | .running m => m | _ => {}
    let mEl2Trap :=
      let m0 := mopsSysSet (x 0) (x 1) (x 2) 0x7004 0x11
        ((0 : UInt64) - 4) { c := true }
      { m0 with sys := { m0.sys with
          hcrxEl2 := hcrxMscenBit ||| hcrxMce2Bit } }
    let rEl2 : MachineState :=
      match stepSystemWithSysRegs mEl2Trap with
      | .running m => m | _ => {}
    rDisabled.sys.esrEl1 = esrForUndefinedInstruction ∧
    rDisabled.cpu.pc = 0x400000 ∧ rDisabled.sys.currentEl = .el1 ∧
    rInvalid.sys.esrEl1 = esrForUndefinedInstruction ∧
    rInvalid.cpu.pc = 0x400000 ∧
    rWrongSet.sys.esrEl1 = 0x9F030022 ∧
    rWrongSet.cpu.pc = 0x400000 ∧
    rWrongSet.sys.currentEl = .el1 ∧
    rWrongSet.sys.elrEl1 = 0x2000 ∧
    rWrongSet.sys.spsrEl1.c = true ∧
    rWrongCpy.sys.esrEl1 = 0x9E2B0022 ∧
    rWrongCpy.cpu.pc = 0x400000 ∧
    rBadSet.sys.esrEl1 = 0x9F010022 ∧
    rBadSet.cpu.pc = 0x400000 ∧
    rZero.sys.esrEl1 = 0 ∧ rZero.cpu.pc = 0x2004 ∧
    rEl2.sys.currentEl = .el2 ∧
    rEl2.cpu.pc = 0x400400 ∧
    rEl2.sys.esrEl2 = 0x9F030022 ∧
    rEl2.sys.elrEl2 = 0x2000 := by
  native_decide

/-! Additional FEAT_MOPS parameter validation, Option A stage progress,
    SETG alignment, debug/single-step/BTI/MTE and MMU interaction tests. -/

def mopsAllFlags : Flags := { n := true, z := true, c := true, v := true }

abbrev mopsSysState (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (rd rs rn : Reg) (rdv rsv rnv : UInt64) (flags : Flags := {})
    (el : ExceptionLevel := .el1) (hcr : UInt64 := 0)
    (scr : UInt64 := scrHxenBit) (hcrx : UInt64 := hcrxMscenBit)
    (sctlr1 : UInt64 := sctlrMscenBit) (mdscr : UInt64 := 0)
    (vbar1 : UInt64 := 0x400000) (vbar2 : UInt64 := 0x800000)
    (spSel : Bool := true) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (mopsInstr kind stage options rd rs rn))
             regs := ((RegFile.zero.set (x 0) rdv).set (x 1) rsv).set
               (x 2) rnv
             flags := flags }
    sys := { currentEl := el
             pstate := { el := el, i := true, spSel := spSel }
             vbarEl1 := vbar1, vbarEl2 := vbar2, vbarEl3 := 0x600000
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx
             sctlrEl1 := sctlr1, mdscrEl1 := mdscr } }

abbrev mopsSysRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

abbrev mopsSysRunDirect (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

abbrev mopsMmuRun (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def mopsDbgCtrl (typ priv bas : UInt64) : UInt64 :=
  (1 : UInt64) ||| (priv <<< 1) ||| (typ <<< 3) ||| (bas <<< 5)

theorem mops_sizes_and_direction :
    mopsClampCpySize false 0x7FFFFFFFFFFFFFFF = 0x7FFFFFFFFFFFFFFF ∧
    mopsClampCpySize false 0x8000000000000000 = 0x7FFFFFFFFFFFFFFF ∧
    mopsClampCpySize true 0x0080000000000000 = 0x007FFFFFFFFFFFFF ∧
    mopsClampCpySize true 0x007FFFFFFFFFFFFF = 0x007FFFFFFFFFFFFF ∧
    mopsClampSetSize false 0x8000000000000000 = 0x7FFFFFFFFFFFFFFF ∧
    mopsClampSetSize true 0xFFFFFFFFFFFFFFFF = 0x7FFFFFFFFFFFFFF0 ∧
    mopsClampSetSize true 0x7FFFFFFFFFFFFFFF = 0x7FFFFFFFFFFFFFF0 ∧
    mopsSetGAlignmentBad 0x6000 96 = false ∧
    mopsSetGAlignmentBad 0x6000 100 = true ∧
    mopsSetGAlignmentBad 0x6004 96 = true ∧
    mopsSetGAlignmentBad 0x6000 0 = false ∧
    mopsCpyForwardDirection 0x4000 0x4004 16 = true ∧
    mopsCpyForwardDirection 0x4004 0x4000 16 = false ∧
    mopsCpyForwardDirection 0x5000 0x3000 100 = true ∧
    -- Source [55:0]+size crosses 2^56; the extended 64-bit end determines
    -- the backwards overlap rather than a truncated 56-bit sum.
    mopsCpyForwardDirection 0x00FFFFFFFFFFFFFF 0x00FFFFFFFFFFFF00 0x100 = false := by
  decide +kernel

theorem mops_cpy_stage_progress_and_flags :
    let src := mopsFillMem 0x3000 120 Memory.zero
    let code (stage : MopsStage) (x0v x1v x2v : UInt64) (f : Flags) : State :=
      { pc := 0x2000
        mem := mopsWriteInstrs src 0x2000
          [encode (mopsInstr .cpyf stage 0 (x 0) (x 1) (x 2))]
        regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set (x 2) x2v
        flags := f }
    let p := mopsRunN 1 (code .prologue 0x5000 0x3000 100 mopsAllFlags)
    let keepFlags : Flags := { n := true, z := true, v := true }
    let m := mopsRunN 1 (code .main 0x5064 0x3064 ((0 : UInt64) - 100)
      keepFlags)
    let e := mopsRunN 1 (code .epilogue 0x5064 0x3064 ((0 : UInt64) - 36)
      keepFlags)
    let z := mopsRunN 1 (code .prologue 0x5000 0x3000 0 mopsAllFlags)
    let zm := mopsRunN 1 (code .main 0x5064 0x3064 0 mopsAllFlags)
    let ze := mopsRunN 1 (code .epilogue 0x5064 0x3064 0 mopsAllFlags)
    p.getReg (x 0) = 0x5064 ∧
    p.getReg (x 1) = 0x3064 ∧
    p.getReg (x 2) = (0 : UInt64) - 36 ∧
    p.flags = {} ∧
    mopsReadBytes p.mem 0x5000 64 = mopsReadBytes src 0x3000 64 ∧
    p.mem.read8 0x5040 = 0 ∧
    m.getReg (x 2) = (0 : UInt64) - 36 ∧
    m.flags = keepFlags ∧
    mopsReadBytes m.mem 0x5000 64 = mopsReadBytes src 0x3000 64 ∧
    m.mem.read8 0x5040 = 0 ∧
    e.getReg (x 2) = 0 ∧
    e.flags = keepFlags ∧
    mopsReadBytes e.mem 0x5040 36 = mopsReadBytes src 0x3040 36 ∧
    e.mem.read8 0x5040 = 67 ∧
    z.getReg (x 0) = 0x5000 ∧ z.getReg (x 1) = 0x3000 ∧
    z.getReg (x 2) = 0 ∧ z.flags = {} ∧
    zm.getReg (x 0) = 0x5064 ∧ zm.getReg (x 1) = 0x3064 ∧
    zm.getReg (x 2) = 0 ∧ zm.flags = mopsAllFlags ∧
    ze.getReg (x 0) = 0x5064 ∧ ze.getReg (x 1) = 0x3064 ∧
    ze.getReg (x 2) = 0 ∧ ze.flags = mopsAllFlags := by
  native_decide

theorem mops_cpy_move_overlap_progress :
    let srcB := mopsFillMem 0x4000 220 Memory.zero
    let bcode : Memory := mopsWriteInstrs srcB 0x2000
      [ encode (mopsInstr .cpy .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .epilogue 0 (x 0) (x 1) (x 2)) ]
    let b0 : State :=
      { pc := 0x2000, mem := bcode
        regs := ((RegFile.zero.set (x 0) 0x4004).set (x 1) 0x4000).set
          (x 2) 200 }
    let b1 := mopsRunN 1 b0
    let b2 := mopsRunN 2 b0
    let b3 := mopsRunN 3 b0
    let fsrc := mopsFillMem 0x4000 220 Memory.zero
    let fcode : Memory := mopsWriteInstrs fsrc 0x2000
      [ encode (mopsInstr .cpy .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .epilogue 0 (x 0) (x 1) (x 2)) ]
    let f0 : State :=
      { pc := 0x2000, mem := fcode
        regs := ((RegFile.zero.set (x 0) 0x4000).set (x 1) 0x4004).set
          (x 2) 100 }
    let f3 := mopsRunN 3 f0
    -- Backward overlap: safe from the high end; Option A keeps Xd/Xs at the
    -- original low end and Xn is a positive remaining byte count.
    b1.getReg (x 0) = 0x4004 ∧ b1.getReg (x 1) = 0x4000 ∧
    b1.getReg (x 2) = 136 ∧ b1.flags = {} ∧
    b1.mem.read8 0x4004 = 7 ∧
    b1.mem.read8 0x40CB = (srcB.read8 0x40C7) ∧
    b2.getReg (x 0) = 0x4004 ∧ b2.getReg (x 1) = 0x4000 ∧
    b2.getReg (x 2) = 8 ∧
    b2.mem.read8 0x400C = (srcB.read8 0x4008) ∧
    b3.getReg (x 2) = 0 ∧
    b3.mem.read8 0x4004 = 3 ∧
    b3.mem.read8 0x4040 = 63 ∧
    b3.mem.read8 0x408C = 139 ∧
    b3.mem.read8 0x40C8 = 199 ∧
    b3.mem.read8 0x40CB = 202 ∧
    -- Forward overlap: safe from the low end; source bytes land at dest.
    f3.getReg (x 2) = 0 ∧
    f3.mem.read8 0x4000 = 7 ∧
    f3.mem.read8 0x403F = 70 ∧
    f3.mem.read8 0x4040 = 71 ∧
    f3.mem.read8 0x4063 = 106 := by
  native_decide

theorem mops_wrong_option_validation :
    let rCpyMain := mopsSysRun
      (mopsSysState .cpy .main 0xA (x 0) (x 1) (x 2) 0x5000 0x3000
        ((0 : UInt64) - 16) { c := true })
    let rCpyEpi := mopsSysRun
      (mopsSysState .cpy .epilogue 5 (x 0) (x 1) (x 2) 0x5000 0x3000
        ((0 : UInt64) - 16) { c := true })
    let rCpyfMain := mopsSysRun
      (mopsSysState .cpyf .main 0xF (x 0) (x 1) (x 2) 0x5000 0x3000
        ((0 : UInt64) - 16) { c := true })
    let rSetMain := mopsSysRun
      (mopsSysState .set .main 3 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 16) { c := true })
    let rSetgEpi := mopsSysRun
      (mopsSysState .setg .epilogue 2 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 16) { c := true })
    rCpyMain.sys.esrEl1 = 0x9E530022 ∧
    rCpyMain.sys.currentEl = .el1 ∧ rCpyMain.cpu.pc = 0x400200 ∧
    rCpyMain.sys.elrEl1 = 0x2000 ∧ rCpyMain.sys.spsrEl1.c = true ∧
    rCpyMain.cpu.getReg (x 2) = (0 : UInt64) - 16 ∧
    rCpyMain.cpu.mem.read8 0x5000 = 0 ∧
    rCpyEpi.sys.esrEl1 = 0x9E2F0022 ∧
    rCpyfMain.sys.esrEl1 = 0x9E7B0022 ∧
    rSetMain.sys.esrEl1 = 0x9F1B0022 ∧
    rSetgEpi.sys.esrEl1 = 0x9F970022 ∧
    rSetgEpi.cpu.pc = 0x400200 ∧
    rSetgEpi.sys.elrEl1 = 0x2000 ∧
    rSetgEpi.cpu.mem.read8 0x5000 = 0 := by
  native_decide

theorem mops_malformed_zero_and_overflow :
    let malCpyfMain := mopsSysRun
      (mopsSysState .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000 16 {})
    let malCpyfEpi := mopsSysRun
      (mopsSysState .cpyf .epilogue 0 (x 0) (x 1) (x 2) 0x5000 0x3000 16 {})
    let malCpyEpi := mopsSysRun
      (mopsSysState .cpy .epilogue 0 (x 0) (x 1) (x 2) 0x5000 0x3000
        ((0 : UInt64) - 64) {})
    let malSetMain := mopsSysRun
      (mopsSysState .set .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A 16 {})
    let malSetEpi := mopsSysRun
      (mopsSysState .set .epilogue 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 64) {})
    let malSetgMain := mopsSysRun
      (mopsSysState .setg .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A 16 {})
    let malSetgEpi := mopsSysRun
      (mopsSysState .setg .epilogue 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 64) {})
    let malCpyBig := mopsSysRun
      (mopsSysState .cpy .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000
        0x0080000000000000 {})
    let malCpyfMin := mopsSysRun
      (mopsSysState .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000
        0x8000000000000000 {})
    let malSetgBig := mopsSysRun
      (mopsSysState .setg .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        0x800000000000000F {})
    let zeroSet := mopsSysRun
      (mopsSysState .set .main 0x3 (x 0) (x 1) (x 2) 0x5000 0x5A 0
        mopsAllFlags)
    let zeroSetg := mopsSysRun
      (mopsSysState .setg .epilogue 0x3 (x 0) (x 1) (x 2) 0x5000 0x5A 0
        mopsAllFlags)
    let zeroPrologue := mopsSysRun
      (mopsSysState .setg .prologue 0 (x 0) (x 1) (x 2) 0x5004 0x5A 0
        mopsAllFlags)
    malCpyfMain.sys.esrEl1 = 0x9E010022 ∧
    malCpyfMain.cpu.pc = 0x400200 ∧
    malCpyfEpi.sys.esrEl1 = 0x9E050022 ∧
    malCpyEpi.sys.esrEl1 = 0x9E050022 ∧
    malSetMain.sys.esrEl1 = 0x9F010022 ∧
    malSetEpi.sys.esrEl1 = 0x9F050022 ∧
    malSetgMain.sys.esrEl1 = 0x9F810022 ∧
    malSetgEpi.sys.esrEl1 = 0x9F850022 ∧
    malCpyBig.sys.esrEl1 = 0x9E010022 ∧
    malCpyfMin.sys.esrEl1 = 0x9E010022 ∧
    malSetgBig.sys.esrEl1 = 0x9F810022 ∧
    zeroSet.sys.esrEl1 = 0 ∧ zeroSet.cpu.pc = 0x2004 ∧
    zeroSet.cpu.flags = mopsAllFlags ∧ zeroSet.cpu.getReg (x 2) = 0 ∧
    zeroSetg.sys.esrEl1 = 0 ∧ zeroSetg.cpu.pc = 0x2004 ∧
    zeroSetg.cpu.flags = mopsAllFlags ∧
    zeroPrologue.sys.esrEl1 = 0 ∧ zeroPrologue.cpu.pc = 0x2004 ∧
    zeroPrologue.cpu.flags = {} ∧ zeroPrologue.cpu.getReg (x 0) = 0x5004 ∧
    zeroPrologue.cpu.getReg (x 2) = 0 := by
  native_decide

theorem mops_setg_alignment_faults :
    let proSize := mopsSysRun
      (mopsSysState .setg .prologue 0 (x 0) (x 1) (x 2) 0x5000 0x5A 100
        mopsAllFlags)
    let proAddr := mopsSysRun
      (mopsSysState .setg .prologue 0 (x 0) (x 1) (x 2) 0x5004 0x5A 96
        mopsAllFlags)
    let keepFlags : Flags := { n := true, z := true, v := true }
    let mainAddr := mopsSysRun
      (mopsSysState .setg .main 0 (x 0) (x 1) (x 2) 0x5004 0x5A
        ((0 : UInt64) - 16) keepFlags)
    let mainSize := mopsSysRun
      (mopsSysState .setg .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 4) keepFlags)
    let epiSize := mopsSysRun
      (mopsSysState .setg .epilogue 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 4) keepFlags)
    proSize.sys.esrEl1 = 0x90000061 ∧ proSize.sys.farEl1 = 0x5000 ∧
    proSize.cpu.pc = 0x400200 ∧ proSize.sys.elrEl1 = 0x2000 ∧
    proSize.cpu.mem.read8 0x5000 = 0 ∧
    proSize.cpu.getReg (x 0) = 0x5000 ∧ proSize.cpu.getReg (x 2) = 100 ∧
    proSize.sys.spsrEl1 = { el := .el1, n := true, z := true,
                            c := true, v := true, spSel := true, i := true } ∧
    proAddr.sys.esrEl1 = 0x90000061 ∧ proAddr.sys.farEl1 = 0x5004 ∧
    mainAddr.sys.esrEl1 = 0x90000061 ∧ mainAddr.sys.farEl1 = 0x4FF4 ∧
    mainAddr.cpu.mem.read8 0x5004 = 0 ∧
    mainSize.sys.esrEl1 = 0x90000061 ∧ mainSize.sys.farEl1 = 0x4FFC ∧
    epiSize.sys.esrEl1 = 0x90000061 ∧ epiSize.sys.farEl1 = 0x4FFC ∧
    epiSize.cpu.mem.read8 0x5000 = 0 := by
  native_decide

theorem mops_invalid_registers_and_set_xzr :
    let ovCpy := mopsSysRun
      (mopsSysState .cpy .prologue 0 (x 0) (x 0) (x 2) 0x5000 0x3000 16 {})
    let ovCpy2 := mopsSysRun
      (mopsSysState .cpy .main 0 (x 0) (x 1) (x 0) 0x5000 0x3000
        ((0 : UInt64) - 16) {})
    let rn31 := mopsSysRun
      (mopsSysState .cpy .prologue 0 (x 0) (x 1) (x 31) 0x5000 0x3000 16 {})
    let rd31 := mopsSysRun
      (mopsSysState .set .prologue 0 (x 31) (x 1) (x 2) 0x5000 0x5A 16 {})
    let setXzrBase :=
      mopsSysState .set .prologue 0 (x 0) (x 31) (x 2) 0x5000 0xAA 16 {}
    let setXzr := mopsSysRun
      { setXzrBase with cpu := { setXzrBase.cpu with
          mem := setXzrBase.cpu.mem.write8 0x5000 0x77 } }
    ovCpy.sys.esrEl1 = esrForUndefinedInstruction ∧
    ovCpy.sys.currentEl = .el1 ∧
    ovCpy2.sys.esrEl1 = esrForUndefinedInstruction ∧
    rn31.sys.esrEl1 = esrForUndefinedInstruction ∧
    rd31.sys.esrEl1 = esrForUndefinedInstruction ∧
    setXzr.sys.esrEl1 = 0 ∧ setXzr.cpu.pc = 0x2004 ∧
    setXzr.cpu.mem.read8 0x5000 = 0 ∧
    setXzr.cpu.getReg (x 0) = 0x5010 ∧
    setXzr.cpu.getReg (x 2) = 0 ∧
    setXzr.cpu.getReg (x 1) = 0xAA := by
  native_decide

theorem mops_debug_step_and_bti :
    let baseSet := mopsSysState .set .prologue 0 (x 0) (x 1) (x 2)
      0x5000 0x5A 16 {}
    let mBreak := writeSysReg (writeSysReg baseSet (.dbgbvr 0) 0x2000)
      (.dbgbcr 0) (mopsDbgCtrl 0 1 0xF)
    let rBreak := mopsSysRun
      (writeSysReg mBreak .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let mWpW := writeSysReg (writeSysReg baseSet (.dbgwvr 0) 0x5000)
      (.dbgwcr 0) (mopsDbgCtrl 2 1 0xF)
    let rWpW := mopsSysRun
      (writeSysReg mWpW .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let cpyBase := mopsSysState .cpyf .prologue 0 (x 0) (x 1) (x 2)
      0x5000 0x3000 16 {}
    let mWpR := writeSysReg (writeSysReg cpyBase (.dbgwvr 0) 0x3000)
      (.dbgwcr 0) (mopsDbgCtrl 1 1 0xF)
    let rWpR := mopsSysRun
      (writeSysReg mWpR .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
    let rStep := mopsSysRun
      (writeSysReg baseSet .mdscrEl1
        (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit))
    let rStepMismatch := mopsSysRun
      (writeSysReg
        (mopsSysState .set .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A 16
          { c := true })
        .mdscrEl1 (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit))
    -- BTI guarded page for PC 0x2000 (identity mapping with GP bit).
    let codeMem := Memory.zero.write32 0x2000
      (encode (mopsInstr .set .main 0 (x 0) (x 1) (x 2)))
    let tables := codeMem.write64 0x10000 0x11003
    let tables := tables.write64 0x11000 0x12003
    let tables := tables.write64 0x12000 0x13003
    let tables := tables.write64 0x13010
      (0x2000 ||| 0x403 ||| guardedPageBit)
    let mBti : MachineState :=
      { cpu := { pc := 0x2000, mem := tables,
                 regs := ((RegFile.zero.set (x 0) 0x5000).set (x 1) 0x5A).set
                   (x 2) 16,
                 flags := { c := true } }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true, spSel := true, btype := 2 }, vbarEl1 := 0x400000, scrEl3 := scrHxenBit ||| scrAtaBit, hcrxEl2 := hcrxMscenBit, sctlrEl1 := sctlrMscenBit ||| 1, ttbr0El1 := 0x10000 } }
    let rBti := mopsSysRun mBti
    let rDirect := mopsSysRunDirect baseSet
    rBreak.sys.esrEl1 = esrForHwBreakpoint true ∧
    rBreak.cpu.pc = 0x400200 ∧ rBreak.sys.elrEl1 = 0x2000 ∧
    rBreak.cpu.mem.read8 0x5000 = 0 ∧
    rBreak.cpu.getReg (x 0) = 0x5000 ∧
    rWpW.sys.esrEl1 = esrForWatchpoint true true ∧
    rWpW.sys.farEl1 = 0x5000 ∧ rWpW.cpu.pc = 0x400200 ∧
    rWpW.cpu.mem.read8 0x5000 = 0 ∧
    rWpW.cpu.getReg (x 2) = 16 ∧
    rWpR.sys.esrEl1 = esrForWatchpoint true false ∧
    rWpR.sys.farEl1 = 0x3000 ∧ rWpR.cpu.pc = 0x400200 ∧
    rWpR.cpu.mem.read8 0x5000 = 0 ∧
    rStep.cpu.mem.read8 0x5000 = 0x5A ∧
    rStep.cpu.getReg (x 0) = 0x5010 ∧
    rStep.cpu.getReg (x 2) = 0 ∧ rStep.cpu.flags = {} ∧
    rStep.cpu.pc = 0x400200 ∧ rStep.sys.elrEl1 = 0x2004 ∧
    rStep.sys.esrEl1 = esrForSoftwareStep true ∧
    (rStep.sys.mdscrEl1 &&& dbgMdscrSsBit) = 0 ∧
    rStepMismatch.sys.esrEl1 = 0x9F030022 ∧
    rStepMismatch.cpu.pc = 0x400200 ∧ rStepMismatch.sys.elrEl1 = 0x2000 ∧
    rStepMismatch.cpu.mem.read8 0x5000 = 0 ∧
    rBti.sys.esrEl1 = esrForBranchTarget 2 ∧
    rBti.cpu.pc = 0x400200 ∧ rBti.sys.elrEl1 = 0x2000 ∧
    rBti.cpu.mem.read8 0x5000 = 0 ∧
    rDirect.cpu.mem.read8 0x5000 = 0x5A ∧
    rDirect.cpu.getReg (x 0) = 0x5010 ∧ rDirect.cpu.pc = 0x2004 := by
  native_decide

theorem mops_mte_interactions :
    let mteOn := sctlrMscenBit ||| sctlrAtaBit ||| sctlrTcfSyncMode
    let mteAsync := sctlrMscenBit ||| sctlrAtaBit ||| sctlrTcfAsyncMode
    let mteSys (sctlr : UInt64) (kind : MopsKind) (stage : MopsStage)
        (options : UInt32) (x0v x1v x2v : UInt64) (flags : Flags) : MachineState :=
      mopsSysState kind stage options (x 0) (x 1) (x 2) x0v x1v x2v flags
        .el1 hcrAtaBit (scrHxenBit ||| scrAtaBit) hcrxMscenBit sctlr
    let setSyncBase := mteSys mteOn .set .prologue 0 0x5000 0x5A 16 {}
    let setSync := mopsSysRun
      { setSyncBase with cpu := setSyncBase.cpu.setMteTag 0x5000 1 }
    let setAsyncBase := mteSys mteAsync .set .prologue 0 0x5000 0x5A 16 {}
    let setAsync := mopsSysRun
      { setAsyncBase with cpu := setAsyncBase.cpu.setMteTag 0x5000 1 }
    let cpyReadBase :=
      mteSys mteOn .cpyf .prologue 0 0x5000 0x3000 16 {}
    let cpyRead := mopsSysRun
      { cpyReadBase with cpu := cpyReadBase.cpu.setMteTag 0x3000 1 }
    let cpyWriteBase :=
      mteSys mteOn .cpyf .prologue 0 0x5000 0x3000 16 {}
    let cpyWrite := mopsSysRun
      { cpyWriteBase with cpu := cpyWriteBase.cpu.setMteTag 0x5000 1 }
    let setgBase := mteSys mteOn .setg .prologue 0 0x6000 0x5A 16 {}
    let setg := mopsSysRun
      { setgBase with cpu := setgBase.cpu.setMteTag 0x6000 1 }
    let mismatchBase :=
      mteSys mteOn .set .main 0 0x5000 0x5A ((0 : UInt64) - 64)
        { c := true }
    let mismatch := mopsSysRun
      { mismatchBase with cpu := mismatchBase.cpu.setMteTag 0x5000 1 }
    setSync.sys.esrEl1 = esrForTagCheckFault true ∧
    setSync.sys.farEl1 = 0x5000 ∧ setSync.cpu.pc = 0x400200 ∧
    setSync.cpu.mem.read8 0x5000 = 0 ∧
    setSync.cpu.getReg (x 0) = 0x5000 ∧
    setAsync.sys.esrEl1 = 0 ∧ setAsync.cpu.pc = 0x2004 ∧
    setAsync.sys.mte.tfsrEl1 = 1 ∧
    setAsync.cpu.mem.read8 0x5000 = 0x5A ∧
    setAsync.cpu.getReg (x 0) = 0x5010 ∧
    cpyRead.sys.esrEl1 = esrForTagCheckFault false ∧
    cpyRead.sys.farEl1 = 0x3000 ∧ cpyRead.cpu.mem.read8 0x5000 = 0 ∧
    cpyWrite.sys.esrEl1 = esrForTagCheckFault true ∧
    cpyWrite.sys.farEl1 = 0x5000 ∧ cpyWrite.cpu.mem.read8 0x5000 = 0 ∧
    setg.sys.esrEl1 = 0 ∧ setg.cpu.pc = 0x2004 ∧
    setg.cpu.mem.read8 0x6000 = 0x5A ∧
    setg.cpu.getMteTag 0x6000 = 0 ∧
    setg.cpu.getReg (x 0) = 0x6010 ∧
    mismatch.sys.esrEl1 = 0x9F030022 ∧
    mismatch.cpu.pc = 0x400200 ∧ mismatch.sys.farEl1 = 0 ∧
    mismatch.cpu.mem.read8 0x5000 = 0 := by
  native_decide

def mopsMmuLeafUser (pa : UInt64) : UInt64 := pa ||| 0x443
def mopsMmuLeafPriv (pa : UInt64) : UInt64 := pa ||| 0x403

/-- 4 KiB stage-1 tables: VA 0x3000/0x4000/0x5000/0x6000 map to
    PA 0x8000/0x9000/0xA000/0xB000 via caller-supplied L3 descriptors. -/
def mopsMmuTables4 (l3 l4 l5 l6 : UInt64) : Memory :=
  let m := Memory.zero.write64 0x1000 0x2003
  let m := m.write64 0x2000 0x3003
  let m := m.write64 0x3000 0x34003
  let m := m.write64 0x34018 l3
  let m := m.write64 0x34020 l4
  let m := m.write64 0x34028 l5
  m.write64 0x34030 l6

abbrev mopsMmuState (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (x0v x1v x2v : UInt64) (flags : Flags) (tables : Memory)
    (pstate : PState := {}) (sctlr1 : UInt64 := 1 ||| sctlrMscenBit)
    (scr : UInt64 := scrHxenBit) : MachineState :=
  let mem := tables.write32 0x400000
    (encode (mopsInstr kind stage options (x 0) (x 1) (x 2)))
  { cpu := { pc := 0x400000, mem := mem,
             regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set (x 2) x2v,
             flags := flags }
    sys := { currentEl := .el1,
             pstate := { pstate with el := .el1, i := true, spSel := true },
             vbarEl1 := 0x500000, vbarEl2 := 0x800000,
             scrEl3 := scr, hcrxEl2 := hcrxMscenBit,
             sctlrEl1 := sctlr1, ttbr0El1 := 0x1000 } }

theorem mops_mmu_stage1_and_full_sequence :
    let tab := mopsMmuTables4 (mopsMmuLeafUser 0x8000)
      (mopsMmuLeafUser 0x9000) (mopsMmuLeafUser 0xA000)
      (mopsMmuLeafUser 0xB000)
    let data := mopsFillMem 0x8000 200 tab
    let s0 := mopsMmuState .cpyf .prologue 0 0x5000 0x3000 200 {} data
    let mem := mopsWriteInstrs s0.cpu.mem 0x400000
      [ encode (mopsInstr .cpyf .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .epilogue 0 (x 0) (x 1) (x 2)) ]
    let seq : MachineState := { s0 with cpu := { s0.cpu with mem := mem } }
    let q1 := mopsMmuRun seq
    let q2 := mopsMmuRun q1
    let q3 := mopsMmuRun q2
    q1.cpu.pc = 0x400004 ∧ q1.sys.esrEl1 = 0 ∧
    q1.cpu.getReg (x 0) = 0x50C8 ∧ q1.cpu.getReg (x 1) = 0x30C8 ∧
    q1.cpu.getReg (x 2) = (0 : UInt64) - 136 ∧
    q1.cpu.flags = {} ∧
    q1.cpu.mem.read8 0xA000 = 3 ∧
    q1.cpu.mem.read8 0xA03F = 66 ∧
    q1.cpu.mem.read8 0x5000 = 0 ∧
    q1.tlb.entries.length = 2 ∧
    q2.cpu.pc = 0x400008 ∧ q2.sys.esrEl1 = 0 ∧
    q2.cpu.getReg (x 2) = (0 : UInt64) - 8 ∧
    q2.cpu.mem.read8 0xA040 = 67 ∧
    q2.cpu.mem.read8 0xA0BF = 194 ∧
    q3.cpu.pc = 0x40000C ∧ q3.sys.esrEl1 = 0 ∧
    q3.cpu.getReg (x 0) = 0x50C8 ∧ q3.cpu.getReg (x 1) = 0x30C8 ∧
    q3.cpu.getReg (x 2) = 0 ∧
    q3.cpu.mem.read8 0xA000 = 3 ∧
    q3.cpu.mem.read8 0xA0C7 = 202 ∧
    q3.cpu.mem.read8 0x5000 = 0 ∧
    q3.tlb.entries.length = 2 := by
  native_decide

theorem mops_mmu_partial_faults_and_alignment :
    let keepFlags : Flags := { n := true, z := true, v := true }
    -- Partial read fault: 8 bytes copied then source page 0x4000 unmapped.
    let tabPR := mopsMmuTables4 (mopsMmuLeafUser 0x8000) 0
      (mopsMmuLeafUser 0xA000) 0
    let dataPR := mopsFillMem 0x8FF8 8 tabPR
    let rPR := mopsMmuRun
      (mopsMmuState .cpyf .prologue 0 0x5FF8 0x3FF8 16 keepFlags dataPR)
    -- Partial write fault: source pages mapped, dest crosses 0x6000.
    let tabPW := mopsMmuTables4 (mopsMmuLeafUser 0x8000)
      (mopsMmuLeafUser 0x9000) (mopsMmuLeafUser 0xA000) 0
    let dataPW := (mopsFillMem 0x8FF8 8 tabPW).write8 0x9000 0xAA
    let rPW := mopsMmuRun
      (mopsMmuState .cpyf .prologue 0 0x5FF8 0x3FF8 16 keepFlags dataPW)
    -- Partial SET fault.
    let tabSet := mopsMmuTables4 0 0 (mopsMmuLeafUser 0xA000) 0
    let rSet := mopsMmuRun
      (mopsMmuState .set .prologue 0 0x5FF8 0x5A 16 keepFlags tabSet)
    -- Partial SETG fault with pre-existing tags; first granule is updated.
    let setg0 := mopsMmuState .setg .prologue 0 0x5FF0 0x5A 32 {}
      (mopsMmuTables4 0 0 (mopsMmuLeafUser 0xA000) 0)
    let setgTag : MachineState :=
      { setg0 with cpu := (setg0.cpu.setMteTag 0x5FF0 1).setMteTag 0x6000 1 }
    let rSetG := mopsMmuRun setgTag
    -- Partial main forward fault after 16 bytes.
    let tabMain := mopsMmuTables4 (mopsMmuLeafUser 0x8000)
      (mopsMmuLeafUser 0x9000) (mopsMmuLeafUser 0xA000) 0
    let dataMain := mopsFillMem 0x8FF0 64 (mopsFillMem 0x9000 64 tabMain)
    let rMain := mopsMmuRun
      (mopsMmuState .cpyf .main 0 0x6070 0x4070 ((0 : UInt64) - 128)
        keepFlags dataMain)
    -- SETG alignment fault checked before translation.
    let rAlign := mopsMmuRun
      (mopsMmuState .setg .prologue 0 0x5001 0x5A 32 {} tabSet)
    rPR.sys.esrEl1 = 0x90000004 ∧ rPR.sys.farEl1 = 0x4000 ∧
    rPR.cpu.pc = 0x500200 ∧ rPR.sys.elrEl1 = 0x400000 ∧
    rPR.cpu.getReg (x 0) = 0x6000 ∧ rPR.cpu.getReg (x 1) = 0x4000 ∧
    rPR.cpu.getReg (x 2) = 8 ∧ rPR.cpu.flags = keepFlags ∧
    rPR.cpu.mem.read8 0xAFF8 = 3 ∧ rPR.cpu.mem.read8 0xB000 = 0 ∧
    rPW.sys.esrEl1 = 0x90000044 ∧ rPW.sys.farEl1 = 0x6000 ∧
    rPW.cpu.pc = 0x500200 ∧
    rPW.cpu.getReg (x 0) = 0x6000 ∧ rPW.cpu.getReg (x 1) = 0x4000 ∧
    rPW.cpu.getReg (x 2) = 8 ∧ rPW.cpu.flags = keepFlags ∧
    rPW.cpu.mem.read8 0xAFF8 = 3 ∧ rPW.cpu.mem.read8 0xB000 = 0 ∧
    rSet.sys.esrEl1 = 0x90000044 ∧ rSet.sys.farEl1 = 0x6000 ∧
    rSet.cpu.pc = 0x500200 ∧
    rSet.cpu.getReg (x 0) = 0x6000 ∧ rSet.cpu.getReg (x 2) = 8 ∧
    rSet.cpu.flags = keepFlags ∧
    rSet.cpu.mem.read8 0xAFF8 = 90 ∧ rSet.cpu.mem.read8 0xB000 = 0 ∧
    rSetG.sys.esrEl1 = 0x90000044 ∧ rSetG.sys.farEl1 = 0x6000 ∧
    rSetG.cpu.pc = 0x500200 ∧
    rSetG.cpu.getReg (x 0) = 0x6000 ∧ rSetG.cpu.getReg (x 2) = 16 ∧
    rSetG.cpu.getMteTag 0x5FF0 = 0 ∧
    rSetG.cpu.getMteTag 0x6000 = 1 ∧
    rSetG.cpu.mem.read8 0xAFF0 = 90 ∧ rSetG.cpu.mem.read8 0xB000 = 0 ∧
    rMain.sys.esrEl1 = 0x90000044 ∧ rMain.sys.farEl1 = 0x6000 ∧
    rMain.cpu.pc = 0x500200 ∧
    rMain.cpu.getReg (x 0) = 0x6070 ∧ rMain.cpu.getReg (x 1) = 0x4070 ∧
    rMain.cpu.getReg (x 2) = 0xFFFFFFFFFFFFFF90 ∧
    rMain.cpu.flags = keepFlags ∧
    rMain.cpu.mem.read8 0xAFF0 = 3 ∧ rMain.cpu.mem.read8 0xB000 = 0 ∧
    rAlign.sys.esrEl1 = 0x90000061 ∧ rAlign.sys.farEl1 = 0x5001 ∧
    rAlign.cpu.pc = 0x500200 ∧ rAlign.sys.elrEl1 = 0x400000 ∧
    rAlign.cpu.mem.read8 0xA000 = 0 := by
  native_decide

theorem mops_mmu_privilege_and_option_bits :
    let keepFlags : Flags := { n := true, z := true, v := true }
    let tabPriv := mopsMmuTables4 (mopsMmuLeafPriv 0x8000)
      (mopsMmuLeafPriv 0x9000) (mopsMmuLeafPriv 0xA000)
      (mopsMmuLeafPriv 0xB000)
    let data := mopsFillMem 0x8000 16 tabPriv
    let rPriv := mopsMmuRun
      (mopsMmuState .cpyf .prologue 0 0x5000 0x3000 16 keepFlags data)
    let rReadUnpriv := mopsMmuRun
      (mopsMmuState .cpyf .prologue 2 0x5000 0x3000 16 keepFlags data)
    let rWriteUnpriv := mopsMmuRun
      (mopsMmuState .cpyf .prologue 1 0x5000 0x3000 16 keepFlags data)
    let rUao := mopsMmuRun
      (mopsMmuState .cpyf .prologue 2 0x5000 0x3000 16 keepFlags data
        { uao := true })
    let rNt := mopsMmuRun
      (mopsMmuState .cpyf .prologue 0xC 0x5000 0x3000 16 keepFlags data)
    let rSetPriv := mopsMmuRun
      (mopsMmuState .set .prologue 0 0x5000 0x5A 16 keepFlags data)
    let rSetUnpriv := mopsMmuRun
      (mopsMmuState .set .prologue 1 0x5000 0x5A 16 keepFlags data)
    rPriv.sys.esrEl1 = 0 ∧ rPriv.cpu.pc = 0x400004 ∧
    rPriv.cpu.flags = {} ∧ rPriv.cpu.mem.read8 0xA000 = 3 ∧
    rReadUnpriv.sys.esrEl1 = 0x9000000F ∧
    rReadUnpriv.sys.farEl1 = 0x3000 ∧
    rReadUnpriv.cpu.pc = 0x500200 ∧
    rReadUnpriv.cpu.mem.read8 0xA000 = 0 ∧
    rReadUnpriv.cpu.flags = keepFlags ∧
    rWriteUnpriv.sys.esrEl1 = 0x9000004F ∧
    rWriteUnpriv.sys.farEl1 = 0x5000 ∧
    rWriteUnpriv.cpu.pc = 0x500200 ∧
    rWriteUnpriv.cpu.mem.read8 0xA000 = 0 ∧
    rWriteUnpriv.cpu.getReg (x 0) = 0x5000 ∧
    rWriteUnpriv.cpu.getReg (x 1) = 0x3000 ∧
    rWriteUnpriv.cpu.getReg (x 2) = 16 ∧
    rUao.sys.esrEl1 = 0 ∧ rUao.cpu.pc = 0x400004 ∧
    rUao.cpu.mem.read8 0xA000 = 3 ∧
    rNt.sys.esrEl1 = 0 ∧ rNt.cpu.pc = 0x400004 ∧
    rNt.cpu.mem.read8 0xA000 = 3 ∧
    rSetPriv.sys.esrEl1 = 0 ∧ rSetPriv.cpu.pc = 0x400004 ∧
    rSetPriv.cpu.mem.read8 0xA000 = 90 ∧
    rSetUnpriv.sys.esrEl1 = 0x9000004F ∧
    rSetUnpriv.sys.farEl1 = 0x5000 ∧
    rSetUnpriv.cpu.pc = 0x500200 ∧
    rSetUnpriv.cpu.mem.read8 0xA000 = 0 := by
  native_decide

theorem mops_el0_tge_undefined_and_mismatch_routing :
    let hcr := hcrTgeBit ||| hcrE2hBit
    let baseUndef := mopsSysState .set .main 0 (x 0) (x 1) (x 2)
      0x5000 0x5A ((0 : UInt64) - 16) {} .el0 hcr
    let mUndef : MachineState :=
      { baseUndef with sys := { baseUndef.sys with sctlrEl2 := 0 } }
    let rUndef := mopsSysRun mUndef
    let baseMis := mopsSysState .set .main 0 (x 0) (x 1) (x 2)
      0x5000 0x5A ((0 : UInt64) - 16) { c := true } .el0 hcr
    let mMis : MachineState :=
      { baseMis with sys := { baseMis.sys with sctlrEl2 := sctlrMscenBit } }
    let rMis := mopsSysRun mMis
    rUndef.sys.currentEl = .el2 ∧ rUndef.cpu.pc = 0x800400 ∧
    rUndef.sys.esrEl2 = esrForUndefinedInstruction ∧
    rUndef.sys.elrEl2 = 0x2000 ∧
    rMis.sys.currentEl = .el2 ∧ rMis.cpu.pc = 0x800400 ∧
    rMis.sys.esrEl2 = 0x9F030022 ∧ rMis.sys.elrEl2 = 0x2000 ∧
    rMis.cpu.mem.read8 0x5000 = 0 := by
  native_decide

/-! Guest stage-1 + stage-2 FEAT_MOPS tests. -/

/-- Guest stage-1 tables (VA 0x3000..0x6000 -> IPA leaves) and stage-2
    tables at 0x30000 (IPA 0x5000..0x8000 -> PA leaves). -/
def mopsGuestTables (s1l3 s1l4 s1l5 s1l6 s2l5 s2l6 s2l7 s2l8 : UInt64) :
    Memory :=
  let m := Memory.zero.write64 0x1000 0x2003
  let m := m.write64 0x2000 0x3003
  let m := m.write64 0x3000 0x34003
  let m := m.write64 0x34018 s1l3
  let m := m.write64 0x34020 s1l4
  let m := m.write64 0x34028 s1l5
  let m := m.write64 0x34030 s1l6
  let m := m.write64 0x30000 0x31003
  let m := m.write64 0x31000 0x32003
  let m := m.write64 0x32000 0x33003
  let m := m.write64 0x33028 s2l5
  let m := m.write64 0x33030 s2l6
  let m := m.write64 0x33038 s2l7
  m.write64 0x33040 s2l8

abbrev mopsGuestState (mem : Memory) (kind : MopsKind) (stage : MopsStage)
    (options : UInt32) (x0v x1v x2v : UInt64) (flags : Flags := {}) :
    VirtMachineState :=
  let mem := mem.write32 0x400000
    (encode (mopsInstr kind stage options (x 0) (x 1) (x 2)))
  { host := { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem,
                       regs := ((RegFile.zero.set (x 0) x0v).set (x 1) x1v).set
                         (x 2) x2v,
                       flags := flags }
              sys := { currentEl := .el1,
                       pstate := { el := .el1, spSel := true, i := true },
                       vbarEl1 := 0x500000, vbarEl2 := 0x800000,
                       sctlrEl1 := 1 ||| sctlrMscenBit, ttbr0El1 := 0x1000,
                       scrEl3 := scrHxenBit, hcrEl2 := 1,
                       hcrxEl2 := hcrxMscenBit } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := 0, inGuest := true }
    vgic := {}
    vtimer := {} }

abbrev mopsGuestStep (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

theorem mops_guest_stage2_translation_and_partial_fault :
    let tables := mopsGuestTables
      (0x5000 ||| 0x443) (0x8000 ||| 0x443)
      (0x6000 ||| 0x443) (0x7000 ||| 0x443)
      (0x9000 ||| 0x403) (0xA000 ||| 0x403) 0 (0xB000 ||| 0x403)
    let mem := mopsFillMem 0x9000 16 tables
    let v0 := mopsGuestState mem .cpyf .prologue 0 0x5000 0x3000 16
    let v1 := mopsGuestStep v0
    -- Partial stage-2 write fault: source VA 0x3FF8 crosses into VA 0x4000
    -- (mapped to PA 0xB000); destination VA 0x5FF8 crosses into VA 0x6000
    -- (mapped to IPA 0x7000, which is unmapped in stage 2).
    let tablesF := mopsGuestTables
      (0x5000 ||| 0x443) (0x8000 ||| 0x443)
      (0x6000 ||| 0x443) (0x7000 ||| 0x443)
      (0x9000 ||| 0x403) (0xA000 ||| 0x403) 0 (0xB000 ||| 0x403)
    let memF := (tablesF.write8 0x9FF8 3).write8 0xB000 0xAA
    let keepFlags : Flags := { n := true, z := true, v := true }
    let vF0 := mopsGuestState memF .cpyf .prologue 0 0x5FF8 0x3FF8 16
      keepFlags
    let vF1 := mopsGuestStep vF0
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.sys.currentEl = .el1 ∧ v1.el2.inGuest = true ∧
    v1.host.cpu.getReg (x 0) = 0x5010 ∧
    v1.host.cpu.getReg (x 1) = 0x3010 ∧
    v1.host.cpu.getReg (x 2) = 0 ∧
    v1.host.cpu.flags = {} ∧
    v1.host.cpu.mem.read8 0xA000 = 3 ∧
    v1.host.cpu.mem.read8 0x5000 = 0 ∧
    v1.vstlb.entries.length = 2 ∧
    vF1.host.sys.currentEl = .el2 ∧
    vF1.host.cpu.pc = 0x800400 ∧ vF1.el2.inGuest = false ∧
    vF1.el2.elrEl2 = 0x400000 ∧ vF1.el2.farEl2 = 0x6000 ∧
    vF1.el2.esrEl2 = 0x90000044 ∧
    vF1.host.cpu.getReg (x 0) = 0x6000 ∧
    vF1.host.cpu.getReg (x 1) = 0x4000 ∧
    vF1.host.cpu.getReg (x 2) = 8 ∧
    vF1.host.cpu.flags = keepFlags ∧
    vF1.host.cpu.mem.read8 0xAFF8 = 3 ∧
    vF1.host.cpu.mem.read8 0xB000 = 0xAA ∧
    vF1.vstlb.entries.length = 3 := by
  native_decide

theorem mops_guest_stage1_privilege_fault_and_option_bits :
    let keepFlags : Flags := { n := true, z := true, v := true }
    -- Stage-1 read-only destination leaf for SETP.
    let tabRo := mopsGuestTables 0 0 (0x6000 ||| 0x483) 0
      0 (0xA000 ||| 0x403) 0 0
    let vRo0 := mopsGuestState tabRo .set .prologue 0 0x5000 0x5A 16
      keepFlags
    let vRo1 := mopsGuestStep vRo0
    -- Privileged-only stage-1 leaves; unprivileged read option faults.
    let tabPriv := mopsGuestTables
      (0x5000 ||| 0x403) 0 (0x6000 ||| 0x403) 0
      (0x9000 ||| 0x403) (0xA000 ||| 0x403) 0 0
    let data := mopsFillMem 0x9000 16 tabPriv
    let vPriv0 := mopsGuestState data .cpyf .prologue 0 0x5000 0x3000 16
      keepFlags
    let vPriv1 := mopsGuestStep vPriv0
    let vUnpriv0 := mopsGuestState data .cpyf .prologue 2 0x5000 0x3000 16
      keepFlags
    let vUnpriv1 := mopsGuestStep vUnpriv0
    vRo1.host.sys.currentEl = .el1 ∧
    vRo1.host.cpu.pc = 0x500200 ∧
    vRo1.host.sys.elrEl1 = 0x400000 ∧
    vRo1.host.sys.farEl1 = 0x5000 ∧
    vRo1.host.sys.esrEl1 = 0x9000004F ∧
    vRo1.el2.inGuest = true ∧
    vRo1.host.cpu.mem.read8 0xA000 = 0 ∧
    vRo1.host.cpu.getReg (x 0) = 0x5000 ∧
    vRo1.host.cpu.getReg (x 2) = 16 ∧
    vRo1.host.cpu.flags = keepFlags ∧
    vPriv1.host.cpu.pc = 0x400004 ∧
    vPriv1.host.sys.currentEl = .el1 ∧ vPriv1.el2.inGuest = true ∧
    vPriv1.host.cpu.mem.read8 0xA000 = 3 ∧
    vPriv1.host.cpu.getReg (x 0) = 0x5010 ∧
    vPriv1.host.cpu.getReg (x 2) = 0 ∧
    vUnpriv1.host.sys.currentEl = .el1 ∧
    vUnpriv1.host.cpu.pc = 0x500200 ∧
    vUnpriv1.host.sys.elrEl1 = 0x400000 ∧
    vUnpriv1.host.sys.farEl1 = 0x3000 ∧
    vUnpriv1.host.sys.esrEl1 = 0x9000000F ∧
    vUnpriv1.host.cpu.mem.read8 0xA000 = 0 ∧
    vUnpriv1.host.cpu.getReg (x 2) = 16 ∧
    vUnpriv1.host.cpu.flags = keepFlags ∧
    vUnpriv1.el2.inGuest = true := by
  native_decide

/-! FEAT_MOPS Option B implementation: positive remaining counts, staged
    Xd/Xs advancement, N-flag backward-direction encoding, per-stage flags,
    fault register updates, wrong-option/malformed ISS formatoption bits, and
    MMU/system/guest integration. -/

abbrev mopsOptionBState (s : State) : State :=
  { s with mopsOptionA := false }

abbrev mopsSysStateB (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (rd rs rn : Reg) (rdv rsv rnv : UInt64) (flags : Flags := {})
    (el : ExceptionLevel := .el1) (hcr : UInt64 := 0)
    (scr : UInt64 := scrHxenBit) (hcrx : UInt64 := hcrxMscenBit)
    (sctlr1 : UInt64 := sctlrMscenBit) : MachineState :=
  let m := mopsSysState kind stage options rd rs rn rdv rsv rnv flags el hcr
    scr hcrx sctlr1
  { m with cpu := mopsOptionBState m.cpu }

abbrev mopsMmuStateB (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (x0v x1v x2v : UInt64) (flags : Flags) (tables : Memory) :
    MachineState :=
  let m := mopsMmuState kind stage options x0v x1v x2v flags tables
  { m with cpu := mopsOptionBState m.cpu }

theorem mops_option_b_cpyf_and_set_stages :
    let src := mopsFillMem 0x3000 220 Memory.zero
    let cpyMem := mopsWriteInstrs src 0x2000
      [ encode (mopsInstr .cpyf .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpyf .epilogue 0 (x 0) (x 1) (x 2)) ]
    let c0 : State :=
      { pc := 0x2000, mopsOptionA := false, mem := cpyMem
        regs := ((RegFile.zero.set (x 0) 0x5000).set (x 1) 0x3000).set
          (x 2) 200
        flags := mopsAllFlags }
    let c1 := mopsRunN 1 c0
    let c2 := mopsRunN 2 c0
    let c3 := mopsRunN 3 c0
    let setMem := mopsWriteInstrs Memory.zero 0x2000
      [ encode (mopsInstr .set .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .set .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .set .epilogue 0 (x 0) (x 1) (x 2)) ]
    let s0 : State :=
      { pc := 0x2000, mopsOptionA := false, mem := setMem
        regs := ((RegFile.zero.set (x 0) 0x6000).set (x 1) 0x5A).set
          (x 2) 200
        flags := mopsAllFlags }
    let s1 := mopsRunN 1 s0
    let s2 := mopsRunN 2 s0
    let s3 := mopsRunN 3 s0
    let small0 : State :=
      { s0 with
        regs := ((RegFile.zero.set (x 0) 0x6000).set (x 1) 0x5A).set
          (x 2) 36 }
    let small1 := mopsRunN 1 small0
    let small2 := mopsRunN 2 small0
    let small3 := mopsRunN 3 small0
    mopsImplementationCount = 2 ∧
    c1.getReg (x 0) = 0x5040 ∧ c1.getReg (x 1) = 0x3040 ∧
    c1.getReg (x 2) = 136 ∧ c1.flags = { c := true } ∧
    c1.mem.read8 0x5000 = 3 ∧ c1.mem.read8 0x503F = 66 ∧
    c1.mem.read8 0x5040 = 0 ∧
    c2.getReg (x 0) = 0x50C0 ∧ c2.getReg (x 1) = 0x30C0 ∧
    c2.getReg (x 2) = 8 ∧ c2.flags = { c := true } ∧
    c2.mem.read8 0x5040 = 67 ∧ c2.mem.read8 0x50BF = 194 ∧
    c2.mem.read8 0x50C0 = 0 ∧
    c3.getReg (x 0) = 0x50C8 ∧ c3.getReg (x 1) = 0x30C8 ∧
    c3.getReg (x 2) = 0 ∧ c3.flags = { c := true } ∧
    c3.mem.read8 0x50C0 = 195 ∧ c3.mem.read8 0x50C7 = 202 ∧
    s1.getReg (x 0) = 0x6040 ∧ s1.getReg (x 2) = 136 ∧
    s1.flags = { c := true } ∧ s1.mem.read8 0x6000 = 0x5A ∧
    s1.mem.read8 0x6040 = 0 ∧
    s2.getReg (x 0) = 0x60C0 ∧ s2.getReg (x 2) = 8 ∧
    s2.flags = { c := true } ∧ s2.mem.read8 0x6040 = 0x5A ∧
    s2.mem.read8 0x60C0 = 0 ∧
    s3.getReg (x 0) = 0x60C8 ∧ s3.getReg (x 2) = 0 ∧
    s3.flags = { c := true } ∧ s3.mem.read8 0x60C7 = 0x5A ∧
    s3.mem.read8 0x60C8 = 0 ∧
    small1.getReg (x 0) = 0x6024 ∧ small1.getReg (x 2) = 0 ∧
    small1.flags = { c := true } ∧ small1.mem.read8 0x6023 = 0x5A ∧
    small2.getReg (x 0) = 0x6024 ∧ small2.getReg (x 2) = 0 ∧
    small2.flags = { c := true } ∧
    small3.getReg (x 0) = 0x6024 ∧ small3.getReg (x 2) = 0 ∧
    small3.flags = { c := true } ∧ small3.mem.read8 0x6024 = 0 := by
  native_decide

theorem mops_option_b_backward_cpy_stages :
    let srcB := mopsFillMem 0x4000 220 Memory.zero
    let bcode := mopsWriteInstrs srcB 0x2000
      [ encode (mopsInstr .cpy .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr .cpy .epilogue 0 (x 0) (x 1) (x 2)) ]
    let b0 : State :=
      { pc := 0x2000, mopsOptionA := false, mem := bcode
        regs := ((RegFile.zero.set (x 0) 0x4004).set (x 1) 0x4000).set
          (x 2) 200 }
    let b1 := mopsRunN 1 b0
    let b2 := mopsRunN 2 b0
    let b3 := mopsRunN 3 b0
    b1.getReg (x 0) = 0x408C ∧ b1.getReg (x 1) = 0x4088 ∧
    b1.getReg (x 2) = 136 ∧ b1.flags = { n := true, c := true } ∧
    b1.mem.read8 0x4004 = 7 ∧
    b1.mem.read8 0x40CB = (srcB.read8 0x40C7) ∧
    b2.getReg (x 0) = 0x400C ∧ b2.getReg (x 1) = 0x4008 ∧
    b2.getReg (x 2) = 8 ∧ b2.flags = { n := true, c := true } ∧
    b2.mem.read8 0x400C = (srcB.read8 0x4008) ∧
    b3.getReg (x 0) = 0x4004 ∧ b3.getReg (x 1) = 0x4000 ∧
    b3.getReg (x 2) = 0 ∧ b3.flags = { n := true, c := true } ∧
    b3.mem.read8 0x4004 = 3 ∧ b3.mem.read8 0x4040 = 63 ∧
    b3.mem.read8 0x408C = 139 ∧ b3.mem.read8 0x40C8 = 199 ∧
    b3.mem.read8 0x40CB = 202 := by
  native_decide

theorem mops_option_b_faults_and_mismatch_iss :
    let tabMain := mopsMmuTables4 (mopsMmuLeafUser 0x8000)
      (mopsMmuLeafUser 0x9000) (mopsMmuLeafUser 0xA000) 0
    let dataMain := mopsFillMem 0x8FF0 64 (mopsFillMem 0x9000 64 tabMain)
    let rMainB := mopsMmuRun
      (mopsMmuStateB .cpyf .main 0 0x5FF0 0x3FF0 128 { c := true } dataMain)
    let tabSet := mopsMmuTables4 0 0 (mopsMmuLeafUser 0xA000) 0
    let rSetB := mopsMmuRun
      (mopsMmuStateB .set .main 0 0x5FF0 0x5A 128 { c := true } tabSet)
    let rAlignB := mopsSysRun
      (mopsSysStateB .setg .main 0 (x 0) (x 1) (x 2) 0x5004 0x5A 16
        { c := true })
    let rWrongB := mopsSysRun
      (mopsSysStateB .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000 16 {})
    let rMalformedB := mopsSysRun
      (mopsSysStateB .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000
        ((0 : UInt64) - 16) { c := true })
    let rMalformedSetB := mopsSysRun
      (mopsSysStateB .set .main 0 (x 0) (x 1) (x 2) 0x5000 0x5A
        ((0 : UInt64) - 16) { c := true })
    let rZeroB := mopsSysRun
      (mopsSysStateB .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000 0 {})
    let rValidMainB := mopsSysRun
      (mopsSysStateB .cpyf .main 0 (x 0) (x 1) (x 2) 0x5000 0x3000 128
        { c := true })
    rMainB.sys.esrEl1 = 0x90000044 ∧ rMainB.sys.farEl1 = 0x6000 ∧
    rMainB.cpu.pc = 0x500200 ∧
    rMainB.cpu.getReg (x 0) = 0x6000 ∧
    rMainB.cpu.getReg (x 1) = 0x4000 ∧
    rMainB.cpu.getReg (x 2) = 112 ∧
    rMainB.cpu.flags = { c := true } ∧
    rMainB.cpu.mem.read8 0xAFF0 = 3 ∧ rMainB.cpu.mem.read8 0xB000 = 0 ∧
    rSetB.sys.esrEl1 = 0x90000044 ∧ rSetB.sys.farEl1 = 0x6000 ∧
    rSetB.cpu.pc = 0x500200 ∧
    rSetB.cpu.getReg (x 0) = 0x6000 ∧
    rSetB.cpu.getReg (x 2) = 112 ∧
    rSetB.cpu.flags = { c := true } ∧
    rSetB.cpu.mem.read8 0xAFF0 = 0x5A ∧ rSetB.cpu.mem.read8 0xB000 = 0 ∧
    rAlignB.sys.esrEl1 = 0x90000061 ∧ rAlignB.sys.farEl1 = 0x5004 ∧
    rAlignB.cpu.pc = 0x400200 ∧
    rWrongB.sys.esrEl1 = 0x9E020022 ∧ rWrongB.cpu.pc = 0x400200 ∧
    rWrongB.cpu.getReg (x 2) = 16 ∧
    rMalformedB.sys.esrEl1 = 0x9E000022 ∧
    rMalformedSetB.sys.esrEl1 = 0x9F000022 ∧
    rZeroB.sys.esrEl1 = 0 ∧ rZeroB.cpu.pc = 0x2004 ∧
    rZeroB.cpu.getReg (x 0) = 0x5000 ∧
    rZeroB.cpu.getReg (x 1) = 0x3000 ∧
    rZeroB.cpu.getReg (x 2) = 0 ∧ rZeroB.cpu.flags = {} ∧
    rValidMainB.sys.esrEl1 = 0 ∧ rValidMainB.cpu.pc = 0x2004 ∧
    rValidMainB.cpu.getReg (x 0) = 0x5080 ∧
    rValidMainB.cpu.getReg (x 1) = 0x3080 ∧
    rValidMainB.cpu.getReg (x 2) = 0 ∧
    rValidMainB.cpu.flags = { c := true } := by
  native_decide

theorem mops_option_b_guest_stage2_translation :
    let tables := mopsGuestTables
      (0x5000 ||| 0x443) (0x8000 ||| 0x443)
      (0x6000 ||| 0x443) (0x7000 ||| 0x443)
      (0x9000 ||| 0x403) (0xA000 ||| 0x403) 0 (0xB000 ||| 0x403)
    let mem := mopsFillMem 0x9000 16 tables
    let v0 := mopsGuestState mem .cpyf .prologue 0 0x5000 0x3000 16
    let v0B := { v0 with host := { v0.host with cpu := mopsOptionBState v0.host.cpu } }
    let v1 := mopsGuestStep v0B
    v1.host.cpu.pc = 0x400004 ∧
    v1.host.sys.currentEl = .el1 ∧ v1.el2.inGuest = true ∧
    v1.host.cpu.getReg (x 0) = 0x5010 ∧
    v1.host.cpu.getReg (x 1) = 0x3010 ∧
    v1.host.cpu.getReg (x 2) = 0 ∧
    v1.host.cpu.flags = { c := true } ∧
    v1.host.cpu.mem.read8 0xA000 = 3 ∧
    v1.host.cpu.mem.read8 0x5000 = 0 ∧
    v1.vstlb.entries.length = 2 := by
  native_decide

/-! FEAT_MOPS non-temporal/cache timing model: deterministic 4-set,
    64-byte-line cache with temporal allocation, non-temporal no-allocate
    reads, non-temporal store bypass/invalidate, hit/miss/eviction and
    non-temporal access counters across pure, MMU and guest paths. -/

def mopsCacheValidLines (c : MopsCacheState) : Nat :=
  (c.lines.filter (fun l => l.valid)).length

def mopsCacheSetProg (optionA : Bool) (options : UInt32)
    (cache : MopsCacheState) : State :=
  { pc := 0x2000, mopsOptionA := optionA, mopsCache := cache
    mem := mopsWriteInstrs Memory.zero 0x2000
      [ encode (mopsInstr .set .prologue options (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) 0x6000).set (x 1) 0x5A).set (x 2) 64 }

def mopsCacheCpyProg (options : UInt32) (dst : UInt64)
    (cache : MopsCacheState) : State :=
  { pc := 0x2000, mopsCache := cache
    mem := mopsWriteInstrs (mopsFillMem 0x3040 64 Memory.zero) 0x2000
      [ encode (mopsInstr .cpyf .prologue options (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) dst).set (x 1) 0x3040).set (x 2) 64 }

theorem mops_nontemporal_set_cache_timing :
    let t1 := mopsRunN 1 (mopsCacheSetProg true 0 {})
    let t2 := mopsRunN 1 (mopsCacheSetProg true 0 t1.mopsCache)
    let nt1 := mopsRunN 1 (mopsCacheSetProg true mopsSetNtBit {})
    let nt2 := mopsRunN 1 (mopsCacheSetProg true mopsSetNtBit nt1.mopsCache)
    let pre := mopsRunN 1 (mopsCacheSetProg true 0 {})
    let inv := mopsRunN 1
      (mopsCacheSetProg true mopsSetNtBit pre.mopsCache)
    let inv2 := mopsRunN 1
      (mopsCacheSetProg true mopsSetNtBit inv.mopsCache)
    let b1 := mopsRunN 1 (mopsCacheSetProg false 0 {})
    let b2 := mopsRunN 1 (mopsCacheSetProg false 0 b1.mopsCache)
    mopsCacheLineBytes = 64 ∧ mopsCacheSets = 4 ∧
    t1.mopsCache.hits = 0 ∧ t1.mopsCache.misses = 1 ∧
    t1.mopsCache.evictions = 0 ∧ mopsCacheValidLines t1.mopsCache = 1 ∧
    t2.mopsCache.hits = 1 ∧ t2.mopsCache.misses = 1 ∧
    mopsCacheValidLines t2.mopsCache = 1 ∧
    nt1.mopsCache.hits = 0 ∧ nt1.mopsCache.misses = 1 ∧
    nt1.mopsCache.nonTemporalWrites = 1 ∧
    mopsCacheValidLines nt1.mopsCache = 0 ∧
    nt2.mopsCache.hits = 0 ∧ nt2.mopsCache.misses = 2 ∧
    nt2.mopsCache.nonTemporalWrites = 2 ∧
    mopsCacheValidLines nt2.mopsCache = 0 ∧
    pre.mopsCache.misses = 1 ∧ mopsCacheValidLines pre.mopsCache = 1 ∧
    inv.mopsCache.hits = 1 ∧ inv.mopsCache.misses = 1 ∧
    inv.mopsCache.nonTemporalWrites = 1 ∧
    mopsCacheValidLines inv.mopsCache = 0 ∧
    inv2.mopsCache.hits = 1 ∧ inv2.mopsCache.misses = 2 ∧
    inv2.mopsCache.nonTemporalWrites = 2 ∧
    mopsCacheValidLines inv2.mopsCache = 0 ∧
    b1.mopsCache.hits = 0 ∧ b1.mopsCache.misses = 1 ∧
    b2.mopsCache.hits = 1 ∧ b2.mopsCache.misses = 1 ∧
    mopsCacheValidLines b2.mopsCache = 1 := by
  native_decide

theorem mops_nontemporal_copy_cache_timing :
    let c1 := mopsRunN 1 (mopsCacheCpyProg 0 0x5000 {})
    let c2 := mopsRunN 1 (mopsCacheCpyProg 0 0x5000 c1.mopsCache)
    let rnt1 := mopsRunN 1 (mopsCacheCpyProg mopsCpyReadNtBit 0x5000 {})
    let rnt2 := mopsRunN 1
      (mopsCacheCpyProg mopsCpyReadNtBit 0x5000 rnt1.mopsCache)
    let wnt1 := mopsRunN 1 (mopsCacheCpyProg mopsCpyWriteNtBit 0x5000 {})
    let wnt2 := mopsRunN 1
      (mopsCacheCpyProg mopsCpyWriteNtBit 0x5000 wnt1.mopsCache)
    let conf := mopsRunN 1 (mopsCacheCpyProg 0 0x5040 {})
    c1.mopsCache.hits = 0 ∧ c1.mopsCache.misses = 2 ∧
    c1.mopsCache.nonTemporalReads = 0 ∧
    mopsCacheValidLines c1.mopsCache = 2 ∧
    c2.mopsCache.hits = 2 ∧ c2.mopsCache.misses = 2 ∧
    mopsCacheValidLines c2.mopsCache = 2 ∧
    rnt1.mopsCache.hits = 0 ∧ rnt1.mopsCache.misses = 2 ∧
    rnt1.mopsCache.nonTemporalReads = 1 ∧
    mopsCacheValidLines rnt1.mopsCache = 1 ∧
    rnt2.mopsCache.hits = 1 ∧ rnt2.mopsCache.misses = 3 ∧
    rnt2.mopsCache.nonTemporalReads = 2 ∧
    mopsCacheValidLines rnt2.mopsCache = 1 ∧
    wnt1.mopsCache.hits = 0 ∧ wnt1.mopsCache.misses = 2 ∧
    wnt1.mopsCache.nonTemporalWrites = 1 ∧
    mopsCacheValidLines wnt1.mopsCache = 1 ∧
    wnt2.mopsCache.hits = 1 ∧ wnt2.mopsCache.misses = 3 ∧
    wnt2.mopsCache.nonTemporalWrites = 2 ∧
    mopsCacheValidLines wnt2.mopsCache = 1 ∧
    conf.mopsCache.misses = 2 ∧ conf.mopsCache.evictions = 1 ∧
    mopsCacheValidLines conf.mopsCache = 1 := by
  native_decide

theorem mops_nontemporal_mmu_and_guest_cache_timing :
    let mmuTab := mopsMmuTables4 0 0 (mopsMmuLeafUser 0xA000) 0
    let mmuT := mopsMmuRun
      (mopsMmuState .set .prologue 0 0x5000 0x5A 16 {} mmuTab)
    let mmuNt := mopsMmuRun
      (mopsMmuState .set .prologue mopsSetNtBit 0x5000 0x5A 16 {} mmuTab)
    let gtab := mopsGuestTables
      (0x5000 ||| 0x443) (0x8000 ||| 0x443)
      (0x6000 ||| 0x443) (0x7000 ||| 0x443)
      (0x9000 ||| 0x403) (0xA000 ||| 0x403) 0 (0xB000 ||| 0x403)
    let gT := mopsGuestStep
      (mopsGuestState gtab .set .prologue 0 0x5000 0x5A 16)
    let gNt := mopsGuestStep
      (mopsGuestState gtab .set .prologue mopsSetNtBit 0x5000 0x5A 16)
    mmuT.cpu.mopsCache.hits = 0 ∧ mmuT.cpu.mopsCache.misses = 1 ∧
    mopsCacheValidLines mmuT.cpu.mopsCache = 1 ∧
    mmuNt.cpu.mopsCache.hits = 0 ∧ mmuNt.cpu.mopsCache.misses = 1 ∧
    mmuNt.cpu.mopsCache.nonTemporalWrites = 1 ∧
    mopsCacheValidLines mmuNt.cpu.mopsCache = 0 ∧
    mopsCacheValidLines gT.host.cpu.mopsCache = 1 ∧
    gT.host.cpu.mopsCache.misses = 1 ∧
    mopsCacheValidLines gNt.host.cpu.mopsCache = 0 ∧
    gNt.host.cpu.mopsCache.misses = 1 ∧
    gNt.host.cpu.mopsCache.nonTemporalWrites = 1 := by
  native_decide
