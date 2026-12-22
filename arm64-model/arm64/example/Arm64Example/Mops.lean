-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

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

abbrev mopsSetProg (kind : MopsKind) : State :=
  { pc := 0x2000
    mem := mopsWriteInstrs Memory.zero 0x2000
      [ encode (mopsInstr kind .prologue 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr kind .main 0 (x 0) (x 1) (x 2))
      , encode (mopsInstr kind .epilogue 0 (x 0) (x 1) (x 2)) ]
    regs := ((RegFile.zero.set (x 0) 0x6000).set (x 1) 0x5A).set (x 2) 100 }

theorem mops_set_and_setg_semantics :
    let s := mopsRunN 3 (mopsSetProg .set)
    let s1 := mopsRunN 1 (mopsSetProg .set)
    let g := mopsRunN 3 (mopsSetProg .setg)
    s1.getReg (x 0) = 0x6064 ∧
    s1.getReg (x 1) = 0x5A ∧
    s1.getReg (x 2) = (0 : UInt64) - 36 ∧
    s1.flags.c = false ∧
    s.getReg (x 0) = 0x6064 ∧
    s.getReg (x 1) = 0x5A ∧
    s.getReg (x 2) = 0 ∧
    mopsReadBytes s.mem 0x6000 100 = List.replicate 100 90 ∧
    g.getReg (x 0) = 0x6060 ∧
    g.getReg (x 2) = 0 ∧
    g.getMteTag 0x6000 = 10 ∧
    g.getMteTag 0x6050 = 10 ∧
    g.getMteTag 0x6060 = 0 ∧
    g.mem.read8 0x6000 = 90 ∧
    g.mem.read8 0x6060 = 0 ∧
    mopsReadBytes g.mem 0x6000 96 = List.replicate 96 90 := by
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
