-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SYSREG128 / FEAT_D128 PAR_EL1 128-bit view: MRRS/MSRR
    encodings and storage, 64-bit access preserving the high word, FGT
    HFGRTR_EL2/HFGWTR_EL2 bit 27, HCRX_EL2.D128En and SCR_EL3.D128En EL1
    traps, EL2 EL3 traps, EL0 undefined behavior, and D128 AT result
    formatting with the D128 bit and PA[55:12] in the high word. -/

def par128State (el : ExceptionLevel) (w : UInt32) (x2 x3 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) (hcrx : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := (RegFile.zero.set (x 2) x2).set (x 3) x3
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def par128Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem par_el1_d128_encodings_and_storage :
    encode (.mrs (x 0) .parEl1 true) = 0xD5787400 ∧
    encode (.msr .parEl1 (x 2) true) = 0xD5587402 ∧
    decode? 0xD5787400 = some (.mrs (x 0) .parEl1 true) ∧
    decode? 0xD5587402 = some (.msr .parEl1 (x 2) true) ∧
    decode? 0xD5787401 = none ∧
    decode? 0xD5587403 = none ∧
    parEl1D128Bit = 1 ∧
    isSysReg128Supported .parEl1 = true ∧
    fgtReadBit? .parEl1 = some 27 ∧
    fgtWriteBit? .parEl1 = some 27 ∧
    let w := par128Run (par128State .el3
      (encode (.msr .parEl1 (x 2) true))
      0x1122334455667788 0x00ABCDEFFEDCBA99)
    let base := par128State .el3 (encode (.mrs (x 4) .parEl1 true))
    let st := { base with sys := { base.sys with
      fgt2 := { base.sys.fgt2 with parEl1 := 0x1122334455667788 } } }
    let st := { st with sys128 := { base.sys128 with
      parEl1Hi := 0x00ABCDEFFEDCBA99 } }
    let r := par128Run st
    let lowOnly := writeSysReg
      { ({} : MachineState) with sys128 := { parEl1Hi := 0x00CD0000 } }
      .parEl1 0x123456789ABCDEF0
    w.sys.fgt2.parEl1 = 0x1122334455667788 ∧
    w.sys128.parEl1Hi = 0x00ABCDEFFEDCBA99 ∧
    w.cpu.pc = 0x2004 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.getReg (x 4) = 0x1122334455667788 ∧
    r.cpu.getReg (x 5) = 0x00ABCDEFFEDCBA99 ∧
    readSysReg lowOnly .parEl1 = 0x123456789ABCDEF0 ∧
    lowOnly.sys128.parEl1Hi = 0x00CD0000 := by
  native_decide

theorem par_el1_d128_traps :
    let en := scrD128enBit ||| scrHxenBit
    let rEl0 := par128Run (par128State .el0
      (encode (.mrs (x 4) .parEl1 true)))
    let base := par128State .el1 (encode (.mrs (x 4) .parEl1 true))
      (scr := en) (hcrx := hcrxD128enBit)
    let base := { base with sys := { base.sys with
      fgt2 := { base.sys.fgt2 with parEl1 := 0x4444 } } }
    let base := { base with sys128 := { base.sys128 with
      parEl1Hi := 0x00550000 } }
    let rEl1Ok := par128Run base
    let rNoHcrx := par128Run (par128State .el1
      (encode (.mrs (x 4) .parEl1 true)) (scr := en) (hcrx := 0))
    let rNoD128 := par128Run (par128State .el1
      (encode (.msr .parEl1 (x 2) true)) 0x55 0x66
      (scr := scrHxenBit) (hcrx := hcrxD128enBit))
    let rFgtR := par128Run (par128State .el1
      (encode (.mrs (x 4) .parEl1 true))
      (scr := en ||| scrFgtenBit) (hcrx := hcrxD128enBit)
      (hfgrtr := (1 : UInt64) <<< 27))
    let rFgtW := par128Run (par128State .el1
      (encode (.msr .parEl1 (x 2) true)) 0x55 0x66
      (scr := en ||| scrFgtenBit) (hcrx := hcrxD128enBit)
      (hfgwtr := (1 : UInt64) <<< 27))
    let rEl2Ok := par128Run (par128State .el2
      (encode (.msr .parEl1 (x 2) true)) 0x7777 0x00880000
      (scr := scrD128enBit))
    let rEl2NoD128 := par128Run (par128State .el2
      (encode (.mrs (x 4) .parEl1 true)))
    let rEl3Ok := par128Run (par128State .el3
      (encode (.msr .parEl1 (x 2) true)) 0x9999 0x00AA0000)
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ok.sys.currentEl = .el1 ∧ rEl1Ok.cpu.pc = 0x2004 ∧
    rEl1Ok.cpu.getReg (x 4) = 0x4444 ∧
    rEl1Ok.cpu.getReg (x 5) = 0x00550000 ∧
    rNoHcrx.sys.currentEl = .el2 ∧ rNoHcrx.cpu.pc = 0x800400 ∧
    rNoHcrx.sys.esrEl2 = esrForSysReg128Trap .parEl1 false (x 4) ∧
    rNoD128.sys.currentEl = .el3 ∧ rNoD128.cpu.pc = 0x600400 ∧
    rNoD128.sys.esrEl3 = esrForSysReg128Trap .parEl1 true (x 2) ∧
    rFgtR.sys.currentEl = .el2 ∧ rFgtR.cpu.pc = 0x800400 ∧
    rFgtR.sys.esrEl2 = esrForSysReg128Trap .parEl1 false (x 4) ∧
    rFgtW.sys.currentEl = .el2 ∧ rFgtW.cpu.pc = 0x800400 ∧
    rFgtW.sys.esrEl2 = esrForSysReg128Trap .parEl1 true (x 2) ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ok.sys.fgt2.parEl1 = 0x7777 ∧
    rEl2Ok.sys128.parEl1Hi = 0x00880000 ∧
    rEl2NoD128.sys.currentEl = .el3 ∧ rEl2NoD128.cpu.pc = 0x600400 ∧
    rEl2NoD128.sys.esrEl3 = esrForSysReg128Trap .parEl1 false (x 4) ∧
    rEl3Ok.sys.currentEl = .el3 ∧ rEl3Ok.cpu.pc = 0x2004 ∧
    rEl3Ok.sys.fgt2.parEl1 = 0x9999 ∧
    rEl3Ok.sys128.parEl1Hi = 0x00AA0000 := by
  native_decide

def par128WriteDesc (mem : Memory) (addr lo hi : UInt64) : Memory :=
  (mem.write64 addr lo).write64 (addr + 8) hi

def par128LeafLo (pa : UInt64) : UInt64 :=
  (pa &&& 0x00FFFFFFFFFFFFFF) ||| 0x401

def par128D128Tree4k (leafHi : UInt64) (leafPa : UInt64) : Memory :=
  let mem := Memory.zero
  let mem := par128WriteDesc mem 0x10000 0x11001 0
  let mem := par128WriteDesc mem 0x11000 0x12001 0
  let mem := par128WriteDesc mem 0x12000 0x13001 0
  let mem := par128WriteDesc mem 0x13000 0x14001 0
  par128WriteDesc mem (0x14000 + 16) (par128LeafLo leafPa) leafHi

def par128AtInstr (op : AtOp) (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.atOp op rt)))

def par128AtD128State (tree : Memory) (hi : UInt64 := 0) : MachineState :=
  let mem := (tree.write32 0x400000 (encode (par128AtInstr .s1e1r (x 1)))).write32
    0x400004 (encode .nop)
  { cpu := { pc := 0x400000, mem := mem,
             regs := RegFile.zero.set (x 1) 0x1000 }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x10000,
             tcrEl1 := 0x50010, mairEl1 := 0x44,
             scrEl3 := scrTcr2enBit ||| scrHxenBit ||| scrPienBit,
             hcrxEl2 := hcrxTcr2enBit,
             fgt2 := { s1pie :=
               { tcr2El1 := tcr2D128Bit, pirEl1 := 0xC, pire0El1 := 0xC } } }
    sys128 := { parEl1Hi := hi } }

def par128NormalTree (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  mem.write64 0x4008 leaf

def par128AtNormalState (hi : UInt64) : MachineState :=
  let mem := (par128NormalTree 0x8403).write32 0x400000
    (encode (par128AtInstr .s1e1r (x 1)))
  let mem := mem.write32 0x400004 (encode .nop)
  { cpu := { pc := 0x400000, mem := mem,
             regs := RegFile.zero.set (x 1) 0x1234 }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000,
             mairEl1 := 0x44 }
    sys128 := { parEl1Hi := hi } }

theorem par_el1_d128_at_result_format :
    let ok := par128Run (par128AtD128State (par128D128Tree4k 0 0x8000) 0x1234)
    let fault := par128Run (par128AtD128State Memory.zero 0x1234)
    let normal := par128Run (par128AtNormalState 0x1234)
    ok.sys.currentEl = .el1 ∧ ok.cpu.pc = 0x400004 ∧
    ok.sys128.parEl1Hi = 0x8001 ∧
    ok.sys.fgt2.parEl1 = 0x4400000000000900 ∧
    fault.sys.currentEl = .el1 ∧ fault.cpu.pc = 0x400004 ∧
    fault.sys128.parEl1Hi = 0x1 ∧
    (fault.sys.fgt2.parEl1 &&& 1) = 1 ∧
    normal.sys.currentEl = .el1 ∧ normal.cpu.pc = 0x400004 ∧
    normal.sys128.parEl1Hi = 0 ∧
    normal.sys.fgt2.parEl1 = 0x4400000000008900 := by
  native_decide
