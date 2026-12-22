-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_LS64 / FEAT_LS64_V / FEAT_LS64_ACCDATA: LD64B and ST64B,
    ST64BV and ST64BV0 64-byte atomic loads/stores, ACCDATA_EL1
    MRS/MSR with SCR_EL3.ADEn/HFGRTR/HFGWTR gating, SCTLR_EL1/2.EnALS/
    EnASR/EnAS0 and HCRX_EL2.EnALS/EnASR/EnAS0 / SCR_EL3.EnAS0 enable
    traps reported as OtherInstrTrap (EC=0x0A), and ST64BV0 low-word
    ACCDATA substitution. -/

def ls64InstrSamples : List (Instr × UInt32) :=
  [ (.vFp (.misc (.smeZtOp (.ld64b (x 0) (x 1)))), 0xF83FD020)
  , (.vFp (.misc (.smeZtOp (.ld64b (x 2) (x 3)))), 0xF83FD062)
  , (.vFp (.misc (.smeZtOp (.ld64b (x 22) (x 29)))), 0xF83FD3B6)
  , (.vFp (.misc (.smeZtOp (.st64b (x 0) (x 1)))), 0xF83F9020)
  , (.vFp (.misc (.smeZtOp (.st64b (x 2) (x 3)))), 0xF83F9062)
  , (.vFp (.misc (.smeZtOp (.st64bv (x 0) (x 2) (x 3)))), 0xF820B062)
  , (.vFp (.misc (.smeZtOp (.st64bv (x 4) (x 6) (x 7)))), 0xF824B0E6)
  , (.vFp (.misc (.smeZtOp (.st64bv0 (x 0) (x 2) (x 3)))), 0xF820A062)
  , (.vFp (.misc (.smeZtOp (.st64bv0 (x 4) (x 6) (x 7)))), 0xF824A0E6)
  , (.mrs (x 0) .accdataEl1, 0xD538D0A0)
  , (.msr .accdataEl1 (x 1), 0xD518D0A1)
  ]

theorem ls64_encodings :
    ls64InstrSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0xF83FD021 = none ∧
    decode? 0xF83FD038 = none ∧
    decode? 0xF820B021 = none ∧
    decode? 0xF820A038 = none ∧
    decode? 0xD538D0A0 = some (.mrs (x 0) .accdataEl1) ∧
    decode? 0xD518D0A1 = some (.msr .accdataEl1 (x 1)) := by
  decide +kernel

def ls64Run (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def ls64FillRegs (count : Nat) (first : UInt64) : RegFile :=
  let rec go : Nat → RegFile → RegFile
    | 0, rf => rf
    | n + 1, rf =>
        let rf' := go n rf
        rf'.set (x n) (first + UInt64.ofNat n)
  go count RegFile.zero

def ls64FillWords (mem : Memory) (base : UInt64) (first : UInt64) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | n + 1, m =>
        let m' := go n m
        m'.write64 (base + UInt64.ofNat (8 * n))
          (first + UInt64.ofNat n)
  go 8 mem

theorem ls64_load_store_semantics :
    let word0 : UInt64 := 0x1111222233334444
    let mem0 := ls64FillWords Memory.zero 0x5000 word0
    let ld0 := ls64Run
      { mem := mem0
        regs := ((RegFile.zero.set (x 1) 0x5000).set (x 8) 0xAA) }
      (.vFp (.misc (.smeZtOp (.ld64b (x 0) (x 1)))))
    let ldSp := ls64Run
      { mem := mem0, sp := 0x5000
        regs := (RegFile.zero.set (x 8) 0xAA) }
      (.vFp (.misc (.smeZtOp (.ld64b (x 8) (x 31)))))
    let srcRegs : RegFile := ls64FillRegs 8 0x2000000000000000
    let st0 := ls64Run
      { mem := Memory.zero, regs := (srcRegs.set (x 8) 0x6000) }
      (.vFp (.misc (.smeZtOp (.st64b (x 0) (x 8)))))
    let stv := ls64Run
      { mem := Memory.zero
        regs := (((srcRegs.set (x 8) 0x6000).set (x 2) 0xDEAD)) }
      (.vFp (.misc (.smeZtOp (.st64bv (x 2) (x 0) (x 8)))))
    let stv0 := ls64Run
      { mem := Memory.zero, accdataEl1 := 0xCAFEBABE
        regs := ((((srcRegs.set (x 8) 0x7000).set (x 0)
          0x123456789ABCDEF0))) }
      (.vFp (.misc (.smeZtOp (.st64bv0 (x 2) (x 0) (x 8)))))
    ld0.getReg (x 0) = word0 ∧
    ld0.getReg (x 1) = word0 + 1 ∧
    ld0.getReg (x 2) = word0 + 2 ∧
    ld0.getReg (x 3) = word0 + 3 ∧
    ld0.getReg (x 4) = word0 + 4 ∧
    ld0.getReg (x 5) = word0 + 5 ∧
    ld0.getReg (x 6) = word0 + 6 ∧
    ld0.getReg (x 7) = word0 + 7 ∧
    ld0.getReg (x 8) = 0xAA ∧
    ldSp.getReg (x 8) = word0 ∧
    ldSp.getReg (x 9) = word0 + 1 ∧
    ldSp.getReg (x 15) = word0 + 7 ∧
    st0.mem.read64 0x6000 = 0x2000000000000000 ∧
    st0.mem.read64 0x6008 = 0x2000000000000001 ∧
    st0.mem.read64 0x6038 = 0x2000000000000007 ∧
    stv.getReg (x 2) = 0 ∧
    stv.mem.read64 0x6000 = 0x2000000000000000 ∧
    stv.mem.read64 0x6038 = 0x2000000000000007 ∧
    stv0.getReg (x 2) = 0 ∧
    stv0.mem.read64 0x7000 = 0x12345678CAFEBABE ∧
    stv0.mem.read64 0x7008 = 0x2000000000000001 ∧
    stv0.mem.read64 0x7038 = 0x2000000000000007 := by
  native_decide

theorem ls64_accdata_register :
    encode (.mrs (x 0) .accdataEl1) = 0xD538D0A0 ∧
    encode (.msr .accdataEl1 (x 1)) = 0xD518D0A1 ∧
    readSysReg (writeSysReg ({} : MachineState) .accdataEl1
      0xFFFFFFFFFFFFFFFF) .accdataEl1 = 0xFFFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .accdataEl1
      0x123456789ABCDEF0) .accdataEl1 = 0x9ABCDEF0 ∧
    readSysReg (writeSysReg ({} : MachineState) .scrEl3
      (scrAdenBit ||| scrEnas0Bit)) .scrEl3 = (scrAdenBit ||| scrEnas0Bit) ∧
    scrAdenBit = ((1 : UInt64) <<< 37) ∧
    scrEnas0Bit = ((1 : UInt64) <<< 36) := by
  decide +kernel

abbrev ls64Sys (el : ExceptionLevel) (i : Instr) (regs : RegFile)
    (scr hcr hcrx : UInt64) (sctlr1 sctlr2 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000 (encode i)
             regs := regs }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x400000, vbarEl3 := 0x400000,
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2 } }

def ls64StepSys (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem ls64_enable_traps :
    let iLd := .vFp (.misc (.smeZtOp (.ld64b (x 0) (x 1))))
    let regs := (RegFile.zero.set (x 1) 0x5000)
    let rLdTrap := ls64StepSys
      (ls64Sys .el1 iLd regs scrHxenBit 0 0)
    let rLdOk := ls64StepSys
      (ls64Sys .el1 iLd regs scrHxenBit 0 hcrxEnalsBit)
    let rEl0Trap := ls64StepSys
      (ls64Sys .el0 iLd regs (scrHxenBit ||| scrAdenBit) 0 hcrxEnalsBit 0 0)
    let rEl0HcrxTrap := ls64StepSys
      (ls64Sys .el0 iLd regs (scrHxenBit ||| scrAdenBit) 0 0
        sctlrEnAlsBit 0)
    let rHostTrap := ls64StepSys
      (ls64Sys .el0 iLd regs scrHxenBit (hcrE2hBit ||| hcrTgeBit)
        hcrxEnalsBit 0 0)
    let rHostOk := ls64StepSys
      (ls64Sys .el0 iLd regs 0 (hcrE2hBit ||| hcrTgeBit) 0
        sctlrEnAlsBit sctlrEnAlsBit)
    let iStv := .vFp (.misc (.smeZtOp (.st64bv (x 2) (x 0) (x 1))))
    let rStvTrap := ls64StepSys
      (ls64Sys .el1 iStv regs scrHxenBit 0 0)
    let rStvOk := ls64StepSys
      (ls64Sys .el1 iStv regs scrHxenBit 0 hcrxEnasrBit)
    let iStv0 := .vFp (.misc (.smeZtOp (.st64bv0 (x 2) (x 0) (x 1))))
    let rStv0El2 := ls64StepSys
      (ls64Sys .el1 iStv0 regs (scrHxenBit ||| scrEnas0Bit) 0 0)
    let rStv0El3 := ls64StepSys
      (ls64Sys .el1 iStv0 regs scrHxenBit 0 hcrxEnas0Bit)
    let mStv0Ok :=
      let m0 := ls64Sys .el1 iStv0
        (((RegFile.zero.set (x 0) 0x123456789ABCDEF0).set (x 1) 0x6000).set
          (x 2) 0x99) (scrHxenBit ||| scrEnas0Bit) 0 hcrxEnas0Bit
      { m0 with sys := { m0.sys with
        fgt2 := { accdataEl1 := 0xCAFEBABE } } }
    let rStv0Ok := ls64StepSys mStv0Ok
    rLdTrap.sys.currentEl = .el2 ∧
    rLdTrap.sys.esrEl2 = 0x2A000002 ∧
    rLdTrap.sys.elrEl2 = 0x2000 ∧
    rLdTrap.cpu.pc = 0x400400 ∧
    rLdOk.cpu.pc = 0x2004 ∧ rLdOk.sys.esrEl1 = 0 ∧
    rLdOk.cpu.getReg (x 0) = 0 ∧
    rEl0Trap.sys.currentEl = .el1 ∧
    rEl0Trap.sys.esrEl1 = 0x2A000002 ∧
    rEl0Trap.cpu.pc = 0x400400 ∧
    rEl0HcrxTrap.sys.currentEl = .el2 ∧
    rEl0HcrxTrap.sys.esrEl2 = 0x2A000002 ∧
    rHostTrap.sys.currentEl = .el2 ∧
    rHostTrap.sys.esrEl2 = 0x2A000002 ∧
    rHostOk.cpu.pc = 0x2004 ∧
    rStvTrap.sys.currentEl = .el2 ∧
    rStvTrap.sys.esrEl2 = 0x2A000000 ∧
    rStvOk.cpu.pc = 0x2004 ∧ rStvOk.cpu.getReg (x 2) = 0 ∧
    rStv0El2.sys.currentEl = .el2 ∧
    rStv0El2.sys.esrEl2 = 0x2A000001 ∧
    rStv0El3.sys.currentEl = .el3 ∧
    rStv0El3.sys.esrEl3 = 0x2A000001 ∧
    rStv0Ok.cpu.pc = 0x2004 ∧
    rStv0Ok.cpu.getReg (x 2) = 0 ∧
    rStv0Ok.cpu.mem.read64 0x6000 = 0x12345678CAFEBABE := by
  native_decide

theorem ls64_accdata_system_traps :
    let iMrs := .mrs (x 0) .accdataEl1
    let mOk :=
      let m0 := ls64Sys .el1 iMrs RegFile.zero (scrAdenBit) 0 0
      { m0 with sys := { m0.sys with
        fgt2 := { accdataEl1 := 0x123456789ABCDEF0 } } }
    let rOk := ls64StepSys mOk
    let rEl0 := ls64StepSys
      (ls64Sys .el0 iMrs RegFile.zero (scrAdenBit) 0 0)
    let rEl3 := ls64StepSys
      (ls64Sys .el1 iMrs RegFile.zero 0 0 0)
    let fgt50 : UInt64 := (1 : UInt64) <<< 50
    let mFgt :=
      { (ls64Sys .el1 iMrs RegFile.zero (scrAdenBit ||| scrFgtenBit)
          0 0) with
        sys := { (ls64Sys .el1 iMrs RegFile.zero
          (scrAdenBit ||| scrFgtenBit) 0 0).sys with
          hfgrtrEl2 := fgt50, hfgwtrEl2 := fgt50 } }
    let mNoFgt :=
      ls64Sys .el1 iMrs RegFile.zero (scrAdenBit ||| scrFgtenBit) 0 0
    rOk.cpu.pc = 0x2004 ∧
    rOk.sys.esrEl1 = 0 ∧
    rOk.cpu.getReg (x 0) = 0x9ABCDEF0 ∧
    rEl0.sys.currentEl = .el1 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl3.sys.currentEl = .el3 ∧
    rEl3.sys.esrEl3 = esrForSysRegTrap .accdataEl1 false (x 0) ∧
    sysRegTrapTarget mFgt .accdataEl1 false = .toEl2 ∧
    sysRegTrapTarget mFgt .accdataEl1 true = .toEl2 ∧
    sysRegTrapTarget mNoFgt .accdataEl1 false = .none ∧
    sysRegTrapTarget mNoFgt .accdataEl1 true = .none := by
  native_decide
