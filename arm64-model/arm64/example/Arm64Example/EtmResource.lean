-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def trcR (kind : TrcRegKind) (n : UInt32) : SysRegId :=
  .mpamVpm (kind.slot n)
/-! ETMv4 resource selectors, sequencer, implementation-specific,
    counters and start/stop comparator control registers: encodings,
    decode/encode round trips, writable masks, per-index storage and
    MSR/MRS execution/traps. -/
def etmResourceRegs : List (SysRegId × UInt32) :=
  [ (trcR .rsel 2, 0xD5311200)
  , (trcR .rsel 3, 0xD5311300)
  , (trcR .rsel 4, 0xD5311400)
  , (trcR .rsel 5, 0xD5311500)
  , (trcR .rsel 6, 0xD5311600)
  , (trcR .rsel 7, 0xD5311700)
  , (trcR .rsel 8, 0xD5311800)
  , (trcR .rsel 9, 0xD5311900)
  , (trcR .rsel 10, 0xD5311A00)
  , (trcR .rsel 11, 0xD5311B00)
  , (trcR .rsel 12, 0xD5311C00)
  , (trcR .rsel 13, 0xD5311D00)
  , (trcR .rsel 14, 0xD5311E00)
  , (trcR .rsel 15, 0xD5311F00)
  , (trcR .rsel 16, 0xD5311020)
  , (trcR .rsel 17, 0xD5311120)
  , (trcR .rsel 18, 0xD5311220)
  , (trcR .rsel 19, 0xD5311320)
  , (trcR .rsel 20, 0xD5311420)
  , (trcR .rsel 21, 0xD5311520)
  , (trcR .rsel 22, 0xD5311620)
  , (trcR .rsel 23, 0xD5311720)
  , (trcR .rsel 24, 0xD5311820)
  , (trcR .rsel 25, 0xD5311920)
  , (trcR .rsel 26, 0xD5311A20)
  , (trcR .rsel 27, 0xD5311B20)
  , (trcR .rsel 28, 0xD5311C20)
  , (trcR .rsel 29, 0xD5311D20)
  , (trcR .rsel 30, 0xD5311E20)
  , (trcR .rsel 31, 0xD5311F20)
  , (trcR .ssccr 0, 0xD5311040)
  , (trcR .ssccr 1, 0xD5311140)
  , (trcR .ssccr 2, 0xD5311240)
  , (trcR .ssccr 3, 0xD5311340)
  , (trcR .ssccr 4, 0xD5311440)
  , (trcR .ssccr 5, 0xD5311540)
  , (trcR .ssccr 6, 0xD5311640)
  , (trcR .ssccr 7, 0xD5311740)
  , (trcR .sscsr 0, 0xD5311840)
  , (trcR .sscsr 1, 0xD5311940)
  , (trcR .sscsr 2, 0xD5311A40)
  , (trcR .sscsr 3, 0xD5311B40)
  , (trcR .sscsr 4, 0xD5311C40)
  , (trcR .sscsr 5, 0xD5311D40)
  , (trcR .sscsr 6, 0xD5311E40)
  , (trcR .sscsr 7, 0xD5311F40)
  , (trcR .sspcicr 0, 0xD5311060)
  , (trcR .sspcicr 1, 0xD5311160)
  , (trcR .sspcicr 2, 0xD5311260)
  , (trcR .sspcicr 3, 0xD5311360)
  , (trcR .sspcicr 4, 0xD5311460)
  , (trcR .sspcicr 5, 0xD5311560)
  , (trcR .sspcicr 6, 0xD5311660)
  , (trcR .sspcicr 7, 0xD5311760)
  , (trcR .seqevr 0, 0xD5310080)
  , (trcR .seqevr 1, 0xD5310180)
  , (trcR .seqevr 2, 0xD5310280)
  , (.trcSeqrstevr, 0xD5310680)
  , (.trcSeqstr, 0xD5310780)
  , (trcR .imspec 0, 0xD53100E0)
  , (trcR .imspec 1, 0xD53101E0)
  , (trcR .imspec 2, 0xD53102E0)
  , (trcR .imspec 3, 0xD53103E0)
  , (trcR .imspec 4, 0xD53104E0)
  , (trcR .imspec 5, 0xD53105E0)
  , (trcR .imspec 6, 0xD53106E0)
  , (trcR .imspec 7, 0xD53107E0)
  , (trcR .cntrldvr 0, 0xD53100A0)
  , (trcR .cntrldvr 1, 0xD53101A0)
  , (trcR .cntrldvr 2, 0xD53102A0)
  , (trcR .cntrldvr 3, 0xD53103A0)
  , (trcR .cntctlr 0, 0xD53104A0)
  , (trcR .cntctlr 1, 0xD53105A0)
  , (trcR .cntctlr 2, 0xD53106A0)
  , (trcR .cntctlr 3, 0xD53107A0)
  , (trcR .cntvr 0, 0xD53108A0)
  , (trcR .cntvr 1, 0xD53109A0)
  , (trcR .cntvr 2, 0xD5310AA0)
  , (trcR .cntvr 3, 0xD5310BA0)
  ]
theorem etm_resource_encodings :
    etmResourceRegs.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (sysRegClass p.1 = .el1)) = true ∧
    encode (.msr (trcR .rsel 2) (x 1)) = 0xD5111201 ∧
    decode? 0xD5111201 = some (.msr (trcR .rsel 2) (x 1)) ∧
    encode (.msr (trcR .cntctlr 1) (x 1)) = 0xD51105A1 ∧
    decode? 0xD51105A1 = some (.msr (trcR .cntctlr 1) (x 1)) := by
  decide +kernel

theorem etm_resource_masks_and_storage :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 (trcR .rsel 2) 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m1 (trcR .rsel 31) 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m2 (trcR .ssccr 7) 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m3 (trcR .sscsr 7) 0xFFFFFFFFFFFFFFFF
    let m5 := writeSysReg m4 (trcR .sspcicr 7) 0xFFFFFFFFFFFFFFFF
    let m6 := writeSysReg m5 (trcR .seqevr 2) 0xFFFFFFFFFFFFFFFF
    let m7 := writeSysReg m6 .trcSeqrstevr 0xFFFFFFFFFFFFFFFF
    let m8 := writeSysReg m7 .trcSeqstr 0xFFFFFFFFFFFFFFFF
    let m9 := writeSysReg m8 (trcR .imspec 7) 0xFFFFFFFFFFFFFFFF
    let m10 := writeSysReg m9 (trcR .cntrldvr 3) 0xFFFFFFFFFFFFFFFF
    let m11 := writeSysReg m10 (trcR .cntctlr 3) 0xFFFFFFFFFFFFFFFF
    let m12 := writeSysReg m11 (trcR .cntvr 3) 0xFFFFFFFFFFFFFFFF
    trcRsctlrMask = 0x003FFFFF ∧
    trcSsccrMask = 0x01FFFFFF ∧
    trcSscsrMask = 0xFFFFFFFF ∧
    trcSspcicrMask = 0xFF ∧
    trcSeqevrMask = 0xFFFFFFFF ∧
    trcSeqrstevrMask = 0xFFFFFFFF ∧
    trcSeqstrMask = 0xFFFFFFFF ∧
    trcImspecMask = 0xFFFFFFFF ∧
    trcCntrldvrMask = 0xFFFFFFFF ∧
    trcCntctlrMask = 0x0003FFFF ∧
    trcCntvrMask = 0xFFFFFFFF ∧
    readSysReg m0 (trcR .rsel 2) = 0 ∧
    readSysReg m0 (trcR .cntctlr 1) = 0 ∧
    readSysReg m1 (trcR .rsel 2) = 0x003FFFFF ∧
    readSysReg m2 (trcR .rsel 31) = 0x003FFFFF ∧
    readSysReg m2 (trcR .rsel 2) = 0x003FFFFF ∧
    readSysReg m3 (trcR .ssccr 7) = 0x01FFFFFF ∧
    readSysReg m4 (trcR .sscsr 7) = 0xFFFFFFFF ∧
    readSysReg m5 (trcR .sspcicr 7) = 0xFF ∧
    readSysReg m6 (trcR .seqevr 2) = 0xFFFFFFFF ∧
    readSysReg m7 .trcSeqrstevr = 0xFFFFFFFF ∧
    readSysReg m8 .trcSeqstr = 0xFFFFFFFF ∧
    readSysReg m9 (trcR .imspec 7) = 0xFFFFFFFF ∧
    readSysReg m10 (trcR .cntrldvr 3) = 0xFFFFFFFF ∧
    readSysReg m11 (trcR .cntctlr 3) = 0x0003FFFF ∧
    readSysReg m12 (trcR .cntvr 3) = 0xFFFFFFFF ∧
    (writeSysReg (writeSysReg m0 (trcR .cntctlr 1) 0x123456789)
      (trcR .cntctlr 2) 0x7ABCDEF01).trc.regs.getD (TrcRegKind.cntctlr.slot 1).toNat 0 = 0x16789 ∧
    (writeSysReg (writeSysReg m0 (trcR .cntctlr 1) 0x123456789)
      (trcR .cntctlr 2) 0x7ABCDEF01).trc.regs.getD (TrcRegKind.cntctlr.slot 2).toNat 0 = 0x1EF01 := by
  native_decide

def etmResourceProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr (trcR .rsel 2) (x 1)))
  let m := m.write32 0x2004 (encode (.mrs (x 2) (trcR .rsel 2)))
  let m := m.write32 0x2008 (encode (.msr (trcR .cntctlr 1) (x 1)))
  let m := m.write32 0x200C (encode (.mrs (x 3) (trcR .cntctlr 1)))
  let m := m.write32 0x2010 (encode (.msr .trcSeqrstevr (x 1)))
  m.write32 0x2014 (encode (.mrs (x 4) .trcSeqrstevr))

def etmResourceSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => etmResourceSteps n m'
      | _ => m

def etmResourceExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := etmResourceProgram,
             regs := RegFile.zero.set (x 1) 0xFFFFFFFFFFFFFFFF }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

def etmResourceTrapState (el : ExceptionLevel) (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem etm_resource_execution_and_traps :
    let r := etmResourceSteps 6 etmResourceExecState
    let rEl0 := match stepSystemWithSysRegs
      (etmResourceTrapState .el0 (.mrs (x 0) (trcR .rsel 2))) with
      | .running m => m | _ => {}
    let rEl2 := match stepSystemWithSysRegs
      (etmResourceTrapState .el2 (.mrs (x 0) .trcSeqrstevr)) with
      | .running m => m | _ => {}
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 2) = 0x003FFFFF ∧
    r.cpu.getReg (x 3) = 0x0003FFFF ∧
    r.cpu.getReg (x 4) = 0xFFFFFFFF ∧
    r.trc.regs.getD (TrcRegKind.rsel.slot 2).toNat 0 = 0x003FFFFF ∧
    r.trc.regs.getD (TrcRegKind.cntctlr.slot 1).toNat 0 = 0x0003FFFF ∧
    r.trc.seqrstevr = 0xFFFFFFFF ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap (trcR .rsel 2) false (x 0) ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x2004 ∧
    rEl2.cpu.getReg (x 0) = 0 := by
  native_decide
