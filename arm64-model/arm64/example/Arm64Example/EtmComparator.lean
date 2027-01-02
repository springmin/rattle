-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def trcR (kind : TrcRegKind) (n : UInt32) : SysRegId :=
  .mpamVpm (kind.slot n)
/-! ETMv4 address/data value comparators, context/VMID value
    comparators and comparator context control registers: encodings,
    decode/encode round trips, masks, indexed storage and execution/traps. -/
def etmComparatorRegs : List (SysRegId × UInt32) :=
  [ (trcR .acvr 0, 0xD5312000)
  , (trcR .acvr 1, 0xD5312200)
  , (trcR .acvr 2, 0xD5312400)
  , (trcR .acvr 3, 0xD5312600)
  , (trcR .acvr 4, 0xD5312800)
  , (trcR .acvr 5, 0xD5312A00)
  , (trcR .acvr 6, 0xD5312C00)
  , (trcR .acvr 7, 0xD5312E00)
  , (trcR .acvr 8, 0xD5312020)
  , (trcR .acvr 9, 0xD5312220)
  , (trcR .acvr 10, 0xD5312420)
  , (trcR .acvr 11, 0xD5312620)
  , (trcR .acvr 12, 0xD5312820)
  , (trcR .acvr 13, 0xD5312A20)
  , (trcR .acvr 14, 0xD5312C20)
  , (trcR .acvr 15, 0xD5312E20)
  , (trcR .acatr 0, 0xD5312040)
  , (trcR .acatr 1, 0xD5312240)
  , (trcR .acatr 2, 0xD5312440)
  , (trcR .acatr 3, 0xD5312640)
  , (trcR .acatr 4, 0xD5312840)
  , (trcR .acatr 5, 0xD5312A40)
  , (trcR .acatr 6, 0xD5312C40)
  , (trcR .acatr 7, 0xD5312E40)
  , (trcR .acatr 8, 0xD5312060)
  , (trcR .acatr 9, 0xD5312260)
  , (trcR .acatr 10, 0xD5312460)
  , (trcR .acatr 11, 0xD5312660)
  , (trcR .acatr 12, 0xD5312860)
  , (trcR .acatr 13, 0xD5312A60)
  , (trcR .acatr 14, 0xD5312C60)
  , (trcR .acatr 15, 0xD5312E60)
  , (trcR .dvcvr 0, 0xD5312080)
  , (trcR .dvcvr 1, 0xD5312480)
  , (trcR .dvcvr 2, 0xD5312880)
  , (trcR .dvcvr 3, 0xD5312C80)
  , (trcR .dvcvr 4, 0xD53120A0)
  , (trcR .dvcvr 5, 0xD53124A0)
  , (trcR .dvcvr 6, 0xD53128A0)
  , (trcR .dvcvr 7, 0xD5312CA0)
  , (trcR .dvcmr 0, 0xD53120C0)
  , (trcR .dvcmr 1, 0xD53124C0)
  , (trcR .dvcmr 2, 0xD53128C0)
  , (trcR .dvcmr 3, 0xD5312CC0)
  , (trcR .dvcmr 4, 0xD53120E0)
  , (trcR .dvcmr 5, 0xD53124E0)
  , (trcR .dvcmr 6, 0xD53128E0)
  , (trcR .dvcmr 7, 0xD5312CE0)
  , (trcR .cidcvr 0, 0xD5313000)
  , (trcR .cidcvr 1, 0xD5313200)
  , (trcR .cidcvr 2, 0xD5313400)
  , (trcR .cidcvr 3, 0xD5313600)
  , (trcR .cidcvr 4, 0xD5313800)
  , (trcR .cidcvr 5, 0xD5313A00)
  , (trcR .cidcvr 6, 0xD5313C00)
  , (trcR .cidcvr 7, 0xD5313E00)
  , (trcR .vmidcvr 0, 0xD5313020)
  , (trcR .vmidcvr 1, 0xD5313220)
  , (trcR .vmidcvr 2, 0xD5313420)
  , (trcR .vmidcvr 3, 0xD5313620)
  , (trcR .vmidcvr 4, 0xD5313820)
  , (trcR .vmidcvr 5, 0xD5313A20)
  , (trcR .vmidcvr 6, 0xD5313C20)
  , (trcR .vmidcvr 7, 0xD5313E20)
  , (trcR .cidcctlr 0, 0xD5313040)
  , (trcR .cidcctlr 1, 0xD5313140)
  , (trcR .vmidcctlr 0, 0xD5313240)
  , (trcR .vmidcctlr 1, 0xD5313340)
  ]
theorem etm_comparator_encodings :
    etmComparatorRegs.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (sysRegClass p.1 = .el1)) = true ∧
    encode (.msr (trcR .acvr 8) (x 1)) = 0xD5112021 ∧
    decode? 0xD5112021 = some (.msr (trcR .acvr 8) (x 1)) ∧
    encode (.msr (trcR .acatr 15) (x 1)) = 0xD5112E61 ∧
    decode? 0xD5112E61 = some (.msr (trcR .acatr 15) (x 1)) ∧
    encode (.msr (trcR .vmidcctlr 1) (x 1)) = 0xD5113341 ∧
    decode? 0xD5113341 = some (.msr (trcR .vmidcctlr 1) (x 1)) := by
  decide +kernel

theorem etm_comparator_masks_and_storage :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 (trcR .acvr 15) 0xFFFFFFFFFFFFFFFF
    let m2 := writeSysReg m1 (trcR .acatr 15) 0xFFFFFFFFFFFFFFFF
    let m3 := writeSysReg m2 (trcR .dvcvr 7) 0xFFFFFFFFFFFFFFFF
    let m4 := writeSysReg m3 (trcR .dvcmr 7) 0xFFFFFFFFFFFFFFFF
    let m5 := writeSysReg m4 (trcR .cidcvr 7) 0xFFFFFFFFFFFFFFFF
    let m6 := writeSysReg m5 (trcR .vmidcvr 7) 0xFFFFFFFFFFFFFFFF
    let m7 := writeSysReg m6 (trcR .cidcctlr 1) 0xFFFFFFFFFFFFFFFF
    let m8 := writeSysReg m7 (trcR .vmidcctlr 1) 0xFFFFFFFFFFFFFFFF
    trcAcvrMask = 0xFFFFFFFFFFFFFFFF ∧
    trcAcatrMask = 0x00007FFF ∧
    trcDvcvrMask = 0xFFFFFFFFFFFFFFFF ∧
    trcDvcmrMask = 0xFFFFFFFFFFFFFFFF ∧
    trcCidcvrMask = 0xFFFFFFFF ∧
    trcVmidcvrMask = 0xFFFFFFFF ∧
    trcCidcctlrMask = 0xFFFFFFFF ∧
    trcVmidcctlrMask = 0xFFFFFFFF ∧
    readSysReg m0 (trcR .acvr 0) = 0 ∧
    readSysReg m0 (trcR .cidcctlr 1) = 0 ∧
    readSysReg m1 (trcR .acvr 15) = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg m2 (trcR .acatr 15) = 0x00007FFF ∧
    readSysReg m3 (trcR .dvcvr 7) = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg m4 (trcR .dvcmr 7) = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg m5 (trcR .cidcvr 7) = 0xFFFFFFFF ∧
    readSysReg m6 (trcR .vmidcvr 7) = 0xFFFFFFFF ∧
    readSysReg m7 (trcR .cidcctlr 1) = 0xFFFFFFFF ∧
    readSysReg m8 (trcR .vmidcctlr 1) = 0xFFFFFFFF ∧
    (writeSysReg (writeSysReg m0 (trcR .acvr 2) 0x1122334455667788)
      (trcR .acvr 10) 0x8877665544332211).trc.regs.getD
        (TrcRegKind.acvr.slot 2).toNat 0 = 0x1122334455667788 ∧
    (writeSysReg (writeSysReg m0 (trcR .acvr 2) 0x1122334455667788)
      (trcR .acvr 10) 0x8877665544332211).trc.regs.getD
        (TrcRegKind.acvr.slot 10).toNat 0 = 0x8877665544332211 := by
  native_decide

def etmCompProgram : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.msr (trcR .acvr 8) (x 1)))
  let m := m.write32 0x2004 (encode (.msr (trcR .acatr 8) (x 2)))
  let m := m.write32 0x2008 (encode (.mrs (x 3) (trcR .acvr 8)))
  let m := m.write32 0x200C (encode (.mrs (x 4) (trcR .acatr 8)))
  let m := m.write32 0x2010 (encode (.msr (trcR .cidcctlr 0) (x 1)))
  m.write32 0x2014 (encode (.mrs (x 5) (trcR .cidcctlr 0)))

def etmCompSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => etmCompSteps n m'
      | _ => m

def etmCompExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := etmCompProgram,
             regs := ((RegFile.zero.set (x 1) 0x123456789ABCDEF0).set (x 2)
               0x00007FFF) }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } } }

def etmCompTrapState (el : ExceptionLevel) (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem etm_comparator_execution_and_traps :
    let r := etmCompSteps 6 etmCompExecState
    let rEl0 := match stepSystemWithSysRegs
      (etmCompTrapState .el0 (.mrs (x 0) (trcR .acvr 0))) with
      | .running m => m | _ => {}
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 3) = 0x123456789ABCDEF0 ∧
    r.cpu.getReg (x 4) = 0x00007FFF ∧
    r.cpu.getReg (x 5) = 0x9ABCDEF0 ∧
    r.trc.regs.getD (TrcRegKind.acvr.slot 8).toNat 0 = 0x123456789ABCDEF0 ∧
    r.trc.regs.getD (TrcRegKind.acatr.slot 8).toNat 0 = 0x00007FFF ∧
    r.trc.regs.getD (TrcRegKind.cidcctlr.slot 0).toNat 0 = 0x9ABCDEF0 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap (trcR .acvr 0) false (x 0) := by
  native_decide
