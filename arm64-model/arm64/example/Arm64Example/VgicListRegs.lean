-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! GICv3/v4 virtual interface list registers ICH_LR0_EL2 through
    ICH_LR15_EL2: 16-entry default list register bank, system-register
    encode/decode/read/write, and EL2-only access classification. -/

def vgicLrSample (vintid : Nat) : UInt64 :=
  vgicListRegToRaw {
    vintid := vintid, pintid := 0, priority := 0x80,
    group := true, hw := false, state := lrStatePendingBit }

theorem vgic_list_reg_count :
    defaultListRegs.length = 16 := by
  native_decide

theorem vgic_lr_encodings :
    encode (.mrs (x 0) .ichLr4El2) = 0xD53CCC80 ∧
    encode (.msr .ichLr4El2 (x 0)) = 0xD51CCC80 ∧
    encode (.mrs (x 0) .ichLr7El2) = 0xD53CCCE0 ∧
    encode (.msr .ichLr7El2 (x 0)) = 0xD51CCCE0 ∧
    encode (.mrs (x 0) .ichLr15El2) = 0xD53CCDE0 ∧
    encode (.msr .ichLr15El2 (x 0)) = 0xD51CCDE0 ∧
    decode? 0xD53CCC80 = some (.mrs (x 0) .ichLr4El2) ∧
    decode? 0xD53CCCE0 = some (.mrs (x 0) .ichLr7El2) ∧
    decode? 0xD53CCDE0 = some (.mrs (x 0) .ichLr15El2) := by
  native_decide

theorem vgic_lr_sysreg_class :
    sysRegClass .ichLr4El2 = .el2 ∧
    sysRegClass .ichLr7El2 = .el2 ∧
    sysRegClass .ichLr15El2 = .el2 := by
  native_decide

theorem vgic_lr_roundtrip :
    let m0 : MachineState := {}
    let lr4 := vgicLrSample 4
    let lr15 := vgicLrSample 15
    let m1 := writeSysReg m0 .ichLr4El2 lr4
    let m2 := writeSysReg m1 .ichLr15El2 lr15
    readSysReg m2 .ichLr4El2 = lr4 ∧
    readSysReg m2 .ichLr15El2 = lr15 ∧
    readSysReg m2 .ichLr0El2 = 0 ∧
    readSysReg m2 .ichLr8El2 = 0 ∧
    (m2.gic.listReg? 4).map (fun lr => lr.vintid) = some 4 ∧
    (m2.gic.listReg? 15).map (fun lr => lr.vintid) = some 15 ∧
    m2.gic.listRegs.length = 16 := by
  native_decide

theorem vgic_lr_out_of_range_write_noop :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .ichLr15El2 (vgicLrSample 99)
    m1.gic.listRegs.length = 16 ∧
    readSysReg m1 .ichLr15El2 = vgicLrSample 99 ∧
    readSysReg m1 .ichLr14El2 = 0 := by
  native_decide

def vgicListRegRun : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => vgicListRegRun n m'
      | _ => m

theorem vgic_lr_exec_roundtrip :
    let lr4 := vgicLrSample 55
    let lr15 := vgicLrSample 66
    let mem := Memory.zero
      |>.write32 0x2000 (encode (.msr .ichLr4El2 (x 1)))
      |>.write32 0x2004 (encode (.mrs (x 2) .ichLr4El2))
      |>.write32 0x2008 (encode (.msr .ichLr15El2 (x 3)))
      |>.write32 0x200C (encode (.mrs (x 4) .ichLr15El2))
    let m0 : MachineState := { cpu := { pc := 0x2000, mem := mem, regs := (RegFile.zero.set (x 1) lr4).set (x 3) lr15 }, sys := { currentEl := .el2, pstate := { el := .el2 } } }
    let mf := vgicListRegRun 4 m0
    mf.cpu.getReg (x 2) = lr4 ∧
    mf.cpu.getReg (x 4) = lr15 ∧
    (mf.gic.listReg? 4).map (fun lr => lr.vintid) = some 55 ∧
    (mf.gic.listReg? 15).map (fun lr => lr.vintid) = some 66 ∧
    mf.cpu.pc = 0x2010 := by
  native_decide
