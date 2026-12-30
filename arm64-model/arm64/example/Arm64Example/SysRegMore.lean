-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def sysMoreLr : VgicListReg := {
  vintid := 42
  pintid := 7
  priority := 0x80
  group := true
  hw := false
  state := 1 }

def sysMoreLrRaw : UInt64 := vgicListRegToRaw sysMoreLr

theorem sysreg_more_pure_roundtrip :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .spEl0 0x1111
    let m2 := writeSysReg m1 .spEl1 0x2222
    let m3 := writeSysReg m2 .nzcv 0xA0000000
    let m4 := writeSysReg m3 .daif 0x3C0
    let m5 := writeSysReg m4 .spsel 1
    let m6 := writeSysReg m5 .cntvoffEl2 0x3333
    let m7 := writeSysReg m6 .cnthctlEl2 0x4444
    let m8 := writeSysReg m7 .sctlrEl2 0x5555
    let m9 := writeSysReg m8 .ttbr0El2 0x6666
    let m10 := writeSysReg m9 .tcrEl2 0x7777
    let m11 := writeSysReg m10 .mairEl2 0x8888
    let m12 := writeSysReg m11 .vpidrEl2 0x9999
    let m13 := writeSysReg m12 .ichHcrEl2 0xAAAA
    let m14 := writeSysReg m13 .ichVmcrEl2 0xBBBB
    let m15 := writeSysReg m14 .ichLr0El2 sysMoreLrRaw
    (readSysReg m15 .spEl0 = 0x1111) ∧
    (readSysReg m15 .spEl1 = 0x2222) ∧
    (readSysReg m15 .nzcv = 0xA0000000) ∧
    (readSysReg m15 .daif = 0x3C0) ∧
    (readSysReg m15 .spsel = 1) ∧
    (readSysReg m15 .cntvoffEl2 = 0x3333) ∧
    (readSysReg m15 .cnthctlEl2 = 0x4444) ∧
    (readSysReg m15 .sctlrEl2 = 0x5555) ∧
    (readSysReg m15 .ttbr0El2 = 0x6666) ∧
    (readSysReg m15 .tcrEl2 = 0x7777) ∧
    (readSysReg m15 .mairEl2 = 0x8888) ∧
    (readSysReg m15 .vpidrEl2 = 0x9999) ∧
    (readSysReg m15 .ichHcrEl2 = 0xAAAA) ∧
    (readSysReg m15 .ichVmcrEl2 = 0xBBBB) ∧
    (readSysReg m15 .ichLr0El2 = sysMoreLrRaw) ∧
    ((m15.gic.listReg? 0).map (fun lr => lr.vintid) = some 42) ∧
    (m15.sys.pstate.d && m15.sys.pstate.a && m15.sys.pstate.i && m15.sys.pstate.f) ∧
    (m15.sys.pstate.spSel = true) ∧
    (m15.cpu.flags.n = true ∧ m15.cpu.flags.z = false ∧
      m15.cpu.flags.c = true ∧ m15.cpu.flags.v = false) := by
  decide

def sysMoreCurrentElCheck : Bool :=
  let m : MachineState := { sys := { currentEl := .el2 } }
  readSysReg m .currentEl == 8

theorem sysreg_more_currentel_read : sysMoreCurrentElCheck = true := by
  decide

def sysMoreProgram : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.msr .spEl0 (x 1)))
  let mem := mem.write32 0x1004 (encode (.mrs (x 2) .spEl0))
  let mem := mem.write32 0x1008 (encode (.msr .cntvoffEl2 (x 1)))
  let mem := mem.write32 0x100C (encode (.mrs (x 3) .cntvoffEl2))
  let mem := mem.write32 0x1010 (encode (.msr .ichHcrEl2 (x 1)))
  let mem := mem.write32 0x1014 (encode (.mrs (x 4) .ichHcrEl2))
  let mem := mem.write32 0x1018 (encode (.msr .ichLr0El2 (x 1)))
  let mem := mem.write32 0x101C (encode (.mrs (x 5) .ichLr0El2))
  mem.write32 0x1020 (encode (.mrs (x 6) .currentEl))

def sysMoreStart : MachineState :=
  { cpu := { pc := 0x1000, mem := sysMoreProgram,
             regs := RegFile.zero.set (x 1) sysMoreLrRaw }
    sys := { currentEl := .el2, pstate := { el := .el2, spSel := true } } }

def sysMoreStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => m

def sysMoreRun : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m => sysMoreRun n (sysMoreStep m)

def sysMoreFinal := sysMoreRun 9 sysMoreStart

theorem sysreg_more_exec_roundtrip :
    sysMoreFinal.cpu.getReg (x 2) = sysMoreLrRaw ∧
    sysMoreFinal.cpu.getReg (x 3) = sysMoreLrRaw ∧
    sysMoreFinal.cpu.getReg (x 4) = sysMoreLrRaw ∧
    sysMoreFinal.cpu.getReg (x 5) = sysMoreLrRaw ∧
    sysMoreFinal.cpu.getReg (x 6) = 8 ∧
    sysMoreFinal.sys.spEl0 = sysMoreLrRaw ∧
    sysMoreFinal.sys.cntvoffEl2 = sysMoreLrRaw ∧
    sysMoreFinal.sys.ichHcrEl2 = sysMoreLrRaw ∧
    (sysMoreFinal.gic.listReg? 0).map (fun lr => lr.vintid) = some 42 ∧
    sysMoreFinal.cpu.pc = 0x1024 := by
  native_decide
