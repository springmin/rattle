-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_RME granule protection check register subset: GPCCR_EL3,
    GPTBR_EL3 and GPCBW_EL3 encodings, field masks and read-only L0GPTSZ,
    EL3-only access with FGWTE3_EL3 write traps at bits 7/8/22, SCR_EL3.GPF
    reporting control, PPS decoding and AbovePPS, GPTBR alignment based on
    PPS/L0GPTSZ, GPCBW window validity, GPCRegistersConsistent and
    PAWithinGPCBypassWindow, and ID_AA64PFR0_EL1.RME reporting. -/

def rmeState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (fgwte3 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, fgwte3El3 := fgwte3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def rmeRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def rmeCfg (gpccr gptbr gpcbw : UInt64 := 0)
    (el : ExceptionLevel := .el3) (scr : UInt64 := 0) : MachineState :=
  { sys := { currentEl := el, scrEl3 := scr,
             fgt2 := { gpccrEl3 := gpccr, gptbrEl3 := gptbr,
                       gpcbwEl3 := gpcbw } } }

def gpcbwValue (bsize bstride bwaddr : UInt64) : UInt64 :=
  (bsize <<< 37) ||| (bstride <<< 32) ||| bwaddr

theorem rme_constants_encodings_and_id :
    scrGpfBit = 0x0001000000000000 ∧
    gpccrGpcbwBit = 0x20000000 ∧
    gpccrGpcBit = 0x10000 ∧
    gpccrL0gptszEncoded = 0x00400000 ∧
    gpccrWritableMask = 0x000000003F0BFFEF ∧
    gptbrFieldMask = 0x00000FFFFFFFFFFF ∧
    gpcbwFieldMask = 0x000000FF03FFFFFF ∧
    encode (.mrs (x 0) .gpccrEl3) = 0xD53E21C0 ∧
    encode (.msr .gpccrEl3 (x 1)) = 0xD51E21C1 ∧
    encode (.mrs (x 0) .gptbrEl3) = 0xD53E2180 ∧
    encode (.msr .gptbrEl3 (x 1)) = 0xD51E2181 ∧
    encode (.mrs (x 0) .gpcbwEl3) = 0xD53E21A0 ∧
    encode (.msr .gpcbwEl3 (x 1)) = 0xD51E21A1 ∧
    decode? 0xD53E21C0 = some (.mrs (x 0) .gpccrEl3) ∧
    decode? 0xD51E21C1 = some (.msr .gpccrEl3 (x 1)) ∧
    decode? 0xD53E2180 = some (.mrs (x 0) .gptbrEl3) ∧
    decode? 0xD51E2181 = some (.msr .gptbrEl3 (x 1)) ∧
    decode? 0xD53E21A0 = some (.mrs (x 0) .gpcbwEl3) ∧
    decode? 0xD51E21A1 = some (.msr .gpcbwEl3 (x 1)) ∧
    sysRegClass .gpccrEl3 = .el3 ∧
    sysRegClass .gptbrEl3 = .el3 ∧
    sysRegClass .gpcbwEl3 = .el3 ∧
    readSysReg ({} : MachineState) .idAa64Pfr0El1 =
      0x0030210101111111 ∧
    ((({} : MachineState).sys.idAa64Pfr0El1 >>> 52) &&& 0xF) = 3 ∧
    Chip.neoverseN2.idAa64Pfr0El1 = 0x0030210101111111 ∧
    Chip.cortexA53.idAa64Pfr0El1 = 0x0000000001111111 := by
  native_decide

theorem rme_register_masks_ro_and_alignment :
    let m0 := writeSysReg ({} : MachineState) .gpccrEl3
      0xFFFFFFFFFFFFFFFF
    let mBr0 := writeSysReg m0 .gptbrEl3 0xFFFFFFFFFFFFFFFF
    let mPps4 := writeSysReg ({} : MachineState) .gpccrEl3 0x4
    let mBr4 := writeSysReg mPps4 .gptbrEl3 0xFFFFFFFFFFFFFFFF
    let mPps7 := writeSysReg ({} : MachineState) .gpccrEl3 0x7
    let mBr7 := writeSysReg mPps7 .gptbrEl3 0xFFFFFFFFFFFFFFFF
    let mBw := writeSysReg ({} : MachineState) .gpcbwEl3
      0xFFFFFFFFFFFFFFFF
    readSysReg ({} : MachineState) .gpccrEl3 = 0x00400000 ∧
    readSysReg m0 .gpccrEl3 = 0x3F4BFFEF ∧
    m0.sys.fgt2.gpccrEl3 = 0x3F0BFFEF ∧
    readSysReg mBr0 .gptbrEl3 = 0x00000FFFFFFFFFFF ∧
    gptbrBaseAddress mBr0 = 0x00FFFFFFFFFFF000 ∧
    readSysReg mPps4 .gpccrEl3 = 0x00400004 ∧
    readSysReg mBr4 .gptbrEl3 = 0x00000FFFFFFFFFFE ∧
    gptbrBaseAddress mBr4 = 0x00FFFFFFFFFFE000 ∧
    readSysReg mPps7 .gpccrEl3 = 0x00400007 ∧
    readSysReg mBr7 .gptbrEl3 = 0x00000FFFFFFFE000 ∧
    gptbrBaseAddress mBr7 = 0x00FFFFFFFE000000 ∧
    readSysReg mBw .gpcbwEl3 = 0x000000FF03FFFFFF ∧
    gpccrPpsValid 0 = true ∧ gpccrPpsValid 9 = true ∧
    gpccrPpsValid 10 = false ∧
    gpccrPpsBits (rmeCfg 0) = 32 ∧
    gpccrPpsBits (rmeCfg 7) = 56 ∧
    gpccrPpsBits (rmeCfg 8) = 46 ∧
    gpccrPpsBits (rmeCfg 9) = 47 ∧
    gpccrL0gptszBits (rmeCfg 0) = 34 ∧
    gpcEnabled (rmeCfg 0) = false ∧
    gpcEnabled (rmeCfg gpccrGpcBit) = true ∧
    gpccrAbovePps (rmeCfg 0) 0xFFFFFFFF = false ∧
    gpccrAbovePps (rmeCfg 0) 0x100000000 = true ∧
    gpccrAbovePps (rmeCfg 4) 0x0FFFFFFFFFFF = false ∧
    gpccrAbovePps (rmeCfg 4) 0x100000000000 = true ∧
    gpcFaultRoutesToEl3 (rmeCfg (el := .el1) (scr := scrGpfBit)) = true ∧
    gpcFaultRoutesToEl3 (rmeCfg (el := .el3) (scr := scrGpfBit)) = false ∧
    gpcFaultRoutesToEl3 (rmeCfg (el := .el1)) = false := by
  native_decide

theorem rme_gpcbw_consistency_and_bypass_window :
    let w1 := gpcbwValue 0 0 1
    let m1 := rmeCfg gpccrGpcbwBit 0 w1
    let m1Off := rmeCfg 0 0 w1
    let w2 := gpcbwValue 2 2 4
    let m2 := rmeCfg gpccrGpcbwBit 0 w2
    let wBadSize := gpcbwValue 3 0 1
    let wBadStride := gpcbwValue 0 1 1
    let wBadAlign := gpcbwValue 2 2 3
    let wStrideEq := gpcbwValue 0 0 1024
    let wStrideLt := gpcbwValue 0 0 1023
    gpcbwBwsizeBits 0 = 30 ∧ gpcbwBwsizeBits 2 = 32 ∧
    gpcbwBwsizeBits 4 = 34 ∧ gpcbwBwsizeBits 6 = 36 ∧
    gpcbwBwstrideBits 0 = 39 ∧ gpcbwBwstrideBits 16 = 55 ∧
    gpcrRegistersConsistent (rmeCfg 0) = true ∧
    gpcrRegistersConsistent (rmeCfg 10) = false ∧
    gpcrRegistersConsistent m1 = true ∧
    gpcrRegistersConsistent m2 = true ∧
    gpcrRegistersConsistent (rmeCfg gpccrGpcbwBit 0 wBadSize) = false ∧
    gpcrRegistersConsistent (rmeCfg gpccrGpcbwBit 0 wBadStride) = false ∧
    gpcrRegistersConsistent (rmeCfg gpccrGpcbwBit 0 wBadAlign) = false ∧
    gpcrRegistersConsistent (rmeCfg gpccrGpcbwBit 0 wStrideEq) = false ∧
    gpcrRegistersConsistent (rmeCfg gpccrGpcbwBit 0 wStrideLt) = true ∧
    paWithinGpcBypassWindow m1 0x40000000 = true ∧
    paWithinGpcBypassWindow m1 0x80000000 = false ∧
    paWithinGpcBypassWindow m1 0x10040000000 = true ∧
    gpcBypassWindowActive m1 0x40000000 = true ∧
    gpcBypassWindowActive m1 0x80000000 = false ∧
    gpcBypassWindowActive m1Off 0x40000000 = false ∧
    paWithinGpcBypassWindow m2 0x100000000 = true ∧
    paWithinGpcBypassWindow m2 0x0C0000000 = false ∧
    paWithinGpcBypassWindow m2 0x200000000 = false ∧
    paWithinGpcBypassWindow (rmeCfg gpccrGpcbwBit 0 wBadSize) 0x40000000 =
      false ∧
    paWithinGpcBypassWindow (rmeCfg gpccrGpcbwBit 0 wBadStride) 0x40000000 =
      false := by
  native_decide

theorem rme_access_traps_and_fgwte3 :
    let rdCr := encode (.mrs (x 0) .gpccrEl3)
    let wrCr := encode (.msr .gpccrEl3 (x 1))
    let wrBr := encode (.msr .gptbrEl3 (x 1))
    let wrBw := encode (.msr .gpcbwEl3 (x 1))
    let rEl0 := rmeRunWord (rmeState .el0 rdCr 0)
    let rEl1 := rmeRunWord (rmeState .el1 rdCr 0)
    let rEl2 := rmeRunWord (rmeState .el2 rdCr 0)
    let rEl3Wr := rmeRunWord (rmeState .el3 wrCr 0xFFFFFFFFFFFFFFFF)
    let rEl3RdPrep := writeSysReg (rmeState .el3 rdCr 0) .gpccrEl3
      0xFFFFFFFFFFFFFFFF
    let rEl3Rd := rmeRunWord rEl3RdPrep
    let rCrTrap := rmeRunWord (rmeState .el3 wrCr 0x55
      (fgwte3 := (1 : UInt64) <<< 7))
    let rCrRd := rmeRunWord (rmeState .el3 rdCr 0
      (fgwte3 := (1 : UInt64) <<< 7))
    let rBrTrap := rmeRunWord (rmeState .el3 wrBr 0x55
      (fgwte3 := (1 : UInt64) <<< 8))
    let rBrWrongBit := rmeRunWord (rmeState .el3 wrBr 0x55
      (fgwte3 := (1 : UInt64) <<< 7))
    let rBwTrap := rmeRunWord (rmeState .el3 wrBw 0x55
      (fgwte3 := (1 : UInt64) <<< 22))
    let rBwWrongBit := rmeRunWord (rmeState .el3 wrBw 0x55
      (fgwte3 := (1 : UInt64) <<< 8))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x400200 ∧
    rEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x800200 ∧
    rEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3Wr.sys.currentEl = .el3 ∧ rEl3Wr.cpu.pc = 0x2004 ∧
    rEl3Wr.sys.fgt2.gpccrEl3 = 0x3F0BFFEF ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Rd.cpu.getReg (x 0) = 0x3F4BFFEF ∧
    rCrTrap.sys.currentEl = .el3 ∧ rCrTrap.cpu.pc = 0x600400 ∧
    rCrTrap.sys.elrEl3 = 0x2004 ∧
    rCrTrap.sys.esrEl3 = esrForSysRegTrap .gpccrEl3 true (x 1) ∧
    rCrTrap.sys.fgt2.gpccrEl3 = 0 ∧
    rCrRd.sys.currentEl = .el3 ∧ rCrRd.cpu.pc = 0x2004 ∧
    rCrRd.cpu.getReg (x 0) = 0x00400000 ∧
    rBrTrap.sys.currentEl = .el3 ∧ rBrTrap.cpu.pc = 0x600400 ∧
    rBrTrap.sys.esrEl3 = esrForSysRegTrap .gptbrEl3 true (x 1) ∧
    rBrTrap.sys.fgt2.gptbrEl3 = 0 ∧
    rBrWrongBit.sys.currentEl = .el3 ∧ rBrWrongBit.cpu.pc = 0x2004 ∧
    rBrWrongBit.sys.fgt2.gptbrEl3 = 0x55 ∧
    rBwTrap.sys.currentEl = .el3 ∧ rBwTrap.cpu.pc = 0x600400 ∧
    rBwTrap.sys.esrEl3 = esrForSysRegTrap .gpcbwEl3 true (x 1) ∧
    rBwTrap.sys.fgt2.gpcbwEl3 = 0 ∧
    rBwWrongBit.sys.currentEl = .el3 ∧ rBwWrongBit.cpu.pc = 0x2004 ∧
    rBwWrongBit.sys.fgt2.gpcbwEl3 = 0x55 := by
  native_decide
