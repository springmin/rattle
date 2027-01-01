-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SYSREG128 / FEAT_D128 128-bit TTBR/VTTBR views: MRRS/MSRR
    encodings for TTBR0_EL1, TTBR1_EL1, TTBR0_EL2, TTBR1_EL2 and VTTBR_EL2,
    high-word BADDR[55:48] storage and mask 0x00FF0000, 64-bit access
    preserving the high word, VHE EL2 redirect, EL1/EL2 trap priority
    (TRVM/TVM, FGT, HCRX_EL2.D128En, SCR_EL3.D128En), NV2 128-bit memory
    redirection, and TTBR0_EL3's 64-bit-only behavior. -/

def ttbr128State (el : ExceptionLevel) (w : UInt32) (x2 x3 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) (hcrx : UInt64 := 0)
    (hfgrtr : UInt64 := 0) (hfgwtr : UInt64 := 0)
    (vncr : UInt64 := 0) (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := (RegFile.zero.set (x 2) x2).set (x 3) x3
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def ttbr128Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem ttbr128_encodings_and_masks :
    encode (.mrs (x 0) .ttbr0El1 true) = 0xD5782000 ∧
    encode (.msr .ttbr0El1 (x 2) true) = 0xD5582002 ∧
    encode (.mrs (x 0) .ttbr1El1 true) = 0xD5782020 ∧
    encode (.msr .ttbr1El1 (x 2) true) = 0xD5582022 ∧
    encode (.mrs (x 0) .ttbr0El2 true) = 0xD57C2000 ∧
    encode (.msr .ttbr0El2 (x 2) true) = 0xD55C2002 ∧
    encode (.mrs (x 0) .ttbr1El2 true) = 0xD57C2020 ∧
    encode (.msr .ttbr1El2 (x 2) true) = 0xD55C2022 ∧
    encode (.mrs (x 0) .vttbrEl2 true) = 0xD57C2100 ∧
    encode (.msr .vttbrEl2 (x 2) true) = 0xD55C2102 ∧
    decode? 0xD5782000 = some (.mrs (x 0) .ttbr0El1 true) ∧
    decode? 0xD5582002 = some (.msr .ttbr0El1 (x 2) true) ∧
    decode? 0xD57C2100 = some (.mrs (x 0) .vttbrEl2 true) ∧
    decode? 0xD55C2102 = some (.msr .vttbrEl2 (x 2) true) ∧
    decode? 0xD5782001 = none ∧
    decode? 0xD5582003 = none ∧
    encode (.mrs (x 0) .ttbr0El3 true) = 0xD57E2000 ∧
    isSysReg128Supported .ttbr0El3 = false ∧
    isSysReg128Supported .ttbr0El1 = true ∧
    isSysReg128Supported .vttbrEl2 = true ∧
    ttbr128HiWritableMask = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .ttbr0El1 0xFFFFFFFFFFFFFFFF)
      .ttbr0El1 = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .ttbr1El1 0xFFFFFFFFFFFFFFFF)
      .ttbr1El1 = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .ttbr0El2 0xFFFFFFFFFFFFFFFF)
      .ttbr0El2 = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .ttbr1El2 0xFFFFFFFFFFFFFFFF)
      .ttbr1El2 = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .vttbrEl2 0xFFFFFFFFFFFFFFFF)
      .vttbrEl2 = 0x00FF0000 ∧
    readSysReg128High
      (writeSysReg128High ({} : MachineState) .vttbrEl2 0x00AB0000)
      .vttbrEl2 = 0x00AB0000 := by
  native_decide

theorem ttbr128_el3_storage_and_64bit_high_preservation :
    let mAll := 0xFFFFFFFFFFFFFFFF
    let w0 := ttbr128Run (ttbr128State .el3
      (encode (.msr .ttbr0El1 (x 2) true)) mAll mAll)
    let w1 := ttbr128Run (ttbr128State .el3
      (encode (.msr .ttbr1El1 (x 2) true)) mAll mAll)
    let w2 := ttbr128Run (ttbr128State .el3
      (encode (.msr .ttbr0El2 (x 2) true)) mAll mAll)
    let w3 := ttbr128Run (ttbr128State .el3
      (encode (.msr .ttbr1El2 (x 2) true)) mAll mAll)
    let w4 := ttbr128Run (ttbr128State .el3
      (encode (.msr .vttbrEl2 (x 2) true)) mAll mAll)
    let lowWr := ttbr128Run (ttbr128State .el3
      (encode (.msr .ttbr0El1 (x 2) true)) 0x55 0x00AA0000)
    let lowWrM := ttbr128Run { (ttbr128State .el3
      (encode (.msr .ttbr0El1 (x 2))) 0x55) with
        sys128 := { ttbr0El1Hi := 0x00CD0000 } }
    let r0 := ttbr128Run { (ttbr128State .el3
      (encode (.mrs (x 4) .ttbr1El2 true))) with
        sys := { (ttbr128State .el3 0).sys with
          fgt2 := { (ttbr128State .el3 0).sys.fgt2 with
            ttbr1El2 := 0x1122334455667788 } }
        sys128 := { ttbr1El2Hi := 0x00EF0000 } }
    w0.sys.ttbr0El1 = mAll ∧ w0.sys128.ttbr0El1Hi = 0x00FF0000 ∧
    w1.sys.ttbr1El1 = mAll ∧ w1.sys128.ttbr1El1Hi = 0x00FF0000 ∧
    w2.sys.ttbr0El2 = mAll ∧ w2.sys128.ttbr0El2Hi = 0x00FF0000 ∧
    w3.sys.fgt2.ttbr1El2 = mAll ∧ w3.sys128.ttbr1El2Hi = 0x00FF0000 ∧
    w4.sys.vttbrEl2 = mAll ∧ w4.sys128.vttbrEl2Hi = 0x00FF0000 ∧
    lowWr.sys.ttbr0El1 = 0x55 ∧ lowWr.sys128.ttbr0El1Hi = 0x00AA0000 ∧
    lowWrM.sys.ttbr0El1 = 0x55 ∧ lowWrM.sys128.ttbr0El1Hi = 0x00CD0000 ∧
    r0.cpu.pc = 0x2004 ∧
    r0.cpu.getReg (x 4) = 0x1122334455667788 ∧
    r0.cpu.getReg (x 5) = 0x00EF0000 := by
  native_decide

theorem ttbr128_vhe_redirect :
    let mBase := ttbr128State .el2 (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := scrD128enBit) (hcr := hcrE2hBit)
    let m := { mBase with
      sys := { mBase.sys with ttbr0El1 := 0x1111, ttbr0El2 := 0x2222 },
      sys128 := { ttbr0El1Hi := 0x00110000, ttbr0El2Hi := 0x00220000 } }
    let rVhe := ttbr128Run m
    let rNoVhe := ttbr128Run { m with
      sys := { m.sys with hcrEl2 := 0 } }
    let rdEl2 := ttbr128Run (ttbr128State .el2
      (encode (.mrs (x 4) .ttbr0El2 true)) (scr := scrD128enBit))
    let mWrBase := ttbr128State .el2
      (encode (.msr .ttbr0El1 (x 2) true)) 0x3333 0x00440000
      (scr := scrD128enBit) (hcr := hcrE2hBit)
    let rVheWr := ttbr128Run mWrBase
    rVhe.cpu.pc = 0x2004 ∧ rVhe.sys.currentEl = .el2 ∧
    rVhe.cpu.getReg (x 4) = 0x2222 ∧
    rVhe.cpu.getReg (x 5) = 0x00220000 ∧
    rNoVhe.cpu.pc = 0x2004 ∧
    rNoVhe.cpu.getReg (x 4) = 0x1111 ∧
    rNoVhe.cpu.getReg (x 5) = 0x00110000 ∧
    rdEl2.cpu.pc = 0x2004 ∧
    rdEl2.cpu.getReg (x 4) = 0 ∧ rdEl2.cpu.getReg (x 5) = 0 ∧
    rVheWr.cpu.pc = 0x2004 ∧
    rVheWr.sys.ttbr0El1 = 0 ∧ rVheWr.sys128.ttbr0El1Hi = 0 ∧
    rVheWr.sys.ttbr0El2 = 0x3333 ∧
    rVheWr.sys128.ttbr0El2Hi = 0x00440000 := by
  native_decide

theorem ttbr128_el1_el2_traps_and_undefined :
    let en := scrD128enBit ||| scrHxenBit
    let rEl0 := ttbr128Run (ttbr128State .el0
      (encode (.mrs (x 4) .ttbr0El1 true)))
    let okM := ttbr128State .el1 (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := en) (hcrx := hcrxD128enBit)
    let okM := { okM with
      sys := { okM.sys with ttbr0El1 := 0x1234 },
      sys128 := { ttbr0El1Hi := 0x00AB0000 } }
    let rOk := ttbr128Run okM
    let rNoHcrx := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El1 true)) (scr := en) (hcrx := 0))
    let rNoD128 := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := scrHxenBit) (hcrx := hcrxD128enBit))
    let rTrvm := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr1El1 true)) (scr := en)
      (hcr := hcrTrvmBit) (hcrx := hcrxD128enBit))
    let rTvmWrite := ttbr128Run (ttbr128State .el1
      (encode (.msr .ttbr0El1 (x 2) true)) 0x55 0xAA (scr := en)
      (hcr := hcrTvmBit) (hcrx := hcrxD128enBit))
    let rFgt := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := en ||| scrFgtenBit) (hcrx := hcrxD128enBit)
      (hfgrtr := (1 : UInt64) <<< 36))
    let rEl2Ok := ttbr128Run (ttbr128State .el2
      (encode (.msr .ttbr0El2 (x 2) true)) 0x4444 0x00AA0000
      (scr := scrD128enBit))
    let rEl2NoD128 := ttbr128Run (ttbr128State .el2
      (encode (.msr .vttbrEl2 (x 2) true)) 0x4444 0x00AA0000)
    let rEl1El2NoNv := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El2 true)))
    let rEl1El2Nv := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El2 true)) (hcr := hcrNvBit))
    let rEl3ButEl1 := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .vttbrEl2 true)))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rOk.sys.currentEl = .el1 ∧ rOk.cpu.pc = 0x2004 ∧
    rOk.cpu.getReg (x 4) = 0x1234 ∧
    rOk.cpu.getReg (x 5) = 0x00AB0000 ∧
    rNoHcrx.sys.currentEl = .el2 ∧ rNoHcrx.cpu.pc = 0x800400 ∧
    rNoHcrx.sys.esrEl2 = esrForSysReg128Trap .ttbr0El1 false (x 4) ∧
    rNoD128.sys.currentEl = .el3 ∧ rNoD128.cpu.pc = 0x600400 ∧
    rNoD128.sys.esrEl3 = esrForSysReg128Trap .ttbr0El1 false (x 4) ∧
    rTrvm.sys.currentEl = .el2 ∧ rTrvm.cpu.pc = 0x800400 ∧
    rTrvm.sys.esrEl2 = esrForSysReg128Trap .ttbr1El1 false (x 4) ∧
    rTvmWrite.sys.currentEl = .el2 ∧ rTvmWrite.cpu.pc = 0x800400 ∧
    rTvmWrite.sys.esrEl2 = esrForSysReg128Trap .ttbr0El1 true (x 2) ∧
    rFgt.sys.currentEl = .el2 ∧ rFgt.cpu.pc = 0x800400 ∧
    rFgt.sys.esrEl2 = esrForSysReg128Trap .ttbr0El1 false (x 4) ∧
    rEl2Ok.sys.currentEl = .el2 ∧ rEl2Ok.cpu.pc = 0x2004 ∧
    rEl2Ok.sys.ttbr0El2 = 0x4444 ∧
    rEl2Ok.sys128.ttbr0El2Hi = 0x00AA0000 ∧
    rEl2NoD128.sys.currentEl = .el3 ∧ rEl2NoD128.cpu.pc = 0x600400 ∧
    rEl2NoD128.sys.esrEl3 = esrForSysReg128Trap .vttbrEl2 true (x 2) ∧
    rEl1El2NoNv.sys.currentEl = .el1 ∧ rEl1El2NoNv.cpu.pc = 0x400200 ∧
    rEl1El2NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1El2Nv.sys.currentEl = .el2 ∧ rEl1El2Nv.cpu.pc = 0x800400 ∧
    rEl1El2Nv.sys.esrEl2 = esrForSysReg128Trap .ttbr0El2 false (x 4) ∧
    rEl3ButEl1.sys.currentEl = .el1 ∧ rEl3ButEl1.cpu.pc = 0x400200 ∧
    rEl3ButEl1.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide

theorem ttbr128_nv2_memory_routing :
    let memV := (Memory.zero.write64 0x50020 0x1111222233334444).write64
      0x50028 0x00AB0000
    let rVRead5 := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .vttbrEl2 true))
      (hcr := hcrNvBit ||| hcrNv2Bit) (vncr := 0x50000) (mem := memV))
    let rVWrite7 := ttbr128Run (ttbr128State .el1
      (encode (.msr .vttbrEl2 (x 2) true)) 0xDEADBEEF 0x00CD0000
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) (vncr := 0x50000))
    let rVTrap3 := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .vttbrEl2 true))
      (hcr := hcrNvBit ||| hcrNv1Bit))
    let rVUndef := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .vttbrEl2 true)))
    let memT := (Memory.zero.write64 0x50200 0x123456789ABCDEF0).write64
      0x50208 0x00EF0000
    let en := scrD128enBit ||| scrHxenBit
    let mT7 := ttbr128State .el1 (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := en) (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (hcrx := hcrxD128enBit) (vncr := 0x50000) (mem := memT)
    let rTRead7 := ttbr128Run mT7
    let rTWrite7 := ttbr128Run (ttbr128State .el1
      (encode (.msr .ttbr1El1 (x 2) true)) 0x5566 0x00770000
      (scr := en) (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (hcrx := hcrxD128enBit) (vncr := 0x50000))
    let rTWrite3 := ttbr128Run (ttbr128State .el1
      (encode (.msr .ttbr0El1 (x 2) true)) 0x99 0xAA
      (scr := en) (hcr := hcrNvBit ||| hcrNv1Bit)
      (hcrx := hcrxD128enBit) (vncr := 0x50000))
    let rTTrap := ttbr128Run (ttbr128State .el1
      (encode (.mrs (x 4) .ttbr0El1 true))
      (scr := en) (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
      (vncr := 0x50000))
    let nv7 := ttbr128State .el1 0
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)
    let nv3 := ttbr128State .el1 0 (hcr := hcrNvBit ||| hcrNv1Bit)
    let nv5 := ttbr128State .el1 0 (hcr := hcrNvBit ||| hcrNv2Bit)
    nv2RedirectOffset? nv7 .ttbr0El1 = some 0x200 ∧
    nv2RedirectOffset? nv7 .ttbr1El1 = some 0x210 ∧
    nv2RedirectOffset? nv3 .ttbr0El1 = none ∧
    nv2RedirectOffset? nv3 .ttbr1El1 = none ∧
    nv2RedirectOffset? nv5 .vttbrEl2 = some 0x20 ∧
    nv2RedirectOffset? nv5 .ttbr0El1 = none ∧
    rVRead5.sys.currentEl = .el1 ∧ rVRead5.cpu.pc = 0x2004 ∧
    rVRead5.cpu.getReg (x 4) = 0x1111222233334444 ∧
    rVRead5.cpu.getReg (x 5) = 0x00AB0000 ∧
    rVWrite7.sys.currentEl = .el1 ∧ rVWrite7.cpu.pc = 0x2004 ∧
    rVWrite7.cpu.mem.read64 0x50020 = 0xDEADBEEF ∧
    rVWrite7.cpu.mem.read64 0x50028 = 0x00CD0000 ∧
    rVTrap3.sys.currentEl = .el2 ∧ rVTrap3.cpu.pc = 0x800400 ∧
    rVTrap3.sys.esrEl2 = esrForSysReg128Trap .vttbrEl2 false (x 4) ∧
    rVUndef.sys.currentEl = .el1 ∧ rVUndef.cpu.pc = 0x400200 ∧
    rVUndef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rTRead7.sys.currentEl = .el1 ∧ rTRead7.cpu.pc = 0x2004 ∧
    rTRead7.cpu.getReg (x 4) = 0x123456789ABCDEF0 ∧
    rTRead7.cpu.getReg (x 5) = 0x00EF0000 ∧
    rTRead7.sys.ttbr0El1 = 0 ∧
    rTWrite7.sys.currentEl = .el1 ∧ rTWrite7.cpu.pc = 0x2004 ∧
    rTWrite7.cpu.mem.read64 0x50210 = 0x5566 ∧
    rTWrite7.cpu.mem.read64 0x50218 = 0x00770000 ∧
    rTWrite7.sys.ttbr1El1 = 0 ∧
    rTWrite3.sys.currentEl = .el1 ∧ rTWrite3.cpu.pc = 0x2004 ∧
    rTWrite3.sys.ttbr0El1 = 0x99 ∧
    rTWrite3.sys128.ttbr0El1Hi = 0 ∧
    rTWrite3.cpu.mem.read64 0x50200 = 0 ∧
    rTTrap.sys.currentEl = .el2 ∧ rTTrap.cpu.pc = 0x800400 ∧
    rTTrap.sys.esrEl2 = esrForSysReg128Trap .ttbr0El1 false (x 4) := by
  native_decide

theorem ttbr0_el3_not_a_128bit_mrrs_view :
    let r := ttbr128Run (ttbr128State .el3
      (encode (.mrs (x 4) .ttbr0El3 true)))
    sysReg128UndefinedAccess ({} : MachineState) .ttbr0El3 = true ∧
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x600200 ∧
    r.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide
