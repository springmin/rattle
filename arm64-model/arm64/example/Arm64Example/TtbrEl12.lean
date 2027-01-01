-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_VHE TTBR0_EL12/TTBR1_EL12 aliases: 64-bit MRS/MSR and 128-bit
    MRRS/MSRR encodings, EL1 NV2 '101' NVMem redirection and 'xx1' EL2
    traps, EL2-host/EL3-host access to the EL1 bank (TTBR0_EL1/TTBR1_EL1,
    not the EL2 bank), SCR_EL3.D128En trapping 128-bit alias accesses from
    EL2 host to EL3, and non-host undefined behavior. -/

def ttbr12State (el : ExceptionLevel) (w : UInt32) (x2 x3 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) (hcrx : UInt64 := 0)
    (vncr : UInt64 := 0) (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := (RegFile.zero.set (x 2) x2).set (x 3) x3
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def ttbr12Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def ttbr12BankState (el : ExceptionLevel) (w : UInt32)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (x2 x3 : UInt64 := 0) : MachineState :=
  let base := ttbr12State el w x2 x3 (scr := scr) (hcr := hcr)
  let s1 := { base.sys with ttbr0El1 := 0x1111 }
  let s2 := { s1 with ttbr1El1 := 0x2222 }
  let s3 := { s2 with ttbr0El2 := 0x3333 }
  let s4 := { s3 with fgt2 := { s3.fgt2 with ttbr1El2 := 0x4444 } }
  let h1 := { base.sys128 with ttbr0El1Hi := 0x00110000 }
  let h2 := { h1 with ttbr1El1Hi := 0x00220000 }
  let h3 := { h2 with ttbr0El2Hi := 0x00330000 }
  let h4 := { h3 with ttbr1El2Hi := 0x00440000 }
  let b1 := { base with sys := s4 }
  { b1 with sys128 := h4 }

theorem ttbr_el12_encodings_and_class :
    encode (.mrs (x 0) .ttbr0El12) = 0xD53D2000 ∧
    encode (.msr .ttbr0El12 (x 1)) = 0xD51D2001 ∧
    encode (.mrs (x 0) .ttbr1El12) = 0xD53D2020 ∧
    encode (.msr .ttbr1El12 (x 1)) = 0xD51D2021 ∧
    encode (.mrs (x 4) .ttbr0El12 true) = 0xD57D2004 ∧
    encode (.msr .ttbr0El12 (x 2) true) = 0xD55D2002 ∧
    encode (.mrs (x 4) .ttbr1El12 true) = 0xD57D2024 ∧
    encode (.msr .ttbr1El12 (x 2) true) = 0xD55D2022 ∧
    decode? 0xD53D2000 = some (.mrs (x 0) .ttbr0El12) ∧
    decode? 0xD51D2001 = some (.msr .ttbr0El12 (x 1)) ∧
    decode? 0xD57D2004 = some (.mrs (x 4) .ttbr0El12 true) ∧
    decode? 0xD55D2002 = some (.msr .ttbr0El12 (x 2) true) ∧
    decode? 0xD57D2021 = none ∧
    sysRegClass .ttbr0El12 = .el2 ∧ sysRegClass .ttbr1El12 = .el2 ∧
    isSysReg128Supported .ttbr0El12 = true ∧
    sysReg128UndefinedAccess (ttbr12State .el0 (encode .nop)) .ttbr1El12 = true := by
  native_decide

theorem ttbr_el12_el1_undefined_and_traps :
    let rNoNv64 := ttbr12Run (ttbr12State .el1
      (encode (.mrs (x 4) .ttbr0El12)))
    let rNoNv128 := ttbr12Run (ttbr12State .el1
      (encode (.mrs (x 4) .ttbr0El12 true)))
    let rNv7_64 := ttbr12Run (ttbr12State .el1
      (encode (.mrs (x 4) .ttbr1El12))
      (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit))
    let rNv7_128 := ttbr12Run (ttbr12State .el1
      (encode (.msr .ttbr1El12 (x 2) true)) (hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit))
    rNoNv64.sys.currentEl = .el1 ∧ rNoNv64.cpu.pc = 0x400200 ∧
    rNoNv64.sys.esrEl1 = esrForUndefinedInstruction ∧
    rNoNv128.sys.currentEl = .el1 ∧ rNoNv128.cpu.pc = 0x400200 ∧
    rNoNv128.sys.esrEl1 = esrForUndefinedInstruction ∧
    rNv7_64.sys.currentEl = .el2 ∧ rNv7_64.cpu.pc = 0x800400 ∧
    rNv7_64.sys.esrEl2 = esrForSysRegTrap .ttbr1El12 false (x 4) ∧
    rNv7_128.sys.currentEl = .el2 ∧ rNv7_128.cpu.pc = 0x800400 ∧
    rNv7_128.sys.esrEl2 =
      esrForSysReg128Trap .ttbr1El12 true (x 2) := by
  native_decide

theorem ttbr_el12_nv2_memory_redirect :
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let mem0 := (Memory.zero.write64 0x50200 0x123456789ABCDEF0).write64
      0x50208 0x00EF0000
    let mem0 := mem0.write64 0x50210 0x123456789ABCDEF0
    let mem0 := mem0.write64 0x50218 0x00EF0000
    let r64 := ttbr12Run (ttbr12State .el1
      (encode (.mrs (x 4) .ttbr0El12)) (hcr := nv5) (vncr := 0x50000) (mem := mem0))
    let r128 := ttbr12Run (ttbr12State .el1
      (encode (.mrs (x 4) .ttbr1El12 true)) (hcr := nv5) (vncr := 0x50000) (mem := mem0))
    let r64W := ttbr12Run (ttbr12State .el1
      (encode (.msr .ttbr0El12 (x 2))) 0x5566 (hcr := nv5) (vncr := 0x50000))
    let r128W := ttbr12Run (ttbr12State .el1
      (encode (.msr .ttbr1El12 (x 2) true)) 0x7788 0x00990000
      (hcr := nv5) (vncr := 0x50000))
    r64.sys.currentEl = .el1 ∧ r64.cpu.pc = 0x2004 ∧
    r64.cpu.getReg (x 4) = 0x123456789ABCDEF0 ∧
    r128.sys.currentEl = .el1 ∧ r128.cpu.pc = 0x2004 ∧
    r128.cpu.getReg (x 4) = 0x123456789ABCDEF0 ∧
    r128.cpu.getReg (x 5) = 0x00EF0000 ∧
    r64W.cpu.pc = 0x2004 ∧ r64W.cpu.mem.read64 0x50200 = 0x5566 ∧
    r128W.cpu.pc = 0x2004 ∧ r128W.cpu.mem.read64 0x50210 = 0x7788 ∧
    r128W.cpu.mem.read64 0x50218 = 0x00990000 ∧
    r64.sys.ttbr0El1 = 0 ∧ r128.sys.ttbr1El1 = 0 := by
  native_decide

theorem ttbr_el12_el2_el3_host_and_nonhost :
    let en := scrD128enBit ||| scrHxenBit
    let rEl2Host64 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12)) (hcr := hcrE2hBit))
    let rEl2Host128 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12 true))
      (scr := scrD128enBit) (hcr := hcrE2hBit))
    let rEl2Host128Wr := ttbr12Run (ttbr12BankState .el2
      (encode (.msr .ttbr1El12 (x 2) true)) (scr := scrD128enBit)
      (hcr := hcrE2hBit) (x2 := 0x5555) (x3 := 0x00660000))
    let rEl2NoD128_64 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12)) (hcr := hcrE2hBit))
    let rEl2NoD128_128 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12 true)) (hcr := hcrE2hBit))
    let rEl2NoHost64 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12)))
    let rEl2NoHost128 := ttbr12Run (ttbr12BankState .el2
      (encode (.mrs (x 4) .ttbr0El12 true)) (scr := en))
    let rEl3Host := ttbr12Run (ttbr12BankState .el3
      (encode (.mrs (x 4) .ttbr1El12 true))
      (scr := scrD128enBit) (hcr := hcrE2hBit))
    let rEl3NoHost := ttbr12Run (ttbr12BankState .el3
      (encode (.mrs (x 4) .ttbr0El12)))
    rEl2Host64.sys.currentEl = .el2 ∧ rEl2Host64.cpu.pc = 0x2004 ∧
    rEl2Host64.cpu.getReg (x 4) = 0x1111 ∧
    rEl2Host128.sys.currentEl = .el2 ∧ rEl2Host128.cpu.pc = 0x2004 ∧
    rEl2Host128.cpu.getReg (x 4) = 0x1111 ∧
    rEl2Host128.cpu.getReg (x 5) = 0x00110000 ∧
    rEl2Host128Wr.sys.currentEl = .el2 ∧ rEl2Host128Wr.cpu.pc = 0x2004 ∧
    rEl2Host128Wr.sys.ttbr1El1 = 0x5555 ∧
    rEl2Host128Wr.sys128.ttbr1El1Hi = 0x00660000 ∧
    rEl2Host128Wr.sys.fgt2.ttbr1El2 = 0x4444 ∧
    rEl2Host128Wr.sys128.ttbr1El2Hi = 0x00440000 ∧
    rEl2NoD128_64.sys.currentEl = .el2 ∧ rEl2NoD128_64.cpu.pc = 0x2004 ∧
    rEl2NoD128_64.cpu.getReg (x 4) = 0x1111 ∧
    rEl2NoD128_128.sys.currentEl = .el3 ∧ rEl2NoD128_128.cpu.pc = 0x600400 ∧
    rEl2NoD128_128.sys.esrEl3 =
      esrForSysReg128Trap .ttbr0El12 false (x 4) ∧
    rEl2NoHost64.sys.currentEl = .el2 ∧ rEl2NoHost64.cpu.pc = 0x800200 ∧
    rEl2NoHost64.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2NoHost128.sys.currentEl = .el2 ∧ rEl2NoHost128.cpu.pc = 0x800200 ∧
    rEl2NoHost128.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3Host.sys.currentEl = .el3 ∧ rEl3Host.cpu.pc = 0x2004 ∧
    rEl3Host.cpu.getReg (x 4) = 0x2222 ∧
    rEl3Host.cpu.getReg (x 5) = 0x00220000 ∧
    rEl3NoHost.sys.currentEl = .el3 ∧ rEl3NoHost.cpu.pc = 0x600200 ∧
    rEl3NoHost.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide
