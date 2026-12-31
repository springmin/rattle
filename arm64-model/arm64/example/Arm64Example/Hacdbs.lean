-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_HACDBS hardware accelerator for cleaning dirty state registers:
    HACDBSBR_EL2 and HACDBSCONS_EL2 encodings and field masks, SZ-based
    BADDR alignment, SCR_EL3.HACDBSEn bit 61 EL2 trap to EL3, EL0/EL1
    undefined access, EL1 NVx traps and NVMem redirection at offsets
    0x2F0/0x308, effective enable and aligned base helpers. -/

def hacdbsState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def hacdbsRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hacdbs_constants_and_encodings :
    scrHacdbsenBit = 0x2000000000000000 ∧
    hacdbsEnBit = 0x800 ∧
    hacdbsSzMask = 0xF ∧
    hacdbsBaddrMask = 0x00FFFFFFFFFFF000 ∧
    hacdbsConsMask = 0xC00000000007FFFF ∧
    nv2HacdbsbrOffset = 0x2F0 ∧
    nv2HacdbsconsOffset = 0x308 ∧
    encode (.mrs (x 0) .hacdbsbrEl2) = 0xD53C2380 ∧
    encode (.msr .hacdbsbrEl2 (x 1)) = 0xD51C2381 ∧
    encode (.mrs (x 0) .hacdbsconsEl2) = 0xD53C23A0 ∧
    encode (.msr .hacdbsconsEl2 (x 1)) = 0xD51C23A1 ∧
    decode? 0xD53C2380 = some (.mrs (x 0) .hacdbsbrEl2) ∧
    decode? 0xD51C2381 = some (.msr .hacdbsbrEl2 (x 1)) ∧
    decode? 0xD53C23A0 = some (.mrs (x 0) .hacdbsconsEl2) ∧
    decode? 0xD51C23A1 = some (.msr .hacdbsconsEl2 (x 1)) ∧
    sysRegClass .hacdbsbrEl2 = .el2 ∧
    sysRegClass .hacdbsconsEl2 = .el2 ∧
    ((({} : MachineState).idExt.idAa64Mmfr2El1 >>> 12) &&& 0xF) = 1 ∧
    hacdbsBaddrMaskForSz 0 = 0x00FFFFFFFFFFF000 ∧
    hacdbsBaddrMaskForSz 1 = 0x00FFFFFFFFFFE000 ∧
    hacdbsBaddrMaskForSz 9 = 0x00FFFFFFFFE00000 ∧
    hacdbsbrWritableValue 0xFFFFFFFFFFFFFFFF =
      0x00FFFFFFFFFFF80F ∧
    hacdbsbrWritableValue 0x00FFFFFFFFFFF800 =
      0x00FFFFFFFFFFF800 ∧
    hacdbsbrWritableValue 0x00FFFFFFFFFFF809 =
      0x00FFFFFFFFE00809 := by
  native_decide

theorem hacdbs_register_masks_and_helpers :
    let m0 := writeSysReg ({} : MachineState) .hacdbsbrEl2
      0xFFFFFFFFFFFFFFFF
    let mBase := writeSysReg ({} : MachineState) .hacdbsbrEl2
      0x00FFFFFFFFFFF809
    let mCons := writeSysReg m0 .hacdbsconsEl2 0xFFFFFFFFFFFFFFFF
    let mConsIdx := writeSysReg mCons .hacdbsconsEl2 0x7FFFF
    let rawState : MachineState :=
      { sys := { fgt2 := { hacdbsbrEl2 := 0x00FFFFFFFFFFF809 } } }
    let enabledState : MachineState :=
      { sys := { scrEl3 := scrHacdbsenBit,
                 fgt2 := { hacdbsbrEl2 := hacdbsEnBit ||| 0x1000 } } }
    let noScrState : MachineState :=
      { sys := { fgt2 := { hacdbsbrEl2 := hacdbsEnBit ||| 0x1000 } } }
    let noEnState : MachineState :=
      { sys := { scrEl3 := scrHacdbsenBit,
                 fgt2 := { hacdbsbrEl2 := 0x1000 } } }
    readSysReg m0 .hacdbsbrEl2 = 0x00FFFFFFFFFFF80F ∧
    readSysReg mBase .hacdbsbrEl2 = 0x00FFFFFFFFE00809 ∧
    hacdbsBaseAddress mBase = 0x00FFFFFFFFE00000 ∧
    hacdbsBaseAddress rawState = 0x00FFFFFFFFE00000 ∧
    readSysReg mCons .hacdbsconsEl2 = 0xC00000000007FFFF ∧
    readSysReg mConsIdx .hacdbsconsEl2 = 0x7FFFF ∧
    hacdbsEnabled enabledState = true ∧
    hacdbsEnabled noScrState = false ∧
    hacdbsEnabled noEnState = false := by
  native_decide

theorem hacdbs_access_traps_undefined_and_nv2 :
    let rdBr := encode (.mrs (x 0) .hacdbsbrEl2)
    let wrBr := encode (.msr .hacdbsbrEl2 (x 1))
    let rdCons := encode (.mrs (x 0) .hacdbsconsEl2)
    let wrCons := encode (.msr .hacdbsconsEl2 (x 1))
    -- EL0 is always UNDEFINED.
    let rEl0 := hacdbsRunWord (hacdbsState .el0 rdBr 0
      (scr := scrHacdbsenBit))
    -- EL1 with NV=0 is UNDEFINED.
    let rEl1NoNv := hacdbsRunWord (hacdbsState .el1 rdBr 0
      (scr := scrHacdbsenBit))
    -- EL1 with NVx 'xx1' but not '1x1' traps to EL2.
    let rEl1NvTrap := hacdbsRunWord (hacdbsState .el1 rdBr 0
      (hcr := hcrNvBit) (scr := scrHacdbsenBit))
    let rEl1Nv1Trap := hacdbsRunWord (hacdbsState .el1 wrBr 0x55
      (hcr := hcrNvBit ||| hcrNv1Bit))
    -- EL1 with NVx '1x1' redirects to NVMem 0x2F0/0x308.
    let mem := (Memory.zero.write64 0x1002F0 0x1122334455667788).write64
      0x100308 0xAABBCCDDEEFF0011
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let nv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let mNv5 := hacdbsState .el1 0 (hcr := nv5) (vncr := 0x100000)
      (mem := mem)
    let rNv5Br := hacdbsRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rdBr } }
    let rNv5Cons := hacdbsRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rdCons } }
    let mNv5W := hacdbsState .el1 0 0x77 (hcr := nv5)
      (vncr := 0x100000) (mem := mem)
    let rNv5Wr := hacdbsRunWord { mNv5W with cpu := { mNv5W.cpu with
      mem := mNv5W.cpu.mem.write32 0x2000 wrBr } }
    let mNv5Wc := hacdbsState .el1 0 0x99 (hcr := nv5)
      (vncr := 0x100000) (mem := mem)
    let rNv5ConsWr := hacdbsRunWord { mNv5Wc with cpu := { mNv5Wc.cpu with
      mem := mNv5Wc.cpu.mem.write32 0x2000 wrCons } }
    let mNv7 := hacdbsState .el1 0 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let rNv7Br := hacdbsRunWord { mNv7 with cpu := { mNv7.cpu with
      mem := mNv7.cpu.mem.write32 0x2000 rdBr } }
    -- EL2 with HACDBSEn=1 allows read/write.
    let mEl2Prep := writeSysReg
      (hacdbsState .el2 rdBr 0 (scr := scrHacdbsenBit))
      .hacdbsbrEl2 0x00FFFFFFFFFFF800
    let rEl2Rd := hacdbsRunWord mEl2Prep
    let rEl2Wr := hacdbsRunWord (hacdbsState .el2 wrBr
      0xFFFFFFFFFFFFFFFF (scr := scrHacdbsenBit))
    let mEl2ConsPrep := writeSysReg
      (hacdbsState .el2 rdCons 0 (scr := scrHacdbsenBit))
      .hacdbsconsEl2 0x12345
    let rEl2Cons := hacdbsRunWord mEl2ConsPrep
    -- EL2 with HACDBSEn=0 traps to EL3.
    let rEl2TrapR := hacdbsRunWord (hacdbsState .el2 rdBr 0)
    let rEl2TrapW := hacdbsRunWord (hacdbsState .el2 wrBr 0x55)
    -- EL3 direct access ignores HACDBSEn.
    let rEl3Wr := hacdbsRunWord (hacdbsState .el3 wrBr
      0xFFFFFFFFFFFFFFFF)
    let mEl3RdPrep := writeSysReg
      (hacdbsState .el3 rdCons 0) .hacdbsconsEl2 0xC000000000000123
    let rEl3Rd := hacdbsRunWord mEl3RdPrep
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NvTrap.sys.currentEl = .el2 ∧ rEl1NvTrap.cpu.pc = 0x800400 ∧
    rEl1NvTrap.sys.esrEl2 = esrForSysRegTrap .hacdbsbrEl2 false (x 0) ∧
    rEl1Nv1Trap.sys.currentEl = .el2 ∧ rEl1Nv1Trap.cpu.pc = 0x800400 ∧
    rEl1Nv1Trap.sys.esrEl2 = esrForSysRegTrap .hacdbsbrEl2 true (x 1) ∧
    nv2RedirectOffset? mNv5 .hacdbsbrEl2 = some 0x2F0 ∧
    nv2RedirectOffset? mNv5 .hacdbsconsEl2 = some 0x308 ∧
    nv2RedirectOffset? mNv7 .hacdbsbrEl2 = some 0x2F0 ∧
    nv2RedirectAddress? mNv5 .hacdbsbrEl2 = some 0x1002F0 ∧
    nv2RedirectAddress? mNv5 .hacdbsconsEl2 = some 0x100308 ∧
    rNv5Br.sys.currentEl = .el1 ∧ rNv5Br.cpu.pc = 0x2004 ∧
    rNv5Br.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rNv5Cons.cpu.getReg (x 0) = 0xAABBCCDDEEFF0011 ∧
    rNv5Wr.cpu.mem.read64 0x1002F0 = 0x77 ∧
    rNv5Wr.sys.fgt2.hacdbsbrEl2 = 0 ∧
    rNv5ConsWr.cpu.mem.read64 0x100308 = 0x99 ∧
    rNv5ConsWr.sys.fgt2.hacdbsconsEl2 = 0 ∧
    rNv7Br.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Rd.cpu.getReg (x 0) = 0x00FFFFFFFFFFF800 ∧
    rEl2Wr.sys.currentEl = .el2 ∧ rEl2Wr.cpu.pc = 0x2004 ∧
    rEl2Wr.sys.fgt2.hacdbsbrEl2 = 0x00FFFFFFFFFFF80F ∧
    rEl2Cons.sys.currentEl = .el2 ∧ rEl2Cons.cpu.pc = 0x2004 ∧
    rEl2Cons.cpu.getReg (x 0) = 0x12345 ∧
    rEl2TrapR.sys.currentEl = .el3 ∧ rEl2TrapR.cpu.pc = 0x600400 ∧
    rEl2TrapR.sys.esrEl3 = esrForSysRegTrap .hacdbsbrEl2 false (x 0) ∧
    rEl2TrapW.sys.currentEl = .el3 ∧ rEl2TrapW.cpu.pc = 0x600400 ∧
    rEl2TrapW.sys.esrEl3 = esrForSysRegTrap .hacdbsbrEl2 true (x 1) ∧
    rEl2TrapW.sys.fgt2.hacdbsbrEl2 = 0 ∧
    rEl3Wr.sys.currentEl = .el3 ∧ rEl3Wr.cpu.pc = 0x2004 ∧
    rEl3Wr.sys.fgt2.hacdbsbrEl2 = 0x00FFFFFFFFFFF80F ∧
    rEl3Rd.sys.currentEl = .el3 ∧ rEl3Rd.cpu.pc = 0x2004 ∧
    rEl3Rd.cpu.getReg (x 0) = 0xC000000000000123 := by
  native_decide
