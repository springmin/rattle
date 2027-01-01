-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_HDBSS hardware dirty state tracking structure registers:
    HDBSSBR_EL2 and HDBSSPROD_EL2 encodings and field masks, SZ-based
    BADDR alignment, FSC/INDEX fields, SCR_EL3.HDBSSEn bit 60 EL2 trap to
    EL3, EL0/EL1 undefined access, EL1 NVx traps and NVMem redirection at
    offsets 0x2E0/0x300, VTCR_EL2.HDBSS bit 45 effective gating with
    {HA,HD}, and ID_AA64MMFR1_EL1.HAFDBS=0b0100 reporting. -/

def hdbssState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (scr : UInt64 := 0) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, scrEl3 := scr, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def hdbssRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hdbss_constants_encodings_and_id :
    scrHdbssenBit = 0x1000000000000000 ∧
    hdbssBaddrMask = 0x00FFFFFFFFFFF000 ∧
    hdbssSzMask = 0xF ∧
    hdbssProdMask = 0xFC07FFFF ∧
    hdbssProdFscMask = 0xFC000000 ∧
    hdbssProdIndexMask = 0x7FFFF ∧
    hdbssFscExternalAbort = 0x40000000 ∧
    hdbssFscGpf = 0xA0000000 ∧
    vtcrEl2HdbssBit = 0x200000000000 ∧
    nv2HdbssbrOffset = 0x2E0 ∧
    nv2HdbssprodOffset = 0x300 ∧
    encode (.mrs (x 0) .hdbssbrEl2) = 0xD53C2340 ∧
    encode (.msr .hdbssbrEl2 (x 1)) = 0xD51C2341 ∧
    encode (.mrs (x 0) .hdbssprodEl2) = 0xD53C2360 ∧
    encode (.msr .hdbssprodEl2 (x 1)) = 0xD51C2361 ∧
    decode? 0xD53C2340 = some (.mrs (x 0) .hdbssbrEl2) ∧
    decode? 0xD51C2341 = some (.msr .hdbssbrEl2 (x 1)) ∧
    decode? 0xD53C2360 = some (.mrs (x 0) .hdbssprodEl2) ∧
    decode? 0xD51C2361 = some (.msr .hdbssprodEl2 (x 1)) ∧
    sysRegClass .hdbssbrEl2 = .el2 ∧
    sysRegClass .hdbssprodEl2 = .el2 ∧
    readSysReg ({} : MachineState) .idAa64Mmfr1El1 =
      0x100000011114 ∧
    ((({} : MachineState).idExt.idAa64Mmfr1El1) &&& 0xF) = 4 ∧
    Chip.neoverseN2.idExtRegs.idAa64Mmfr1El1 = 0x100000011114 ∧
    Chip.cortexA53.idExtRegs.idAa64Mmfr1El1 = 0x11112 := by
  native_decide

theorem hdbss_register_masks_helpers_and_vtcr_gating :
    let mAll := writeSysReg ({} : MachineState) .hdbssbrEl2
      0xFFFFFFFFFFFFFFFF
    let mSz0 := writeSysReg ({} : MachineState) .hdbssbrEl2
      0x00FFFFFFFFFFF000
    let mSz9 := writeSysReg ({} : MachineState) .hdbssbrEl2
      0x00FFFFFFFFFFF009
    let mProd := writeSysReg ({} : MachineState) .hdbssprodEl2
      0xFFFFFFFFFFFFFFFF
    let mProdExt := writeSysReg ({} : MachineState) .hdbssprodEl2
      (hdbssFscExternalAbort ||| 0x123)
    let mProdGpf := writeSysReg ({} : MachineState) .hdbssprodEl2
      (hdbssFscGpf ||| 0x456)
    let mk (scr vtcr : UInt64) : MachineState :=
      { sys := { scrEl3 := scr, vtcrEl2 := vtcr } }
    let vtcrAll := vtcrEl2HdbssBit ||| vtcrEl2HaBit ||| vtcrEl2HdBit
    readSysReg mAll .hdbssbrEl2 = 0x00FFFFFFFFFFF00F ∧
    readSysReg mSz0 .hdbssbrEl2 = 0x00FFFFFFFFFFF000 ∧
    hdbssBaseAddress mSz0 = 0x00FFFFFFFFFFF000 ∧
    readSysReg mSz9 .hdbssbrEl2 = 0x00FFFFFFFFE00009 ∧
    hdbssBaseAddress mSz9 = 0x00FFFFFFFFE00000 ∧
    hdbssBaddrMaskForSz 0 = 0x00FFFFFFFFFFF000 ∧
    hdbssBaddrMaskForSz 1 = 0x00FFFFFFFFFFE000 ∧
    hdbssBaddrMaskForSz 9 = 0x00FFFFFFFFE00000 ∧
    readSysReg mProd .hdbssprodEl2 = 0xFC07FFFF ∧
    hdbssProdFsc mProd = 0xFC000000 ∧ hdbssProdIndex mProd = 0x7FFFF ∧
    hdbssProdFsc mProdExt = 0x40000000 ∧ hdbssProdIndex mProdExt = 0x123 ∧
    hdbssProdFsc mProdGpf = 0xA0000000 ∧ hdbssProdIndex mProdGpf = 0x456 ∧
    hdbssEnabled (mk scrHdbssenBit 0) = true ∧
    hdbssEnabled (mk 0 0) = false ∧
    hdbssVtcrEffective (mk scrHdbssenBit vtcrEl2HdbssBit) = true ∧
    hdbssVtcrEffective (mk scrHdbssenBit 0) = false ∧
    hdbssVtcrEffective (mk 0 vtcrEl2HdbssBit) = false ∧
    hdbssTranslationActive (mk scrHdbssenBit vtcrAll) = true ∧
    hdbssTranslationActive
      (mk scrHdbssenBit (vtcrEl2HdbssBit ||| vtcrEl2HaBit)) = false ∧
    hdbssTranslationActive
      (mk scrHdbssenBit (vtcrEl2HdbssBit ||| vtcrEl2HdBit)) = false ∧
    hdbssTranslationActive (mk 0 vtcrAll) = false := by
  native_decide

theorem hdbss_access_traps_undefined_and_nv2 :
    let rdBr := encode (.mrs (x 0) .hdbssbrEl2)
    let wrBr := encode (.msr .hdbssbrEl2 (x 1))
    let rdProd := encode (.mrs (x 0) .hdbssprodEl2)
    let wrProd := encode (.msr .hdbssprodEl2 (x 1))
    let rEl0 := hdbssRunWord (hdbssState .el0 rdBr 0
      (scr := scrHdbssenBit))
    let rEl1NoNv := hdbssRunWord (hdbssState .el1 rdBr 0
      (scr := scrHdbssenBit))
    let rEl1NvTrap := hdbssRunWord (hdbssState .el1 rdBr 0
      (hcr := hcrNvBit) (scr := scrHdbssenBit))
    let rEl1Nv1Trap := hdbssRunWord (hdbssState .el1 wrBr 0x55
      (hcr := hcrNvBit ||| hcrNv1Bit))
    let mem := (Memory.zero.write64 0x1002E0 0x1122334455667788).write64
      0x100300 0xAABBCCDDEEFF0011
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let nv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let mNv5 := hdbssState .el1 0 (hcr := nv5) (vncr := 0x100000)
      (mem := mem)
    let rNv5Br := hdbssRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rdBr } }
    let rNv5Prod := hdbssRunWord { mNv5 with cpu := { mNv5.cpu with
      mem := mNv5.cpu.mem.write32 0x2000 rdProd } }
    let mNv5W := hdbssState .el1 0 0x77 (hcr := nv5)
      (vncr := 0x100000) (mem := mem)
    let rNv5Wr := hdbssRunWord { mNv5W with cpu := { mNv5W.cpu with
      mem := mNv5W.cpu.mem.write32 0x2000 wrBr } }
    let mNv5Wp := hdbssState .el1 0 0x99 (hcr := nv5)
      (vncr := 0x100000) (mem := mem)
    let rNv5ProdWr := hdbssRunWord { mNv5Wp with cpu := { mNv5Wp.cpu with
      mem := mNv5Wp.cpu.mem.write32 0x2000 wrProd } }
    let mNv7 := hdbssState .el1 0 (hcr := nv7) (vncr := 0x100000)
      (mem := mem)
    let rNv7Br := hdbssRunWord { mNv7 with cpu := { mNv7.cpu with
      mem := mNv7.cpu.mem.write32 0x2000 rdBr } }
    let rNv1Off := nv2RedirectOffset?
      (hdbssState .el1 0 (hcr := hcrNvBit)) .hdbssbrEl2
    -- EL2 with HDBSSEn=1 allows access.
    let mEl2Prep := writeSysReg
      (hdbssState .el2 rdBr 0 (scr := scrHdbssenBit))
      .hdbssbrEl2 0x00FFFFFFFFFFF000
    let rEl2Rd := hdbssRunWord mEl2Prep
    let rEl2Wr := hdbssRunWord (hdbssState .el2 wrBr
      0xFFFFFFFFFFFFFFFF (scr := scrHdbssenBit))
    let rEl2Prod := hdbssRunWord (hdbssState .el2 wrProd
      0xFFFFFFFFFFFFFFFF (scr := scrHdbssenBit))
    -- EL2 with HDBSSEn=0 traps to EL3.
    let rEl2TrapR := hdbssRunWord (hdbssState .el2 rdBr 0)
    let rEl2TrapW := hdbssRunWord (hdbssState .el2 wrBr 0x55)
    -- EL3 direct access ignores HDBSSEn.
    let rEl3Wr := hdbssRunWord (hdbssState .el3 wrBr
      0xFFFFFFFFFFFFFFFF)
    let mEl3Prod := writeSysReg
      (hdbssState .el3 rdProd 0) .hdbssprodEl2 0xFC000123
    let rEl3Prod := hdbssRunWord mEl3Prod
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NvTrap.sys.currentEl = .el2 ∧ rEl1NvTrap.cpu.pc = 0x800400 ∧
    rEl1NvTrap.sys.esrEl2 = esrForSysRegTrap .hdbssbrEl2 false (x 0) ∧
    rEl1Nv1Trap.sys.currentEl = .el2 ∧ rEl1Nv1Trap.cpu.pc = 0x800400 ∧
    rEl1Nv1Trap.sys.esrEl2 = esrForSysRegTrap .hdbssbrEl2 true (x 1) ∧
    nv2RedirectOffset? mNv5 .hdbssbrEl2 = some 0x2E0 ∧
    nv2RedirectOffset? mNv5 .hdbssprodEl2 = some 0x300 ∧
    nv2RedirectOffset? mNv7 .hdbssbrEl2 = some 0x2E0 ∧
    nv2RedirectAddress? mNv5 .hdbssbrEl2 = some 0x1002E0 ∧
    nv2RedirectAddress? mNv5 .hdbssprodEl2 = some 0x100300 ∧
    rNv1Off = none ∧
    rNv5Br.sys.currentEl = .el1 ∧ rNv5Br.cpu.pc = 0x2004 ∧
    rNv5Br.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rNv5Prod.cpu.getReg (x 0) = 0xAABBCCDDEEFF0011 ∧
    rNv5Wr.cpu.mem.read64 0x1002E0 = 0x77 ∧
    rNv5Wr.sys.fgt2.hdbssbrEl2 = 0 ∧
    rNv5ProdWr.cpu.mem.read64 0x100300 = 0x99 ∧
    rNv5ProdWr.sys.fgt2.hdbssprodEl2 = 0 ∧
    rNv7Br.cpu.getReg (x 0) = 0x1122334455667788 ∧
    rEl2Rd.sys.currentEl = .el2 ∧ rEl2Rd.cpu.pc = 0x2004 ∧
    rEl2Rd.cpu.getReg (x 0) = 0x00FFFFFFFFFFF000 ∧
    rEl2Wr.sys.currentEl = .el2 ∧ rEl2Wr.cpu.pc = 0x2004 ∧
    rEl2Wr.sys.fgt2.hdbssbrEl2 = 0x00FFFFFFFFFFF00F ∧
    rEl2Prod.sys.currentEl = .el2 ∧ rEl2Prod.cpu.pc = 0x2004 ∧
    rEl2Prod.sys.fgt2.hdbssprodEl2 = 0xFC07FFFF ∧
    rEl2TrapR.sys.currentEl = .el3 ∧ rEl2TrapR.cpu.pc = 0x600400 ∧
    rEl2TrapR.sys.esrEl3 = esrForSysRegTrap .hdbssbrEl2 false (x 0) ∧
    rEl2TrapW.sys.currentEl = .el3 ∧ rEl2TrapW.cpu.pc = 0x600400 ∧
    rEl2TrapW.sys.esrEl3 = esrForSysRegTrap .hdbssbrEl2 true (x 1) ∧
    rEl2TrapW.sys.fgt2.hdbssbrEl2 = 0 ∧
    rEl3Wr.sys.currentEl = .el3 ∧ rEl3Wr.cpu.pc = 0x2004 ∧
    rEl3Wr.sys.fgt2.hdbssbrEl2 = 0x00FFFFFFFFFFF00F ∧
    rEl3Prod.sys.currentEl = .el3 ∧ rEl3Prod.cpu.pc = 0x2004 ∧
    rEl3Prod.cpu.getReg (x 0) = 0xFC000123 ∧
    rEl3Prod.cpu.getReg (x 0) &&& 0xFC000000 = 0xFC000000 := by
  native_decide
