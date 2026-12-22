-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_S2PIE / FEAT_S2POE: S2PIR_EL2 and S2POR_EL1 encodings/access,
    VTCR_EL2.S2PIE/S2POE, SCR_EL3.PIEn, FGT nS2POR_EL1 bit 61, stage-2
    indirect base permissions and overlay checks (descriptor[54:53]::[51]::[6]
    and descriptor[62:59]), guest stage-2 TLB rechecks, and GCS stage-2
    permission integration. -/

theorem s2pie_encodings_and_constants :
    encode (.mrs (x 0) .s2pirEl2) = 0xD53CA2A0 ∧
    encode (.mrs (x 0) .s2porEl1) = 0xD538A2A0 ∧
    encode (.msr .s2pirEl2 (x 1)) = 0xD51CA2A1 ∧
    encode (.msr .s2porEl1 (x 1)) = 0xD518A2A1 ∧
    decode? 0xD53CA2A0 = some (.mrs (x 0) .s2pirEl2) ∧
    decode? 0xD538A2A0 = some (.mrs (x 0) .s2porEl1) ∧
    sysRegClass .s2pirEl2 = .el2 ∧
    sysRegClass .s2porEl1 = .el1 ∧
    vtcrEl2S2pieBit = (1 : UInt64) <<< 36 ∧
    vtcrEl2S2poeBit = (1 : UInt64) <<< 37 ∧
    vtcrEl2S2pieBit = 0x1000000000 ∧
    vtcrEl2S2poeBit = 0x2000000000 ∧
    (decodeS2Perm 0x2).r = true ∧ (decodeS2Perm 0x2).w = false ∧
    (decodeS2Perm 0x4).w = true ∧ (decodeS2Perm 0x4).r = false ∧
    (decodeS2Perm 0x9).r = true ∧ (decodeS2Perm 0x9).ux = true ∧
    (decodeS2Perm 0x9).px = false ∧
    (decodeS2Perm 0xA).px = true ∧ (decodeS2Perm 0xA).ux = false ∧
    (decodeS2Perm 0xC).r = true ∧ (decodeS2Perm 0xC).w = true ∧
    (decodeS2Perm 0xF).r = true ∧ (decodeS2Perm 0xF).w = true ∧
    (decodeS2Perm 0xF).px = true ∧ (decodeS2Perm 0xF).ux = true := by
  decide +kernel

abbrev s2State (el : ExceptionLevel) (s : S1PieRegs := {})
    (scr : UInt64 := 0) (hfgrtr hfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el, i := true }
             vbarEl1 := 0x500000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             scrEl3 := scr, hfgrtrEl2 := hfgrtr, hfgwtrEl2 := hfgwtr
             fgt2 := { s1pie := s } } }

abbrev s2RunWord (m : MachineState) (w : UInt32) (x1 : UInt64 := 0) : MachineState :=
  let m0 := { m with cpu := { m.cpu with mem := m.cpu.mem.write32 m.cpu.pc w, regs := m.cpu.regs.set (x 1) x1 } }
  match stepSystemWithSysRegs m0 with
  | .running m' => m'
  | _ => {}

abbrev s2RunInstr (m : MachineState) (i : Instr) (x1 : UInt64 := 0) : MachineState :=
  s2RunWord m (encode i) x1

theorem s2pie_sysreg_access_and_traps :
    let m2 := s2State .el2 {} (scrPienBit ||| scrTcr2enBit ||| scrHxenBit)
    let wPir := s2RunInstr m2 (.msr .s2pirEl2 (x 1)) 0x123456789ABCDEF0
    let rPir := s2RunWord { wPir with cpu := { wPir.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .s2pirEl2))
    let wPor := s2RunInstr m2 (.msr .s2porEl1 (x 1)) 0xFEDCBA9876543210
    let rPor := s2RunWord { wPor with cpu := { wPor.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .s2porEl1))
    let rId := s2RunWord m2 (encode (.mrs (x 0) .idAa64Mmfr3El1))
    -- EL1 access to S2POR_EL1 is allowed when SCR_EL3.PIEn=1.
    let m1 := s2State .el1 {} scrPienBit
    let rPorEl1 := s2RunWord m1 (encode (.mrs (x 0) .s2porEl1))
    let wPorEl1 := s2RunInstr m1 (.msr .s2porEl1 (x 1)) 0xAAAA5555AAAA5555
    let rPorEl1W := s2RunWord { wPorEl1 with cpu := { wPorEl1.cpu with pc := 0x2000 } }
      (encode (.mrs (x 0) .s2porEl1))
    -- EL1 S2POR_EL1 access with PIEn=0 traps to EL3.
    let m1NoPien := s2State .el1 {}
    let rPorEl1NoPien := s2RunWord m1NoPien (encode (.mrs (x 0) .s2porEl1))
    -- HFGRTR_EL2 bit 61 traps EL1 S2POR_EL1 read to EL2.
    let m1Fgt := s2State .el1 {} (scrPienBit ||| scrFgtenBit) ((1 : UInt64) <<< 61)
    let rPorEl1Fgt := s2RunWord m1Fgt (encode (.mrs (x 0) .s2porEl1))
    -- EL1 S2PIR_EL2 traps to EL2; EL2 with PIEn=0 traps to EL3.
    let rPirEl1 := s2RunWord m1 (encode (.mrs (x 0) .s2pirEl2))
    let m2NoPien := s2State .el2 {} (scrTcr2enBit ||| scrHxenBit)
    let rPirEl2NoPien := s2RunWord m2NoPien (encode (.mrs (x 0) .s2pirEl2))
    rPir.cpu.getReg (x 0) = 0x123456789ABCDEF0 ∧
    rPir.cpu.pc = 0x2004 ∧
    rPor.cpu.getReg (x 0) = 0xFEDCBA9876543210 ∧
    rId.cpu.getReg (x 0) = 0x0000000000111100 ∧
    rPorEl1.cpu.getReg (x 0) = 0 ∧ rPorEl1.cpu.pc = 0x2004 ∧
    rPorEl1W.cpu.getReg (x 0) = 0xAAAA5555AAAA5555 ∧
    rPorEl1NoPien.sys.currentEl = .el3 ∧
    rPorEl1NoPien.cpu.pc = 0x600400 ∧
    rPorEl1NoPien.sys.esrEl3 = esrForSysRegTrap .s2porEl1 false (x 0) ∧
    rPorEl1Fgt.sys.currentEl = .el2 ∧
    rPorEl1Fgt.cpu.pc = 0x800400 ∧
    rPorEl1Fgt.sys.esrEl2 = esrForSysRegTrap .s2porEl1 false (x 0) ∧
    rPirEl1.sys.currentEl = .el2 ∧
    rPirEl1.cpu.pc = 0x800400 ∧
    rPirEl1.sys.esrEl2 = esrForSysRegTrap .s2pirEl2 false (x 0) ∧
    rPirEl2NoPien.sys.currentEl = .el3 ∧
    rPirEl2NoPien.cpu.pc = 0x600400 ∧
    rPirEl2NoPien.sys.esrEl3 = esrForSysRegTrap .s2pirEl2 false (x 0) := by
  native_decide

def s2Tables (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  mem.write64 0x33028 leaf

def s2Leaf (pi : Nat) (po : Nat := 0) : UInt64 :=
  let piBits :=
    (if (pi &&& 8) != 0 then (1 : UInt64) <<< 54 else 0) |||
    (if (pi &&& 4) != 0 then (1 : UInt64) <<< 53 else 0) |||
    (if (pi &&& 2) != 0 then (1 : UInt64) <<< 51 else 0) |||
    (if (pi &&& 1) != 0 then (1 : UInt64) <<< 6 else 0)
  let poBits := (UInt64.ofNat (po &&& 0xF)) <<< 59
  (0x9000 : UInt64) ||| 0x403 ||| piBits ||| poBits

abbrev s2NibbleAt (perm idx : Nat) : UInt64 :=
  (UInt64.ofNat (perm &&& 0xF)) <<< UInt64.ofNat (4 * idx)

abbrev s2Perm (leaf : UInt64) (cfg : S2PermConfig) (access : AccessType)
    (priv : AccessPrivilege := .kernel) : Bool :=
  match translateStage2Access .g4k 0x30000 (s2Tables leaf) 0x5000 access priv cfg with
  | .ok _ _ => true
  | .fault _ => false

theorem s2pie_stage2_indirect_permissions :
    let leaf0 := s2Leaf 0
    let rw : S1PieRegs := { s2pirEl2 := s2NibbleAt 0xC 0 }
    let rwx : S1PieRegs := { s2pirEl2 := s2NibbleAt 0xF 0 }
    let rxp : S1PieRegs := { s2pirEl2 := s2NibbleAt 0xA 0 }
    let rxu : S1PieRegs := { s2pirEl2 := s2NibbleAt 0x9 0 }
    let wonly : S1PieRegs := { s2pirEl2 := s2NibbleAt 0x4 0 }
    let ronly : S1PieRegs := { s2pirEl2 := s2NibbleAt 0x8 0 }
    let mro : S1PieRegs := { s2pirEl2 := s2NibbleAt 0x2 0 }
    let rsvd : S1PieRegs := { s2pirEl2 := s2NibbleAt 0x5 0 }
    let cfgRw := S2PermConfig.make true vtcrEl2S2pieBit rw.s2pirEl2 0
    let cfgRwx := S2PermConfig.make true vtcrEl2S2pieBit rwx.s2pirEl2 0
    let cfgRxp := S2PermConfig.make true vtcrEl2S2pieBit rxp.s2pirEl2 0
    let cfgRxu := S2PermConfig.make true vtcrEl2S2pieBit rxu.s2pirEl2 0
    let cfgW := S2PermConfig.make true vtcrEl2S2pieBit wonly.s2pirEl2 0
    let cfgR := S2PermConfig.make true vtcrEl2S2pieBit ronly.s2pirEl2 0
    let cfgMro := S2PermConfig.make true vtcrEl2S2pieBit mro.s2pirEl2 0
    let cfgRsvd := S2PermConfig.make true vtcrEl2S2pieBit rsvd.s2pirEl2 0
    -- Index 10 selects descriptor bits [54:53,51,6], while nibble 0 is 0.
    let cfgIdx10 := S2PermConfig.make true vtcrEl2S2pieBit
      (s2NibbleAt 0xC 10) 0
    let leaf10 := s2Leaf 10
    -- PIEn=0 forces S2PIR to zero.
    let cfgNoPien := S2PermConfig.make false vtcrEl2S2pieBit rwx.s2pirEl2 0
    -- Direct mode ignores S2PIR/S2POR and S2POE without S2PIE.
    let cfgDirect := S2PermConfig.make true vtcrEl2S2poeBit 0 0
    s2Perm leaf0 cfgRw .read .kernel && s2Perm leaf0 cfgRw .write .kernel &&
    !s2Perm leaf0 cfgRw .execute .kernel &&
    s2Perm leaf0 cfgRw .read .user && s2Perm leaf0 cfgRw .write .user &&
    !s2Perm leaf0 cfgRw .execute .user &&
    s2Perm leaf0 cfgRwx .execute .kernel && s2Perm leaf0 cfgRwx .execute .user &&
    !s2Perm leaf0 cfgRxp .write .kernel &&
    s2Perm leaf0 cfgRxp .execute .kernel && !s2Perm leaf0 cfgRxp .execute .user &&
    !s2Perm leaf0 cfgRxu .execute .kernel && s2Perm leaf0 cfgRxu .execute .user &&
    !s2Perm leaf0 cfgRxu .write .kernel && s2Perm leaf0 cfgRxu .read .kernel &&
    !s2Perm leaf0 cfgW .read .kernel && s2Perm leaf0 cfgW .write .kernel &&
    !s2Perm leaf0 cfgW .execute .kernel &&
    s2Perm leaf0 cfgR .read .kernel && !s2Perm leaf0 cfgR .write .kernel &&
    s2Perm leaf0 cfgMro .read .kernel && !s2Perm leaf0 cfgMro .write .kernel &&
    !s2Perm leaf0 cfgRsvd .read .kernel && !s2Perm leaf0 cfgRsvd .write .kernel &&
    s2Perm leaf10 cfgIdx10 .read .kernel && s2Perm leaf10 cfgIdx10 .write .kernel &&
    !s2Perm leaf10 cfgIdx10 .execute .kernel &&
    !s2Perm leaf0 cfgNoPien .read .kernel &&
    s2Perm leaf0 cfgDirect .read .kernel &&
    s2Perm leaf0 cfgDirect .write .kernel := by
  native_decide

theorem s2poe_stage2_overlay_permissions :
    let leafPo5 := s2Leaf 0 5
    let vt := vtcrEl2S2pieBit ||| vtcrEl2S2poeBit
    let cfgAll := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0xF 5)
    let cfgR := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0x8 5)
    let cfgW := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0x4 5)
    let cfgRW := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0xC 5)
    let cfgZero := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0 5)
    let cfgBaseRW := S2PermConfig.make true vt
      (s2NibbleAt 0xC 0) (s2NibbleAt 0xF 5)
    -- Overlay disabled ignores S2POR_EL1.
    let cfgOff := S2PermConfig.make true vtcrEl2S2pieBit
      (s2NibbleAt 0xF 0) 0
    -- Wrong index (nibble 2 is zero, descriptor selects index 5).
    let cfgWrongIdx := S2PermConfig.make true vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0xF 2)
    -- PIEn=0 clears both S2PIR_EL2 and S2POR_EL1.
    let cfgNoPien := S2PermConfig.make false vt
      (s2NibbleAt 0xF 0) (s2NibbleAt 0xF 5)
    s2Perm leafPo5 cfgAll .read .kernel && s2Perm leafPo5 cfgAll .write .kernel &&
    s2Perm leafPo5 cfgAll .execute .kernel &&
    s2Perm leafPo5 cfgR .read .kernel && !s2Perm leafPo5 cfgR .write .kernel &&
    !s2Perm leafPo5 cfgR .execute .kernel &&
    !s2Perm leafPo5 cfgW .read .kernel && s2Perm leafPo5 cfgW .write .kernel &&
    !s2Perm leafPo5 cfgW .execute .kernel &&
    s2Perm leafPo5 cfgRW .read .kernel && s2Perm leafPo5 cfgRW .write .kernel &&
    !s2Perm leafPo5 cfgRW .execute .kernel &&
    !s2Perm leafPo5 cfgZero .read .kernel &&
    s2Perm leafPo5 cfgBaseRW .read .kernel && s2Perm leafPo5 cfgBaseRW .write .kernel &&
    !s2Perm leafPo5 cfgBaseRW .execute .kernel &&
    s2Perm leafPo5 cfgOff .read .kernel && s2Perm leafPo5 cfgOff .write .kernel &&
    s2Perm leafPo5 cfgOff .execute .kernel &&
    !s2Perm leafPo5 cfgWrongIdx .read .kernel &&
    !s2Perm leafPo5 cfgWrongIdx .write .kernel &&
    !s2Perm leafPo5 cfgNoPien .read .kernel &&
    !s2Perm leafPo5 cfgNoPien .write .kernel := by
  native_decide

def s2GuestMemory (s2leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 0x5403
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  let mem := mem.write64 0x33028 s2leaf
  let mem := mem.write64 0x9000 0xCAFEBABE12345678
  let mem := mem.write32 0x400004 (encode (.ldr64 (x 2) (x 1) 0))
  mem.write32 0x400008 (encode (.str64 (x 2) (x 1) 0))

def s2GuestVirt (s2leaf : UInt64) (s : S1PieRegs)
    (vtcr : UInt64 := vtcrEl2S2pieBit) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400004, sp := 0x7FFF_F000, mem := s2GuestMemory s2leaf,
                 regs := RegFile.zero.set (x 1) 0x1000 }
        sys := { currentEl := .el1
                 pstate := { el := .el1, spSel := true, i := true }
                 vbarEl1 := 0x500000, vbarEl2 := 0x800000
                 sctlrEl1 := 1, ttbr0El1 := 0x1000
                 scrEl3 := scrPienBit
                 fgt2 := { s1pie := s } } }
    el2 := { hcrEl2 := 1, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             vtcrEl2 := vtcr, inGuest := true }
    vgic := {}
    vtimer := {} }

abbrev s2GuestStep (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

theorem s2pie_guest_tlb_recheck :
    let sPir : S1PieRegs := { s2pirEl2 := s2NibbleAt 0xC 0 }
    let v0 := s2GuestVirt (s2Leaf 0) sPir
    let v1 := s2GuestStep v0
    let sDenied := { sPir with s2pirEl2 := s2NibbleAt 0 0 }
    let v2in := { v1 with
      host := { v1.host with
        cpu := { v1.host.cpu with pc := 0x400004 }
        sys := { v1.host.sys with fgt2 := { v1.host.sys.fgt2 with s1pie := sDenied } } } }
    let v2 := s2GuestStep v2in
    v1.host.cpu.getReg (x 2) = 0xCAFEBABE12345678 ∧
    v1.host.cpu.pc = 0x400008 ∧
    v1.vstlb.entries.length = 1 ∧
    v1.el2.inGuest = true ∧
    v2.host.sys.currentEl = .el2 ∧
    v2.host.cpu.pc = 0x800400 ∧
    v2.el2.inGuest = false ∧
    v2.el2.elrEl2 = 0x400004 ∧
    v2.el2.farEl2 = 0x1000 ∧
    v2.el2.esrEl2 = (0x9000000F : UInt32) ∧
    v2.vstlb.entries.length = 1 := by
  native_decide

theorem s2pie_gcs_stage2_permissions :
    let sStage : S1PieRegs :=
      { tcr2El1 := tcr2PieBit, pirEl1 := s2NibbleAt 0x9 0,
        s2pirEl2 := s2NibbleAt 0xC 0 }
    let v0 := s2GuestVirt (s2Leaf 0) sStage
    let v0 := { v0 with
      host := { v0.host with
        sys := { v0.host.sys with
          scrEl3 := scrPienBit ||| scrTcr2enBit ||| scrHxenBit,
          hcrxEl2 := hcrxTcr2enBit } } }
    let rWrite := v0.guestTranslateGcs 0x1000 true .kernel
    let sRO := { sStage with s2pirEl2 := s2NibbleAt 0x8 0 }
    let vRO := { v0 with
      host := { v0.host with
        sys := { v0.host.sys with fgt2 := { v0.host.sys.fgt2 with s1pie := sRO } } } }
    let rWriteRO := vRO.guestTranslateGcs 0x1000 true .kernel
    let wOk := match rWrite with
      | .ok pa _ => pa == 0x9000
      | _ => false
    let wFault := match rWriteRO with
      | .fault2 v' f =>
          f == .permission && v'.el2.inGuest == false &&
            v'.el2.farEl2 == 0x1000 &&
            v'.el2.esrEl2 == (0x9000004F : UInt32)
      | _ => false
    wOk && wFault := by
  native_decide
