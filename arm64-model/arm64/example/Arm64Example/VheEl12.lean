-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_VHE EL12 aliases for SCTLR/SCTLR2/CPACR/TCR/MAIR/SMCR/VBAR/ELR/
    SPSR/ESR/FAR and the auxiliary EL1 registers: encodings and decoding,
    EL1 NV2 memory redirection / EL2 traps / non-NV undefined, EL2/EL3 host
    access to the EL1 bank, and feature-specific traps. -/

def el12SpsrPState : PState :=
  { n := true, z := true, c := false, v := true, el := .el1, spSel := true }

def el12State (el : ExceptionLevel) (w : UInt32)
    (x2 x3 : UInt64 := 0) (scr hcr hcrx cptr3 vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 2) x2).set (x 3) x3)
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             sctlrEl1 := 0x1011,
             fgt2 := { sctlr2El1 := 0x1022 },
             cpacrEl1 := 0x1033, tcrEl1 := 0x1044, mairEl1 := 0x1055,
             smcrEl1 := 0x1066, elrEl1 := 0x1088,
             spsrEl1 := el12SpsrPState,
             esrEl1 := 0x12345678, farEl1 := 0x1099,
             contextidrEl1 := 0x10AA, afsr0El1 := 0x10BB,
             afsr1El1 := 0x10CC, amairEl1 := 0x10DD,
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             cptrEl3 := cptr3, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def el12Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def el12Ids : List SysRegId :=
  [.sctlrEl12, .sctlr2El12, .cpacrEl12, .tcrEl12, .mairEl12, .smcrEl12,
   .vbarEl12, .elrEl12, .spsrEl12, .esrEl12, .farEl12,
   .contextidrEl12, .afsr0El12, .afsr1El12, .amairEl12]

def el12Codes : List (SysRegId × UInt32) :=
  [(.sctlrEl12, 0xD53D1000), (.sctlr2El12, 0xD53D1060),
   (.cpacrEl12, 0xD53D1040), (.tcrEl12, 0xD53D2040),
   (.mairEl12, 0xD53DA200), (.smcrEl12, 0xD53D12C0),
   (.vbarEl12, 0xD53DC000), (.elrEl12, 0xD53D4020),
   (.spsrEl12, 0xD53D4000), (.esrEl12, 0xD53D5200),
   (.farEl12, 0xD53D6000), (.contextidrEl12, 0xD53DD020),
   (.afsr0El12, 0xD53D5100), (.afsr1El12, 0xD53D5120),
   (.amairEl12, 0xD53DA300)]

def el12Nv2Offsets : List (SysRegId × UInt64) :=
  [(.sctlrEl12, 0x110), (.sctlr2El12, 0x278), (.cpacrEl12, 0x100),
   (.tcrEl12, 0x120), (.mairEl12, 0x140), (.smcrEl12, 0x1F0),
   (.vbarEl12, 0x250), (.elrEl12, 0x230), (.spsrEl12, 0x160),
   (.esrEl12, 0x138), (.farEl12, 0x220), (.contextidrEl12, 0x108),
   (.afsr0El12, 0x128), (.afsr1El12, 0x130), (.amairEl12, 0x148)]

def el12ExpectedRead (id : SysRegId) : UInt64 :=
  match id with
  | .sctlrEl12 => 0x1011
  | .sctlr2El12 => 0x1022
  | .cpacrEl12 => 0x1033
  | .tcrEl12 => 0x1044
  | .mairEl12 => 0x1055
  | .smcrEl12 => 0x1066
  | .vbarEl12 => 0x400000
  | .elrEl12 => 0x1088
  | .spsrEl12 => packPState el12SpsrPState
  | .esrEl12 => 0x12345678
  | .farEl12 => 0x1099
  | .contextidrEl12 => 0x10AA
  | .afsr0El12 => 0x10BB
  | .afsr1El12 => 0x10CC
  | .amairEl12 => 0x10DD
  | _ => 0

theorem el12_encodings_and_class :
    el12Codes.all (fun p =>
      encode (.mrs (x 0) p.1) = p.2 ∧
      encode (.msr p.1 (x 1)) = (p.2 - 0x00200000) ||| 1 ∧
      decode? p.2 = some (.mrs (x 0) p.1) ∧
      sysRegClass p.1 = .el2 ∧ isVheEl12Alias p.1 = true) = true := by
  native_decide

theorem el12_el1_undefined_and_nv2 :
    let hcrNv5 := hcrNvBit ||| hcrNv2Bit
    let hcrNv7 := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let noNvUndef := el12Ids.all fun id =>
      let m := el12Run (el12State .el1 (encode (.mrs (x 4) id)))
      m.sys.currentEl == .el1 && m.cpu.pc == 0x400200 &&
        m.sys.esrEl1 == esrForUndefinedInstruction
    let nv7Traps := el12Ids.all fun id =>
      let m := el12Run (el12State .el1 (encode (.mrs (x 4) id))
        (hcr := hcrNv7))
      m.sys.currentEl == .el2 && m.cpu.pc == 0x800400 &&
        m.sys.esrEl2 == esrForSysRegTrap id false (x 4)
    let nv2Reads := el12Nv2Offsets.all fun p =>
      let id := p.1
      let off := p.2
      let val := 0xA5A50000 + off
      let mem := Memory.zero.write64 (0x50000 + off) val
      let m := el12Run (el12State .el1 (encode (.mrs (x 4) id))
        (hcr := hcrNv5) (vncr := 0x50000) (mem := mem))
      m.sys.currentEl == .el1 && m.cpu.pc == 0x2004 &&
        m.cpu.getReg (x 4) == val &&
        nv2RedirectOffset? (el12State .el1 0 (hcr := hcrNv5)) id == some off
    let nv2Write := el12Run (el12State .el1
      (encode (.msr .sctlrEl12 (x 2))) 0x5566
      (hcr := hcrNv5) (vncr := 0x50000))
    noNvUndef = true ∧ nv7Traps = true ∧ nv2Reads = true ∧
    nv2Write.sys.currentEl = .el1 ∧ nv2Write.cpu.pc = 0x2004 ∧
    nv2Write.cpu.mem.read64 0x50110 = 0x5566 ∧
    nv2Write.sys.sctlrEl1 = 0x1011 := by
  native_decide

theorem el12_el2_el3_host_access :
    let hcrHost := hcrE2hBit
    let readAll (el : ExceptionLevel) : Bool :=
      el12Ids.all fun id =>
        let m := el12Run (el12State el (encode (.mrs (x 4) id))
          (scr := scrSctlr2enBit) (hcr := hcrHost))
        m.sys.currentEl == el && m.cpu.pc == 0x2004 &&
          m.cpu.getReg (x 4) == el12ExpectedRead id
    let nonHost2 := el12Ids.all fun id =>
      let m := el12Run (el12State .el2 (encode (.mrs (x 4) id)))
      m.sys.currentEl == .el2 && m.cpu.pc == 0x800200 &&
        m.sys.esrEl2 == esrForUndefinedInstruction
    let nonHost3 := el12Ids.all fun id =>
      let m := el12Run (el12State .el3 (encode (.mrs (x 4) id)))
      m.sys.currentEl == .el3 && m.cpu.pc == 0x600200 &&
        m.sys.esrEl3 == esrForUndefinedInstruction
    let writeAt2 (id : SysRegId) (x2 : UInt64) : MachineState :=
      el12Run (el12State .el2 (encode (.msr id (x 2))) x2 0
        (scr := scrSctlr2enBit) (hcr := hcrHost))
    let wSctlr := writeAt2 .sctlrEl12 0x5566
    let wSctlr2 := writeAt2 .sctlr2El12 0xFFFF
    let wCpacr := writeAt2 .cpacrEl12 0x6677
    let wTcr := writeAt2 .tcrEl12 0x7788
    let wMair := writeAt2 .mairEl12 0x8899
    let wSmcr := writeAt2 .smcrEl12 0x99AA
    let wVbar := writeAt2 .vbarEl12 0x400123
    let wElr := writeAt2 .elrEl12 0xAABB
    let wSpsr := writeAt2 .spsrEl12 0xF0000001
    let wEsr := writeAt2 .esrEl12 0x12345678
    let wFar := writeAt2 .farEl12 0xBBCC
    let wCtx := writeAt2 .contextidrEl12 0xCCDD
    let wAfsr0 := writeAt2 .afsr0El12 0xDDEE
    let wAfsr1 := writeAt2 .afsr1El12 0xEEFF
    let wAmair := writeAt2 .amairEl12 0xFF00
    readAll .el2 = true ∧ readAll .el3 = true ∧
    nonHost2 = true ∧ nonHost3 = true ∧
    wSctlr.sys.sctlrEl1 = 0x5566 ∧
    wSctlr2.sys.fgt2.sctlr2El1 = (0xFFFF &&& sctlr2WritableMask) ∧
    wCpacr.sys.cpacrEl1 = 0x6677 ∧ wTcr.sys.tcrEl1 = 0x7788 ∧
    wMair.sys.mairEl1 = 0x8899 ∧ wSmcr.sys.smcrEl1 = 0x99AA ∧
    wVbar.sys.vbarEl1 = 0x400123 ∧ wElr.sys.elrEl1 = 0xAABB ∧
    wSpsr.sys.spsrEl1.n = true ∧ wSpsr.sys.spsrEl1.z = true ∧
    wSpsr.sys.spsrEl1.c = true ∧ wSpsr.sys.spsrEl1.v = true ∧
    wSpsr.sys.spsrEl1.spSel = true ∧
    wEsr.sys.esrEl1 = (0x12345678 : UInt32) ∧ wFar.sys.farEl1 = 0xBBCC ∧
    wCtx.sys.contextidrEl1 = 0xCCDD ∧ wAfsr0.sys.afsr0El1 = 0xDDEE ∧
    wAfsr1.sys.afsr1El1 = 0xEEFF ∧ wAmair.sys.amairEl1 = 0xFF00 := by
  native_decide

theorem el12_feature_specific_traps :
    let cpTrap := el12Run (el12State .el2
      (encode (.mrs (x 4) .cpacrEl12))
      (hcr := hcrE2hBit) (cptr3 := cptrTcpacBit))
    let cpOk := el12Run (el12State .el2
      (encode (.mrs (x 4) .cpacrEl12)) (hcr := hcrE2hBit))
    let sctlr2Trap := el12Run (el12State .el2
      (encode (.mrs (x 4) .sctlr2El12)) (hcr := hcrE2hBit))
    let sctlr2Ok := el12Run (el12State .el2
      (encode (.mrs (x 4) .sctlr2El12)) (scr := scrSctlr2enBit)
      (hcr := hcrE2hBit))
    cpTrap.sys.currentEl = .el3 ∧ cpTrap.cpu.pc = 0x600400 ∧
    cpTrap.sys.esrEl3 = esrForSysRegTrap .cpacrEl12 false (x 4) ∧
    cpOk.sys.currentEl = .el2 ∧ cpOk.cpu.pc = 0x2004 ∧
    cpOk.cpu.getReg (x 4) = 0x1033 ∧
    sctlr2Trap.sys.currentEl = .el3 ∧ sctlr2Trap.cpu.pc = 0x600400 ∧
    sctlr2Trap.sys.esrEl3 = esrForSysRegTrap .sctlr2El12 false (x 4) ∧
    sctlr2Ok.sys.currentEl = .el2 ∧ sctlr2Ok.cpu.pc = 0x2004 ∧
    sctlr2Ok.cpu.getReg (x 4) = 0x1022 := by
  native_decide
