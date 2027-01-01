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
    (x2 x3 : UInt64 := 0) (scr hcr hcrx : UInt64 := 0)
    (cptr3 : UInt64 := 0x1100) (cptr2 : UInt64 := 0x03330000)
    (mdcr3 : UInt64 := 0x300001080) (vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 2) x2).set (x 3) x3)
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             sctlrEl1 := 0x1011,
             fgt2 := { sctlr2El1 := 0x1022, scxtnumEl1 := 0x1133,
                       pfarEl1 := 0x1144, brbcrEl1 := 0x7B,
                       pmscrEl1 := 0x7B, mpam1El1 := 0x5,
                       mpam3El3 := 0,
                       spmu := { spmaccessrEl1 := 1 } },
             mte := { tfsrEl1 := 0x1 },
             zcrEl1 := 0xF, cntkctlEl1 := 0x1122,
             cpacrEl1 := 0x1033, tcrEl1 := 0x1044, mairEl1 := 0x1055,
             smcrEl1 := 0x1066, elrEl1 := 0x1088,
             spsrEl1 := el12SpsrPState,
             esrEl1 := 0x12345678, farEl1 := 0x1099,
             contextidrEl1 := 0x10AA, afsr0El1 := 0x10BB,
             afsr1El1 := 0x10CC, amairEl1 := 0x10DD,
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx, mdcrEl3 := mdcr3,
             cptrEl2 := cptr2, cptrEl3 := cptr3, vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def el12Run (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def el12Ids : List SysRegId :=
  [.sctlrEl12, .sctlr2El12, .cpacrEl12, .tcrEl12, .mairEl12, .smcrEl12,
   .vbarEl12, .elrEl12, .spsrEl12, .esrEl12, .farEl12,
   .contextidrEl12, .afsr0El12, .afsr1El12, .amairEl12,
   .zcrEl12, .tfsrEl12, .cntkctlEl12, .scxtnumEl12, .pfarEl12,
   .brbcrEl12, .pmscrEl12, .mpam1El12, .spmaccessrEl12]

def el12Codes : List (SysRegId × UInt32) :=
  [(.sctlrEl12, 0xD53D1000), (.sctlr2El12, 0xD53D1060),
   (.cpacrEl12, 0xD53D1040), (.tcrEl12, 0xD53D2040),
   (.mairEl12, 0xD53DA200), (.smcrEl12, 0xD53D12C0),
   (.vbarEl12, 0xD53DC000), (.elrEl12, 0xD53D4020),
   (.spsrEl12, 0xD53D4000), (.esrEl12, 0xD53D5200),
   (.farEl12, 0xD53D6000), (.contextidrEl12, 0xD53DD020),
   (.afsr0El12, 0xD53D5100), (.afsr1El12, 0xD53D5120),
   (.amairEl12, 0xD53DA300), (.zcrEl12, 0xD53D1200),
   (.tfsrEl12, 0xD53D5600), (.cntkctlEl12, 0xD53DE100),
   (.scxtnumEl12, 0xD53DD0E0), (.pfarEl12, 0xD53D60A0),
   (.brbcrEl12, 0xD5359000), (.pmscrEl12, 0xD53D9900),
   (.mpam1El12, 0xD53DA500), (.spmaccessrEl12, 0xD5359D60)]

def el12Nv2Offsets : List (SysRegId × UInt64) :=
  [(.sctlrEl12, 0x110), (.sctlr2El12, 0x278), (.cpacrEl12, 0x100),
   (.tcrEl12, 0x120), (.mairEl12, 0x140), (.smcrEl12, 0x1F0),
   (.vbarEl12, 0x250), (.elrEl12, 0x230), (.spsrEl12, 0x160),
   (.esrEl12, 0x138), (.farEl12, 0x220), (.contextidrEl12, 0x108),
   (.afsr0El12, 0x128), (.afsr1El12, 0x130), (.amairEl12, 0x148),
   (.zcrEl12, 0x1E0), (.tfsrEl12, 0x190), (.scxtnumEl12, 0x188),
   (.pfarEl12, 0x2D0), (.brbcrEl12, 0x8E0), (.pmscrEl12, 0x828),
   (.mpam1El12, 0x900), (.spmaccessrEl12, 0x8E8)]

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
  | .zcrEl12 => 0xF
  | .tfsrEl12 => 0x1
  | .cntkctlEl12 => 0x1122
  | .scxtnumEl12 => 0x1133
  | .pfarEl12 => 0x1144
  | .brbcrEl12 => 0x7B
  | .pmscrEl12 => 0x7B
  | .mpam1El12 => 0x5
  | .spmaccessrEl12 => 0x1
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
      let scrOn := scrSctlr2enBit ||| scrAtaBit ||| scrEnscxtBit |||
        scrPfarenBit
      el12Ids.all fun id =>
        let m := el12Run (el12State el (encode (.mrs (x 4) id))
          (scr := scrOn) (hcr := hcrHost))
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
    let scrOn := scrSctlr2enBit ||| scrAtaBit ||| scrEnscxtBit |||
      scrPfarenBit
    let writeAt2 (id : SysRegId) (x2 : UInt64) : MachineState :=
      el12Run (el12State .el2 (encode (.msr id (x 2))) x2 0
        (scr := scrOn) (hcr := hcrHost))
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
    let wZcr := writeAt2 .zcrEl12 0x1FF
    let wTfsr := writeAt2 .tfsrEl12 0x1234
    let wCntkctl := writeAt2 .cntkctlEl12 0x5566
    let wScxtnum := writeAt2 .scxtnumEl12 0x6677
    let wPfar := writeAt2 .pfarEl12 0x7788
    let wBrbcr := writeAt2 .brbcrEl12 0xFFFF
    let wPmscr := writeAt2 .pmscrEl12 0xFFFF
    let wMpam1 := writeAt2 .mpam1El12 0xFFFF
    let wSpmaccessr := writeAt2 .spmaccessrEl12 0xFFFF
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
    wAfsr1.sys.afsr1El1 = 0xEEFF ∧ wAmair.sys.amairEl1 = 0xFF00 ∧
    wZcr.sys.zcrEl1 = (0x1FF &&& smcrLenMask) ∧
    wTfsr.sys.mte.tfsrEl1 = (0x1234 &&& tfsrWritableMask) ∧
    wCntkctl.sys.cntkctlEl1 = 0x5566 ∧
    wScxtnum.sys.fgt2.scxtnumEl1 = 0x6677 ∧
    wPfar.sys.fgt2.pfarEl1 = 0x7788 ∧
    wBrbcr.sys.fgt2.brbcrEl1 = (0xFFFF &&& brbcrWritableMask) ∧
    wPmscr.sys.fgt2.pmscrEl1 = (0xFFFF &&& pmscrWritableMask) ∧
    wMpam1.sys.fgt2.mpam1El1 = (0xFFFF &&& mpamLowFieldMask) ∧
    wSpmaccessr.sys.fgt2.spmu.spmaccessrEl1 =
      (0xFFFF &&& spmAccessrWritableMask) := by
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


theorem el12_more_special_traps :
    let nv5 := hcrNvBit ||| hcrNv2Bit
    let cntNv5 := el12Run (el12State .el1
      (encode (.mrs (x 4) .cntkctlEl12)) (hcr := nv5))
    let cntNoNv := el12Run (el12State .el1
      (encode (.mrs (x 4) .cntkctlEl12)))
    let zcrTrap3 := el12Run (el12State .el2
      (encode (.mrs (x 4) .zcrEl12))
      (hcr := hcrE2hBit) (cptr3 := 0))
    let zcrTrap2 := el12Run (el12State .el2
      (encode (.mrs (x 4) .zcrEl12))
      (hcr := hcrE2hBit) (cptr2 := 0))
    let zcrOk := el12Run (el12State .el2
      (encode (.mrs (x 4) .zcrEl12)) (hcr := hcrE2hBit))
    let smcrTrap3 := el12Run (el12State .el2
      (encode (.mrs (x 4) .smcrEl12))
      (hcr := hcrE2hBit) (cptr3 := 0))
    let smcrTrap2 := el12Run (el12State .el2
      (encode (.mrs (x 4) .smcrEl12))
      (hcr := hcrE2hBit) (cptr2 := 0))
    let smcrOk := el12Run (el12State .el2
      (encode (.mrs (x 4) .smcrEl12)) (hcr := hcrE2hBit))
    let tfsrTrap := el12Run (el12State .el2
      (encode (.mrs (x 4) .tfsrEl12)) (hcr := hcrE2hBit))
    let tfsrOk := el12Run (el12State .el2
      (encode (.mrs (x 4) .tfsrEl12))
      (scr := scrAtaBit) (hcr := hcrE2hBit))
    let scxtTrap := el12Run (el12State .el2
      (encode (.mrs (x 4) .scxtnumEl12)) (hcr := hcrE2hBit))
    let pfarTrap := el12Run (el12State .el2
      (encode (.mrs (x 4) .pfarEl12)) (hcr := hcrE2hBit))
    cntNv5.sys.currentEl = .el2 ∧ cntNv5.cpu.pc = 0x800400 ∧
    cntNv5.sys.esrEl2 = esrForSysRegTrap .cntkctlEl12 false (x 4) ∧
    cntNoNv.sys.currentEl = .el1 ∧ cntNoNv.cpu.pc = 0x400200 ∧
    cntNoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    zcrTrap3.sys.currentEl = .el3 ∧ zcrTrap3.cpu.pc = 0x600400 ∧
    zcrTrap3.sys.esrEl3 = esrForSveAccessTrap ∧
    zcrTrap2.sys.currentEl = .el2 ∧ zcrTrap2.cpu.pc = 0x800200 ∧
    zcrTrap2.sys.esrEl2 = esrForSveAccessTrap ∧
    zcrOk.sys.currentEl = .el2 ∧ zcrOk.cpu.pc = 0x2004 ∧
    zcrOk.cpu.getReg (x 4) = 0xF ∧
    smcrTrap3.sys.currentEl = .el3 ∧ smcrTrap3.cpu.pc = 0x600400 ∧
    smcrTrap3.sys.esrEl3 = esrForSmeAccessTrap .accessTrap ∧
    smcrTrap2.sys.currentEl = .el2 ∧ smcrTrap2.cpu.pc = 0x800200 ∧
    smcrTrap2.sys.esrEl2 = esrForSmeAccessTrap .accessTrap ∧
    smcrOk.sys.currentEl = .el2 ∧ smcrOk.cpu.pc = 0x2004 ∧
    smcrOk.cpu.getReg (x 4) = 0x1066 ∧
    tfsrTrap.sys.currentEl = .el3 ∧ tfsrTrap.cpu.pc = 0x600400 ∧
    tfsrTrap.sys.esrEl3 = esrForSysRegTrap .tfsrEl12 false (x 4) ∧
    tfsrOk.sys.currentEl = .el2 ∧ tfsrOk.cpu.pc = 0x2004 ∧
    tfsrOk.cpu.getReg (x 4) = 0x1 ∧
    scxtTrap.sys.currentEl = .el3 ∧ scxtTrap.cpu.pc = 0x600400 ∧
    scxtTrap.sys.esrEl3 = esrForSysRegTrap .scxtnumEl12 false (x 4) ∧
    pfarTrap.sys.currentEl = .el3 ∧ pfarTrap.cpu.pc = 0x600400 ∧
    pfarTrap.sys.esrEl3 = esrForSysRegTrap .pfarEl12 false (x 4) := by
  native_decide
