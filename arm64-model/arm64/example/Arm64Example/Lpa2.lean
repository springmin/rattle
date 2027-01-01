-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 1600000

/-! FEAT_LPA2 DS: TCR_EL1/TCR_EL2 (VHE/non-VHE), VTCR_EL2 and TCR_EL3 DS
    fields, 52-bit output addresses in translation-table descriptors and TTBR
    base bits, DS shareability from SH0, T0SZ/level -1 rules, 16 KiB/64 KiB
    gating, system-register access and stage-1/stage-2 integration. -/

def lpa2LeafDesc (pa : UInt64) : UInt64 :=
  (pa &&& (0x0003FFFFFFFFF000 : UInt64)) |||
    (((pa >>> 50) &&& 3) <<< 8) ||| 0x403

def lpa2TableDesc (pa : UInt64) : UInt64 :=
  (pa &&& (0x0003FFFFFFFFF000 : UInt64)) |||
    (((pa >>> 50) &&& 3) <<< 8) ||| 3

/-- TTBR bits[5:2] carry OA[51:48] when DS=1. -/
def lpa2Ttbr (pa : UInt64) : UInt64 :=
  (pa &&& (0x0000FFFFFFFFFFC0 : UInt64)) |||
    (((pa >>> 48) &&& 0xF) <<< 2)

def lpa2HighRoot : UInt64 := 0x000A000000010000
def lpa2HighL1 : UInt64 := 0x000B000000020000
def lpa2HighL2 : UInt64 := 0x000C000000030000
def lpa2HighL3 : UInt64 := 0x000D000000040000
def lpa2HighLeaf : UInt64 := 0x000E000000058000

/-- 4 KiB stage-1/stage-2 tree with high PA table descriptors and leaf. -/
def lpa2HighTree : Memory :=
  let mem := Memory.zero.write64 lpa2HighRoot (lpa2TableDesc lpa2HighL1)
  let mem := mem.write64 lpa2HighL1 (lpa2TableDesc lpa2HighL2)
  let mem := mem.write64 lpa2HighL2 (lpa2TableDesc lpa2HighL3)
  mem.write64 (lpa2HighL3 + 8) (lpa2LeafDesc lpa2HighLeaf)

def lpa2Tree16k : Memory :=
  let mem := Memory.zero.write64 0x10000 0x20003
  let mem := mem.write64 0x20000 0x30003
  let mem := mem.write64 0x30000 0x40003
  mem.write64 (0x40000 + 8) (lpa2LeafDesc 0x000D000000028000)

/-- 4 KiB level -1 tree at a 64-byte-aligned high-PA root (T0SZ=13). -/
def lpa2Minus1Root : UInt64 := 0x000A000000010040
def lpa2Minus1L0 : UInt64 := 0x000B000000020000
def lpa2Minus1L1 : UInt64 := 0x000C000000030000
def lpa2Minus1L2 : UInt64 := 0x000D000000040000
def lpa2Minus1L3 : UInt64 := 0x000F000000070000

def lpa2Minus1Tree : Memory :=
  let mem := Memory.zero.write64 (lpa2Minus1Root + 32)
    (lpa2TableDesc lpa2Minus1L0)
  let mem := mem.write64 lpa2Minus1L0 (lpa2TableDesc lpa2Minus1L1)
  let mem := mem.write64 lpa2Minus1L1 (lpa2TableDesc lpa2Minus1L2)
  let mem := mem.write64 lpa2Minus1L2 (lpa2TableDesc lpa2Minus1L3)
  mem.write64 (lpa2Minus1L3 + 8) (lpa2LeafDesc lpa2HighLeaf)

/-- Plain low-PA 4 KiB tree whose leaf descriptor carries LPA2 high PA bits. -/
def lpa2PlainTree : Memory :=
  let mem := Memory.zero.write64 0x10000 0x20003
  let mem := mem.write64 0x20000 0x30003
  let mem := mem.write64 0x30000 0x40003
  mem.write64 (0x40000 + 8) (lpa2LeafDesc lpa2HighLeaf)

def lpa2Pa? (g : TranslationGranule) (ttbr : UInt64) (mem : Memory)
    (va : UInt64) (cfg : S1PermConfig) : Option (UInt64 × UInt64) :=
  match translateAccessWithConfig g ttbr mem va .read .kernel false false false cfg with
  | .ok pa attrs => some (pa, attrs)
  | .fault _ => none

def lpa2S2Pa? (g : TranslationGranule) (vttbr : UInt64) (mem : Memory)
    (va : UInt64) (cfg : S2PermConfig) : Option (UInt64 × UInt64) :=
  match translateStage2Access g vttbr mem va .read .kernel cfg with
  | .ok pa attrs => some (pa, attrs)
  | .fault _ => none

theorem lpa2_constants_and_ds_predicates :
    tcrDsBit = 0x0800000000000000 ∧
    tcrEl2DsBit = 0x0000000100000000 ∧
    vtcrEl2DsBit = 0x0000000100000000 ∧
    tcr3DsBit = 0x0000000100000000 ∧
    lpa2DsMinT0sz = 12 ∧ lpa2DsDescHighShift = 42 ∧
    lpa2DsDescHighMask = 0x300 ∧
    lpa2DsDesc49Mask = 0x0003000000000000 ∧
    dsEnabledForTranslation .g4k true false = true ∧
    dsEnabledForTranslation .g16k true false = true ∧
    dsEnabledForTranslation .g64k true false = false ∧
    dsEnabledForTranslation .g4k true true = false ∧
    let mEl1 := ({ sys := { currentEl := .el1, tcrEl1 := tcrDsBit ||| (0x10 : UInt64) } } : MachineState)
    let mEl1G64 := ({ sys := { currentEl := .el1, tcrEl1 := tcrDsBit ||| ((2 : UInt64) <<< 14) ||| (0x10 : UInt64) } } : MachineState)
    let mEl1D128 :=
      { sys := { currentEl := .el1, tcrEl1 := tcrDsBit ||| (0x10 : UInt64),
                 scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit,
                 fgt2 := { s1pie := { tcr2El1 := tcr2D128Bit } } } }
    let mEl2NonVhe :=
      ({ sys := { currentEl := .el2, tcrEl2 := tcrEl2DsBit ||| (0x10 : UInt64) } } : MachineState)
    let mEl2Vhe :=
      ({ sys := { currentEl := .el2, hcrEl2 := hcrE2hBit,
                  tcrEl2 := tcrDsBit ||| (0x10 : UInt64) } } : MachineState)
    let mEl2VheWrongBit :=
      ({ sys := { currentEl := .el2, hcrEl2 := hcrE2hBit,
                  tcrEl2 := tcrEl2DsBit ||| (0x10 : UInt64) } } : MachineState)
    let mEl3 :=
      ({ sys := { currentEl := .el3, tcrEl3 := tcr3DsBit ||| (0x10 : UInt64) } } : MachineState)
    let mEl3D128 :=
      ({ sys := { currentEl := .el3,
                  tcrEl3 := tcr3DsBit ||| tcr3D128Bit ||| (0x10 : UInt64) } } : MachineState)
    let mVtcr :=
      ({ sys := { currentEl := .el2, vtcrEl2 := vtcrEl2DsBit ||| (0x10 : UInt64) } } : MachineState)
    let mVtcrG64 :=
      ({ sys := { currentEl := .el2,
                  vtcrEl2 := vtcrEl2DsBit ||| ((2 : UInt64) <<< 14) ||| (0x10 : UInt64) } } : MachineState)
    let mVtcrD128 :=
      ({ sys := { currentEl := .el2,
                  vtcrEl2 := vtcrEl2DsBit ||| vtcrEl2D128Bit ||| (0x10 : UInt64) } } : MachineState)
    tcrEl1DsEnabled mEl1 = true ∧
    tcrEl1DsEnabled mEl1G64 = false ∧
    tcrEl1DsEnabled mEl1D128 = false ∧
    tcrEl2DsEnabled mEl2NonVhe = true ∧
    tcrEl2DsEnabled mEl2Vhe = true ∧
    tcrEl2DsEnabled mEl2VheWrongBit = false ∧
    isDsEnabledAt mEl2Vhe .el0 = false ∧
    tcrEl3DsEnabled mEl3 = true ∧
    tcrEl3DsEnabled mEl3D128 = false ∧
    vtcrEl2DsEnabled mVtcr = true ∧
    vtcrEl2DsEnabled mVtcrG64 = false ∧
    vtcrEl2DsEnabled mVtcrD128 = false ∧
    (s1PermConfig mEl1).ds = true ∧
    (s1PermConfig mEl1).t0sz = 16 ∧
    (s1PermConfig
      { sys := { currentEl := .el1, tcrEl1 := tcrDsBit ||| (0x10 : UInt64) ||| ((2 : UInt64) <<< 12) } }).sh0 = 2 ∧
    (s1PermConfig mEl3D128).ds = false ∧
    (S2PermConfig.make false (vtcrEl2DsBit ||| (0x10 : UInt64) ||| ((1 : UInt64) <<< 12)) 0 0).ds = true ∧
    (S2PermConfig.make false (vtcrEl2DsBit ||| (0x10 : UInt64) ||| ((1 : UInt64) <<< 12)) 0 0).t0sz = 16 ∧
    (S2PermConfig.make false (vtcrEl2DsBit ||| (0x10 : UInt64) ||| ((1 : UInt64) <<< 12)) 0 0).sh0 = 1 := by
  native_decide

theorem lpa2_ds_registers :
    let tlbi := (({} : TlbState).insert 0x1000 0x8000 0x403)
    let m1 := writeSysReg ({ cpu := { pc := 0x2000 }, tlb := tlbi } : MachineState)
      .tcrEl1 (tcrDsBit ||| (0x10 : UInt64))
    let m2 := writeSysReg ({ cpu := { pc := 0x2000 }, tlb := tlbi } : MachineState)
      .tcrEl2 (tcrDsBit ||| tcrEl2DsBit ||| (0x10 : UInt64))
    let m3 := writeSysReg ({ cpu := { pc := 0x2000 }, tlb := tlbi } : MachineState)
      .vtcrEl2 (vtcrEl2DsBit ||| (0x10 : UInt64))
    let m4 := writeSysReg ({ cpu := { pc := 0x2000 } } : MachineState)
      .tcrEl3 (tcr3DsBit ||| (0x10 : UInt64))
    let m5 := writeSysReg ({ cpu := { pc := 0x2000 } } : MachineState)
      .tcrEl3 (tcr3DsBit ||| tcr3D128Bit ||| (0x10 : UInt64))
    readSysReg m1 .tcrEl1 = (tcrDsBit ||| (0x10 : UInt64)) ∧ m1.tlb.entries.length = 0 ∧
    readSysReg m2 .tcrEl2 = (tcrDsBit ||| tcrEl2DsBit ||| (0x10 : UInt64)) ∧
    m2.tlb.entries.length = 0 ∧
    readSysReg m3 .vtcrEl2 = (vtcrEl2DsBit ||| (0x10 : UInt64)) ∧
    m3.tlb.entries.length = 0 ∧
    readSysReg m4 .tcrEl3 = (tcr3DsBit ||| (0x10 : UInt64)) ∧
    readSysReg m5 .tcrEl3 = (tcr3D128Bit ||| tcr3PieBit ||| (0x10 : UInt64)) := by
  native_decide

theorem lpa2_4k_52bit_output_and_shareability :
    let cfgDs : S1PermConfig := { ds := true, t0sz := 16, sh0 := 1 }
    let cfgNo : S1PermConfig := { ds := false, t0sz := 16, sh0 := 1 }
    let high := lpa2Pa? .g4k (lpa2Ttbr lpa2HighRoot) lpa2HighTree 0x1234 cfgDs
    let highAttrs := lpa2Pa? .g4k (lpa2Ttbr lpa2HighRoot) lpa2HighTree 0x1234
      { ds := true, t0sz := 16, sh0 := 2 }
    let plain := lpa2Pa? .g4k 0x10000 lpa2PlainTree 0x1234 cfgNo
    high.map (fun p => p.1) = some 0x000E000000058234 ∧
    (match high with
     | some (_, a) => (a >>> 8) &&& 3
     | none => 0) = 1 ∧
    (match highAttrs with
     | some (_, a) => (a >>> 8) &&& 3
     | none => 0) = 2 ∧
    plain.map (fun p => p.1) = some 0x0000000000058234 ∧
    (match plain with
     | some (_, a) => (a >>> 8) &&& 3
     | none => 0) = 3 := by
  native_decide

theorem lpa2_level_minus1_t0sz_and_alignment :
    let cfg13 : S1PermConfig := { ds := true, t0sz := 13, sh0 := 0 }
    let cfgBad : S1PermConfig := { ds := true, t0sz := 11, sh0 := 0 }
    let va : UInt64 := (((1 : UInt64) <<< 50) ||| 0x1234)
    lpa2Pa? .g4k (lpa2Ttbr lpa2Minus1Root) lpa2Minus1Tree va cfg13 =
      some (0x000E000000058234, 0x0000000000000403) ∧
    (match translateAccessWithConfig .g4k (lpa2Ttbr lpa2Minus1Root)
        lpa2Minus1Tree va .read .kernel false false false cfgBad with
     | .fault f => f
     | .ok _ _ => TranslationFault.invalidDescriptor) = .translationAt 0 ∧
    lpa2Pa? .g16k 0x10000 lpa2Tree16k 0x4000
      { ds := true, t0sz := 12, sh0 := 0 } =
      some (0x000D000000028000, 0x0000000000000403) := by
  native_decide

theorem lpa2_stage2_52bit :
    let vtcr := vtcrEl2DsBit ||| (0x10 : UInt64) ||| ((1 : UInt64) <<< 12)
    let cfg := S2PermConfig.make false vtcr 0 0
    let cfgD128 := S2PermConfig.make false (vtcr ||| vtcrEl2D128Bit) 0 0
    lpa2S2Pa? .g4k (lpa2Ttbr lpa2HighRoot) lpa2HighTree 0x1234 cfg =
      some (0x000E000000058234, 0x0000000000000503) ∧
    cfg.ds = true ∧ (cfg.d128 = false) ∧
    cfgD128.ds = false ∧
    lpa2S2Pa? .g64k (lpa2Ttbr lpa2HighRoot) lpa2HighTree 0x1234
      { cfg with ds := true } = none := by
  native_decide

def lpa2SysBase (mem : Memory) : MachineState :=
  { cpu := { pc := 0x400000, mem := mem,
             regs := RegFile.zero }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true },
             vbarEl1 := 0x500000, sctlrEl1 := 1,
             ttbr0El1 := lpa2Ttbr lpa2HighRoot,
             tcrEl1 := tcrDsBit ||| (0x10 : UInt64) ||| ((1 : UInt64) <<< 12) } }

def lpa2SysLoad : UInt64 :=
  let mem := lpa2HighTree.write64 0x000E000000058234 0x1122334455667788
  match mmuLoad64Cached (lpa2SysBase mem) 0x1234 with
  | .ok v _ => v
  | .fault _ _ => 0

def lpa2SysStage1Pa? (m : MachineState) : Option UInt64 :=
  match translateStage1For m 0x1234 .read .kernel with
  | .ok pa _ => some pa
  | .fault _ => none

def lpa2SysEl2NonVhe : MachineState :=
  { cpu := { pc := 0x400000, mem := lpa2HighTree }
    sys := { currentEl := .el2, pstate := { el := .el2 },
             sctlrEl1 := 1, tcrEl2 := tcrEl2DsBit ||| (0x10 : UInt64),
             ttbr0El2 := lpa2Ttbr lpa2HighRoot } }

def lpa2SysEl2Vhe : MachineState :=
  { cpu := { pc := 0x400000, mem := lpa2HighTree }
    sys := { currentEl := .el2, pstate := { el := .el2 },
             hcrEl2 := hcrE2hBit,
             sctlrEl1 := 1, tcrEl2 := tcrDsBit ||| (0x10 : UInt64),
             ttbr0El2 := lpa2Ttbr lpa2HighRoot } }

def lpa2SysEl3 : MachineState :=
  { cpu := { pc := 0x400000, mem := lpa2HighTree }
    sys := { currentEl := .el3, pstate := { el := .el3 },
             sctlrEl1 := 1, tcrEl3 := tcr3DsBit ||| (0x10 : UInt64),
             ttbr0El3 := lpa2Ttbr lpa2HighRoot } }

def lpa2SysS2 : MachineState :=
  { cpu := { pc := 0x400000, mem := lpa2HighTree }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             hcrEl2 := hcrVmBit,
             vttbrEl2 := lpa2Ttbr lpa2HighRoot,
             vtcrEl2 := vtcrEl2DsBit ||| (0x10 : UInt64) } }

def lpa2S2SystemPa? : Option UInt64 :=
  match translateAtStage2Update lpa2SysS2 0x1234 .read .kernel with
  | (.ok pa _, _) => some pa
  | (.fault _, _) => none

theorem lpa2_system_stage1_el1_el2_el3_and_stage2 :
    lpa2SysLoad = 0x1122334455667788 ∧
    (match mmuLoad64Cached (lpa2SysBase lpa2HighTree) 0x1234 with
     | .ok _ m' => (m'.tlb.lookup 0x1234).map (fun e => e.paPage)
     | .fault _ _ => none) = some 0x000E000000058000 ∧
    lpa2SysStage1Pa? (lpa2SysBase lpa2HighTree) = some 0x000E000000058234 ∧
    lpa2SysStage1Pa? lpa2SysEl2NonVhe = some 0x000E000000058234 ∧
    lpa2SysStage1Pa? lpa2SysEl2Vhe = some 0x000E000000058234 ∧
    lpa2SysStage1Pa? lpa2SysEl3 = some 0x000E000000058234 ∧
    lpa2S2SystemPa? = some 0x000E000000058234 := by
  native_decide
