-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2 memory and cacheability controls: DC/DCT default cacheable
    stage-1-disabled mappings, CD/ID stage-2 Normal-NC forcing, FWB forced
    Write-Back attribute combination, SWIO/DC/VM set/way invalidate
    conversion, and effective SCTLR_EL1.M gating. -/

def memAttrs (kind : MemKind) (inner outer : MemCacheType := .nonCacheable)
    (sh : UInt64 := 0) (tagged : Bool := false) : EffectiveMemAttrs :=
  { kind := kind, inner := inner, outer := outer,
    shareability := sh, tagged := tagged }

theorem hcr_memory_bits_and_mask :
    hcrSwioBit = 0x2 ∧
    hcrDcBit = 0x1000 ∧
    hcrCdBit = 0x100000000 ∧
    hcrIdBit = 0x200000000 ∧
    hcrFwbBit = 0x400000000000 ∧
    hcrDctBit = 0x200000000000000 ∧
    hcrEl2ValidMask = 0xFFFEFF3F9FFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2
      0xFFFFFFFFFFFFFFFF) .hcrEl2 = hcrEl2ValidMask := by
  native_decide

theorem hcr_dc_mmu_enable_and_default_attrs :
    hcrDcActive hcrDcBit = true ∧
    hcrDcActive (hcrDcBit ||| hcrE2hBit ||| hcrTgeBit) = false ∧
    hcrDcActive hcrE2hBit = false ∧
    let mk (hcr sctlr : UInt64) : MachineState :=
      { sys := { hcrEl2 := hcr, sctlrEl1 := sctlr } }
    mmuEnabledForMachine (mk 0 1) = true ∧
    mmuEnabledForMachine (mk hcrDcBit 1) = false ∧
    mmuEnabledForMachine (mk (hcrDcBit ||| hcrE2hBit ||| hcrTgeBit) 1) =
      true ∧
    mmuEnabledForMachine (mk hcrDcBit 0) = false ∧
    disabledStage1MemAttrs 0 false = memAttrs .device .nonCacheable .nonCacheable 3 false ∧
    disabledStage1MemAttrs 0 true = memAttrs .normal .nonCacheable .nonCacheable 3 false ∧
    disabledStage1MemAttrs hcrDcBit false = memAttrs .normal .writeBack .writeBack 0 false ∧
    (disabledStage1MemAttrs (hcrDcBit ||| hcrDctBit) true).tagged = true ∧
    (disabledStage1MemAttrs (hcrDcBit ||| hcrE2hBit ||| hcrTgeBit) false).kind =
      .device := by
  decide +kernel

theorem memattr_stage1_decode :
    decodeStage1MemAttrs 0xFF 0 = memAttrs .normal .writeBack .writeBack 0 false ∧
    decodeStage1MemAttrs 0 0 = memAttrs .device .nonCacheable .nonCacheable 0 false ∧
    decodeStage1MemAttrs ((0x44 : UInt64) <<< 8) ((1 : UInt64) <<< 2) =
      memAttrs .normal .nonCacheable .nonCacheable 0 false ∧
    decodeStage1MemAttrs ((0xA4 : UInt64) <<< 8) (((1 : UInt64) <<< 2) ||| ((2 : UInt64) <<< 8)) =
      memAttrs .normal .nonCacheable .writeThrough 2 false ∧
    decodeStage1MemAttrs ((0xF0 : UInt64) <<< 16) ((2 : UInt64) <<< 2) =
      memAttrs .normal .writeBack .writeBack 0 true := by
  decide +kernel

theorem memattr_stage2_decode_and_combine :
    decodeStage2MemAttrs (((2 : UInt64) <<< 8)) =
      memAttrs .device .nonCacheable .nonCacheable 2 false ∧
    decodeStage2MemAttrs ((0b0101 : UInt64) <<< 2) =
      memAttrs .normal .nonCacheable .nonCacheable 0 false ∧
    decodeStage2MemAttrs ((0b1010 : UInt64) <<< 2) =
      memAttrs .normal .writeThrough .writeThrough 0 false ∧
    decodeStage2MemAttrs ((0b1111 : UInt64) <<< 2) =
      memAttrs .normal .writeBack .writeBack 0 false ∧
    let s1WB := memAttrs .normal .writeBack .writeBack 2 false
    let s2WT := memAttrs .normal .writeThrough .writeBack 3 false
    let s1NC := memAttrs .normal .nonCacheable .nonCacheable 0 false
    let s1Dev := memAttrs .device .nonCacheable .nonCacheable 0 false
    combineStage1Stage2MemAttrs s1WB s2WT =
      memAttrs .normal .writeThrough .writeBack 3 false ∧
    combineStage1Stage2MemAttrs s1WB s1NC =
      memAttrs .normal .nonCacheable .nonCacheable 2 false ∧
    combineStage1Stage2MemAttrs s1Dev s2WT =
      memAttrs .device .nonCacheable .nonCacheable 3 false ∧
    combineStage1Stage2MemAttrs s1WB
      (memAttrs .device .nonCacheable .nonCacheable 0 false) =
      memAttrs .device .nonCacheable .nonCacheable 2 false ∧
    (combineStage1Stage2MemAttrs
      (memAttrs .normal .writeBack .writeBack 2 true) s1NC).tagged = false := by
  decide +kernel

theorem memattr_fwb_combine :
    let s1WB := memAttrs .normal .writeBack .writeBack 1 true
    let s1NC := memAttrs .normal .nonCacheable .nonCacheable 0 false
    let s1Dev := memAttrs .device .nonCacheable .nonCacheable 0 false
    applyFwbStage2MemAttrs s1WB ((0b0110 : UInt64) <<< 2) =
      memAttrs .normal .writeBack .writeBack 0 true ∧
    applyFwbStage2MemAttrs s1NC ((0b0111 : UInt64) <<< 2) =
      memAttrs .normal .nonCacheable .nonCacheable 0 false ∧
    applyFwbStage2MemAttrs s1WB ((0b0101 : UInt64) <<< 2) =
      memAttrs .normal .nonCacheable .nonCacheable 0 false ∧
    applyFwbStage2MemAttrs s1Dev ((0b0101 : UInt64) <<< 2) =
      memAttrs .device .nonCacheable .nonCacheable 0 false ∧
    applyFwbStage2MemAttrs s1WB ((0b0011 : UInt64) <<< 2) =
      memAttrs .device .nonCacheable .nonCacheable 0 false := by
  decide +kernel

theorem memattr_hcr_cd_id_fwb_controls :
    let normalWB := memAttrs .normal .writeBack .writeBack 2 false
    let dev := memAttrs .device .nonCacheable .nonCacheable 3 false
    stage2TreatAsNormalNC hcrCdBit false normalWB =
      memAttrs .normal .nonCacheable .nonCacheable 2 false ∧
    stage2TreatAsNormalNC hcrCdBit true normalWB = normalWB ∧
    stage2TreatAsNormalNC hcrIdBit true normalWB =
      memAttrs .normal .nonCacheable .nonCacheable 2 false ∧
    stage2TreatAsNormalNC hcrIdBit false normalWB = normalWB ∧
    stage2TreatAsNormalNC 0 true dev =
      memAttrs .normal .nonCacheable .nonCacheable 3 false ∧
    stage2TreatAsNormalNC hcrIdBit true dev =
      memAttrs .normal .nonCacheable .nonCacheable 3 false ∧
    stage2TreatAsNormalNC hcrCdBit false dev = dev ∧
    let s2Attr6 := (0b0110 : UInt64) <<< 2
    combineStage1Stage2Attrs 0xFF 0 0 s2Attr6 false =
      memAttrs .normal .writeThrough .nonCacheable 0 false ∧
    combineStage1Stage2Attrs 0xFF hcrFwbBit 0 s2Attr6 false =
      memAttrs .normal .writeBack .writeBack 0 false ∧
    combineStage1Stage2Attrs 0xFF (hcrFwbBit ||| hcrCdBit) 0 s2Attr6 false =
      memAttrs .normal .nonCacheable .nonCacheable 0 false := by
  decide +kernel

theorem hcr_swio_setway_effective_op :
    let mk (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
      { sys := { currentEl := el, hcrEl2 := hcr } }
    dcSetWayEffectiveOp (mk .el1 hcrSwioBit) 0 = 2 ∧
    dcSetWayEffectiveOp (mk .el1 hcrDcBit) 0 = 2 ∧
    dcSetWayEffectiveOp (mk .el1 hcrVmBit) 0 = 2 ∧
    dcSetWayEffectiveOp (mk .el1 0) 0 = 0 ∧
    dcSetWayEffectiveOp (mk .el1 hcrSwioBit) 1 = 1 ∧
    dcSetWayEffectiveOp (mk .el0 hcrSwioBit) 0 = 0 ∧
    dcSetWayEffectiveOp (mk .el2 (hcrSwioBit ||| hcrDcBit)) 0 = 0 := by
  decide +kernel
