-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.PTW protected table-walk control: effective PTW with TGE
    suppression, stage-1 table-walk combined stage-2 memory attributes under
    FWB/CD/ID, Device table-walk permission-fault predicate, and Normal-NC
    treatment when PTW=0. -/

def ptwState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, hcrEl2 := hcr } }

theorem hcr_ptw_constants_and_mask :
    hcrPtwBit = 4 ∧
    hcrEl2ValidMask = 0xFFFEFF3F9FFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2
      0xFFFFFFFFFFFFFFFF) .hcrEl2 = 0xFFFEFF3F9FFFFFFF := by
  decide +kernel

theorem hcr_ptw_effective_and_tge :
    hcrPtwActive hcrPtwBit false = true ∧
    hcrPtwActive hcrPtwBit true = false ∧
    hcrPtwActive 0 false = false ∧
    hcrPtwEffective (ptwState .el1 hcrPtwBit) = true ∧
    hcrPtwEffective (ptwState .el1 (hcrPtwBit ||| hcrTgeBit)) = false ∧
    hcrPtwEffective (ptwState .el2 hcrPtwBit) = true ∧
    hcrPtwEffective (ptwState .el0 (hcrPtwBit ||| hcrTgeBit)) = false := by
  decide +kernel

theorem hcr_ptw_stage2_table_walk_attrs_and_faults :
    let descDev : UInt64 := (0b0000 : UInt64) <<< 2
    let descDevSh2 : UInt64 := ((0b0000 : UInt64) <<< 2) |||
      ((2 : UInt64) <<< 8)
    let descNormalWB : UInt64 := (0b1111 : UInt64) <<< 2
    let descNormalNC : UInt64 := (0b0101 : UInt64) <<< 2
    let descFwbAttr6 : UInt64 := (0b0110 : UInt64) <<< 2
    (stage2TableWalkMemAttrs hcrPtwBit descDev).kind = .device ∧
    (stage2TableWalkMemAttrs hcrFwbBit descDev).kind = .device ∧
    (stage2TableWalkMemAttrs 0 descNormalWB).kind = .normal ∧
    (stage2TableWalkMemAttrs hcrCdBit descNormalWB).inner = .nonCacheable ∧
    (stage2TableWalkMemAttrs hcrCdBit descNormalWB).outer = .nonCacheable ∧
    (stage2TableWalkMemAttrs 0 descNormalNC).inner = .nonCacheable ∧
    (stage2TableWalkMemAttrs hcrFwbBit descFwbAttr6).inner = .writeBack ∧
    (stage2TableWalkMemAttrs hcrFwbBit descFwbAttr6).outer = .writeBack ∧
    (stage2TableWalkMemAttrs (hcrFwbBit ||| hcrCdBit)
      descFwbAttr6).inner = .nonCacheable ∧
    protectedTableWalkPermissionFaultFor hcrPtwBit false descDev = true ∧
    protectedTableWalkPermissionFaultFor hcrPtwBit true descDev = false ∧
    protectedTableWalkPermissionFaultFor 0 false descDev = false ∧
    protectedTableWalkPermissionFaultFor hcrPtwBit false descDevSh2 = true ∧
    protectedTableWalkPermissionFaultFor hcrPtwBit false descNormalWB = false ∧
    protectedTableWalkPermissionFaultFor hcrPtwBit false descNormalNC = false ∧
    protectedTableWalkPermissionFault (ptwState .el1 hcrPtwBit) descDev = true ∧
    protectedTableWalkPermissionFault
      (ptwState .el1 (hcrPtwBit ||| hcrTgeBit)) descDev = false ∧
    protectedTableWalkPermissionFault (ptwState .el1 0) descDev = false ∧
    let effOff := stage2TableWalkEffectiveAttrs 0 false descDevSh2
    let effFault := stage2TableWalkEffectiveAttrs hcrPtwBit false descDev
    let effCd := stage2TableWalkEffectiveAttrs hcrCdBit false descNormalWB
    effOff.kind = .normal ∧
    effOff.inner = .nonCacheable ∧
    effOff.outer = .nonCacheable ∧
    effOff.shareability = 2 ∧
    effFault.kind = .device ∧
    effCd.kind = .normal ∧
    effCd.inner = .nonCacheable ∧
    effCd.outer = .nonCacheable := by
  decide +kernel
