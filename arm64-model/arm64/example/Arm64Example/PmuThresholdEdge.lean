-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_PMUv3_EDGE threshold edge conditions (TE) and FEAT_PMUv3_TH2
    threshold linking (TLC) for odd/even counter pairs, including previous
    cycle equal/less state tracking and integrated PMU tick counting. -/

def pmuEdgeType (event th tc tlc : UInt64) (te : Bool := false) : UInt64 :=
  event ||| (th <<< 32) ||| (tc <<< 61) ||| (tlc <<< 54) |||
    (if te then (1 : UInt64) <<< 60 else 0)

def pmuEdgeBase : MachineState :=
  { sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true, f := true },
             mdcrEl2 := 31,
             mdcrEl3 := mdcrEl3EnPm2Bit ||| mdcrEl3SpmeBit,
             pmcrEl0 := pmuPmcrEnableBit, pmcntensetEl0 := 3 } }

theorem pmu_threshold_edge_conditions :
    let s1 := pmuEdgeType pmuCpuCyclesEvent 2 1 0 true
    let s2 := pmuEdgeType pmuCpuCyclesEvent 2 2 0 true
    let s3 := pmuEdgeType pmuCpuCyclesEvent 1 3 0 true
    let s5 := pmuEdgeType pmuCpuCyclesEvent 1 5 0 true
    let s6 := pmuEdgeType pmuCpuCyclesEvent 1 6 0 true
    let s6b := pmuEdgeType pmuCpuCyclesEvent 2 6 0 true
    let s7 := pmuEdgeType pmuCpuCyclesEvent 2 7 0 true
    (pmuThresholdIncrementStep s1 1 5 0 0 true false).1 = 1 ∧
    (pmuThresholdIncrementStep s1 1 5 0 0 false false).1 = 0 ∧
    (pmuThresholdIncrementStep s1 1 5 0 0 true false).2.1 = false ∧
    (pmuThresholdIncrementStep s1 1 5 0 0 true false).2.2 = true ∧
    (pmuThresholdIncrementStep s2 1 5 0 0 true true).1 = 1 ∧
    (pmuThresholdIncrementStep s2 1 5 0 0 false false).1 = 0 ∧
    (pmuThresholdIncrementStep s2 1 5 0 0 true true).2.1 = false ∧
    (pmuThresholdIncrementStep s3 1 5 0 0 false false).1 = 1 ∧
    (pmuThresholdIncrementStep s3 1 5 0 0 true false).1 = 0 ∧
    (pmuThresholdIncrementStep s5 1 5 0 0 false true).1 = 1 ∧
    (pmuThresholdIncrementStep s5 1 5 0 0 false false).1 = 0 ∧
    (pmuThresholdIncrementStep s6 1 5 0 0 false true).1 = 1 ∧
    (pmuThresholdIncrementStep s6b 1 5 0 0 false false).1 = 1 ∧
    (pmuThresholdIncrementStep s6 1 5 0 0 false false).1 = 0 ∧
    (pmuThresholdIncrementStep s7 1 5 0 0 false false).1 = 1 ∧
    (pmuThresholdIncrementStep s7 1 5 0 0 false true).1 = 0 ∧
    pmuEventTypeTeShift = 60 ∧ pmuEventTypeTeMask = 1 ∧
    pmuEventTypeTlcShift = 54 ∧ pmuEventTypeTlcMask = 3 := by
  native_decide

theorem pmu_threshold_linking_step :
    let tlc1 := pmuEdgeType pmuCpuCyclesEvent 1 0 1
    let tlc2 := pmuEdgeType pmuCpuCyclesEvent 1 0 2
    let tlc2Pass := pmuEdgeType pmuCpuCyclesEvent 2 0 2
    (pmuThresholdIncrementStep tlc1 1 7 5 1 false false).1 = 5 ∧
    (pmuThresholdIncrementStep tlc1 2 7 5 1 false false).1 = 7 ∧
    (pmuThresholdIncrementStep tlc2 1 7 5 1 false false).1 = 0 ∧
    (pmuThresholdIncrementStep tlc2Pass 1 7 5 1 false false).1 = 5 ∧
    (pmuThresholdIncrementStep tlc1 1 7 5 0 false false).1 = 0 ∧
    (pmuThresholdIncrementStep tlc2Pass 1 7 5 0 false false).1 = 7 := by
  decide +kernel

theorem pmu_threshold_edge_tick_state :
    let m1 := writeSysReg pmuEdgeBase (.pmevtyper 0)
      (pmuEdgeType pmuCpuCyclesEvent 2 1 0 true)
    let seeded := { m1 with sys := { m1.sys with pmuEvents :=
      { m1.sys.pmuEvents with thresholdPrevEqual := 1 } } }
    let r1 := tickAndService seeded 1
    let r2 := tickAndService r1 1
    let r3 := tickAndService r2 1
    let mEq := writeSysReg pmuEdgeBase (.pmevtyper 0)
      (pmuEdgeType pmuCpuCyclesEvent 1 3 0 true)
    let e1 := tickAndService mEq 1
    let e2 := tickAndService e1 1
    readSysReg r1 (.pmevcntr 0) = 1 ∧
    readSysReg r2 (.pmevcntr 0) = 1 ∧
    readSysReg r3 (.pmevcntr 0) = 1 ∧
    (r1.sys.pmuEvents.thresholdPrevEqual &&& 1) = 0 ∧
    (r1.sys.pmuEvents.thresholdPrevLess &&& 1) = 1 ∧
    (e1.sys.pmuEvents.thresholdPrevEqual &&& 1) = 1 ∧
    readSysReg e1 (.pmevcntr 0) = 1 ∧
    readSysReg e2 (.pmevcntr 0) = 1 := by
  native_decide

theorem pmu_threshold_linking_tick :
    let base := pmuEdgeBase
    let mPair (ty1 : UInt64) : MachineState :=
      let m0 := writeSysReg base (.pmevtyper 0) pmuCpuCyclesEvent
      writeSysReg m0 (.pmevtyper 1) ty1
    let linkFalse := tickAndService
      (mPair (pmuEdgeType pmuCpuCyclesEvent 1 0 1)) 2
    let linkTrue := tickAndService
      (mPair (pmuEdgeType pmuCpuCyclesEvent 2 0 1)) 2
    let tlc2False := tickAndService
      (mPair (pmuEdgeType pmuCpuCyclesEvent 1 0 2)) 2
    let tlc2True := tickAndService
      (mPair (pmuEdgeType pmuCpuCyclesEvent 2 0 2)) 2
    let onlyOddBase := { base with sys := { base.sys with pmcntensetEl0 := 2 } }
    let oddOnly := writeSysReg onlyOddBase (.pmevtyper 1)
      (pmuEdgeType pmuCpuCyclesEvent 1 0 1)
    let disabledEven := tickAndService oddOnly 2
    readSysReg linkFalse (.pmevcntr 0) = 2 ∧
    readSysReg linkFalse (.pmevcntr 1) = 2 ∧
    readSysReg linkTrue (.pmevcntr 0) = 2 ∧
    readSysReg linkTrue (.pmevcntr 1) = 2 ∧
    readSysReg tlc2False (.pmevcntr 0) = 2 ∧
    readSysReg tlc2False (.pmevcntr 1) = 0 ∧
    readSysReg tlc2True (.pmevcntr 0) = 2 ∧
    readSysReg tlc2True (.pmevcntr 1) = 2 ∧
    readSysReg disabledEven (.pmevcntr 0) = 0 ∧
    readSysReg disabledEven (.pmevcntr 1) = 0 := by
  native_decide
