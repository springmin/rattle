-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Secure EL2 hypervisor timer registers CNTHPS_CTL/TVAL/CVAL_EL2 and
    CNTHVS_CTL/TVAL/CVAL_EL2: encodings, read/write semantics, ISTATUS sync,
    signed TVAL writes, EL2 privilege traps and pending predicates. -/

def hpsState (el : ExceptionLevel) (physCnt virtCnt : UInt64) : MachineState :=
  { ({ } : MachineState) with
      timer := { ({ } : GenericTimer) with cntpct := physCnt }
      vtimer := { ({ } : GenericTimer) with cntpct := virtCnt }
      sys := { ({ } : MachineState).sys with currentEl := el } }

theorem cnthps_cnthvs_encodings :
    encode (.mrs (x 0) .cnthpsCtlEl2) = 0xD53CE520 ∧
    encode (.msr .cnthpsCtlEl2 (x 1)) = 0xD51CE521 ∧
    encode (.mrs (x 0) .cnthpsTvalEl2) = 0xD53CE500 ∧
    encode (.msr .cnthpsTvalEl2 (x 1)) = 0xD51CE501 ∧
    encode (.mrs (x 0) .cnthpsCvalEl2) = 0xD53CE540 ∧
    encode (.msr .cnthpsCvalEl2 (x 1)) = 0xD51CE541 ∧
    encode (.mrs (x 0) .cnthvsCtlEl2) = 0xD53CE420 ∧
    encode (.msr .cnthvsCtlEl2 (x 1)) = 0xD51CE421 ∧
    encode (.mrs (x 0) .cnthvsTvalEl2) = 0xD53CE400 ∧
    encode (.msr .cnthvsTvalEl2 (x 1)) = 0xD51CE401 ∧
    encode (.mrs (x 0) .cnthvsCvalEl2) = 0xD53CE440 ∧
    encode (.msr .cnthvsCvalEl2 (x 1)) = 0xD51CE441 ∧
    decode? 0xD53CE520 = some (.mrs (x 0) .cnthpsCtlEl2) ∧
    decode? 0xD53CE500 = some (.mrs (x 0) .cnthpsTvalEl2) ∧
    decode? 0xD53CE540 = some (.mrs (x 0) .cnthpsCvalEl2) ∧
    decode? 0xD53CE420 = some (.mrs (x 0) .cnthvsCtlEl2) ∧
    decode? 0xD53CE400 = some (.mrs (x 0) .cnthvsTvalEl2) ∧
    decode? 0xD53CE440 = some (.mrs (x 0) .cnthvsCvalEl2) ∧
    decode? 0xD51CE521 = some (.msr .cnthpsCtlEl2 (x 1)) ∧
    decode? 0xD51CE501 = some (.msr .cnthpsTvalEl2 (x 1)) ∧
    decode? 0xD51CE541 = some (.msr .cnthpsCvalEl2 (x 1)) ∧
    decode? 0xD51CE421 = some (.msr .cnthvsCtlEl2 (x 1)) ∧
    decode? 0xD51CE401 = some (.msr .cnthvsTvalEl2 (x 1)) ∧
    decode? 0xD51CE441 = some (.msr .cnthvsCvalEl2 (x 1)) := by
  decide +kernel

theorem cnthps_cnthvs_read_write_tval_istatus :
    let m0 := hpsState .el2 1000 500
    let p1 := writeSysReg m0 .cnthpsCvalEl2 1200
    readSysReg p1 .cnthpsCvalEl2 = 1200 ∧
    readSysReg p1 .cnthpsTvalEl2 = 200 ∧
    readSysReg (writeSysReg p1 .cnthpsCtlEl2 1) .cnthpsCtlEl2 = 1 ∧
    readSysReg (writeSysReg m0 .cnthpsTvalEl2 0x100)
      .cnthpsCvalEl2 = 1256 ∧
    readSysReg (writeSysReg m0 .cnthpsTvalEl2 0xFFFFFFFFFFFFFF9C)
      .cnthpsCvalEl2 = 900 ∧
    let pReady := writeSysReg
      (writeSysReg { m0 with timer := { m0.timer with cntpct := 1300 }}
        .cnthpsCvalEl2 1200) .cnthpsCtlEl2 1
    readSysReg pReady .cnthpsCtlEl2 = 5 ∧
    readSysReg pReady .cnthpsTvalEl2 = 0xFFFFFF9C ∧
    let v1 := writeSysReg (writeSysReg m0 .cnthvsCvalEl2 700) .cnthvsCtlEl2 1
    readSysReg v1 .cnthvsCvalEl2 = 700 ∧
    readSysReg v1 .cnthvsCtlEl2 = 1 ∧
    readSysReg v1 .cnthvsTvalEl2 = 200 ∧
    let vReady := writeSysReg
      (writeSysReg { m0 with vtimer := { m0.vtimer with cntpct := 800 }}
        .cnthvsCvalEl2 700) .cnthvsCtlEl2 3
    readSysReg vReady .cnthvsCtlEl2 = 7 ∧
    readSysReg vReady .cnthvsTvalEl2 = 0xFFFFFF9C := by
  decide +kernel

theorem cnthps_cnthvs_privilege_and_pending :
    sysRegClass .cnthpsCtlEl2 = .el2 ∧
    sysRegClass .cnthpsCvalEl2 = .el2 ∧
    sysRegClass .cnthvsCtlEl2 = .el2 ∧
    sysRegClass .cnthvsTvalEl2 = .el2 ∧
    sysRegTrapTarget (hpsState .el1 0 0) .cnthpsCtlEl2 false = .toEl2 ∧
    sysRegTrapTarget (hpsState .el2 0 0) .cnthpsCtlEl2 false = .none ∧
    sysRegTrapTarget (hpsState .el1 0 0) .cnthvsCvalEl2 true = .toEl2 ∧
    let pFired := writeSysReg
      (writeSysReg (hpsState .el2 100 0) .cnthpsCvalEl2 100)
      .cnthpsCtlEl2 1
    hypervisorSecurePhysicalTimerPending pFired ∧
    !hypervisorSecurePhysicalTimerPending
      (writeSysReg pFired .cnthpsCtlEl2 3) ∧
    let vFired := writeSysReg
      (writeSysReg (hpsState .el2 0 100) .cnthvsCvalEl2 100)
      .cnthvsCtlEl2 1
    hypervisorSecureVirtualTimerPending vFired ∧
    !hypervisorSecureVirtualTimerPending
      (writeSysReg vFired .cnthvsCtlEl2 3) := by
  decide +kernel
