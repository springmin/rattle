-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! EL2 hypervisor timer registers CNTHP_CTL/TVAL/CVAL_EL2 and
    CNTHV_CTL/TVAL/CVAL_EL2: encodings, read/write semantics, ISTATUS sync,
    signed TVAL writes, privilege traps and PPI 26/28 pending routing. -/

def cntState (el : ExceptionLevel) (physCnt virtCnt : UInt64) : MachineState :=
  { ({ } : MachineState) with
      timer := { ({ } : GenericTimer) with cntpct := physCnt }
      vtimer := { ({ } : GenericTimer) with cntpct := virtCnt }
      sys := { ({ } : MachineState).sys with
        currentEl := el, pstate := { ({ } : PState) with i := true } } }

theorem cnthp_cnthv_encodings :
    encode (.mrs (x 0) .cnthpCtlEl2) = 0xD53CE220 ∧
    encode (.msr .cnthpCtlEl2 (x 1)) = 0xD51CE221 ∧
    encode (.mrs (x 0) .cnthpTvalEl2) = 0xD53CE200 ∧
    encode (.msr .cnthpTvalEl2 (x 1)) = 0xD51CE201 ∧
    encode (.mrs (x 0) .cnthpCvalEl2) = 0xD53CE240 ∧
    encode (.msr .cnthpCvalEl2 (x 1)) = 0xD51CE241 ∧
    encode (.mrs (x 0) .cnthvCtlEl2) = 0xD53CE320 ∧
    encode (.msr .cnthvCtlEl2 (x 1)) = 0xD51CE321 ∧
    encode (.mrs (x 0) .cnthvTvalEl2) = 0xD53CE300 ∧
    encode (.msr .cnthvTvalEl2 (x 1)) = 0xD51CE301 ∧
    encode (.mrs (x 0) .cnthvCvalEl2) = 0xD53CE340 ∧
    encode (.msr .cnthvCvalEl2 (x 1)) = 0xD51CE341 ∧
    decode? 0xD53CE220 = some (.mrs (x 0) .cnthpCtlEl2) ∧
    decode? 0xD53CE200 = some (.mrs (x 0) .cnthpTvalEl2) ∧
    decode? 0xD53CE240 = some (.mrs (x 0) .cnthpCvalEl2) ∧
    decode? 0xD53CE320 = some (.mrs (x 0) .cnthvCtlEl2) ∧
    decode? 0xD53CE300 = some (.mrs (x 0) .cnthvTvalEl2) ∧
    decode? 0xD53CE340 = some (.mrs (x 0) .cnthvCvalEl2) ∧
    decode? 0xD51CE221 = some (.msr .cnthpCtlEl2 (x 1)) ∧
    decode? 0xD51CE201 = some (.msr .cnthpTvalEl2 (x 1)) ∧
    decode? 0xD51CE241 = some (.msr .cnthpCvalEl2 (x 1)) ∧
    decode? 0xD51CE321 = some (.msr .cnthvCtlEl2 (x 1)) ∧
    decode? 0xD51CE301 = some (.msr .cnthvTvalEl2 (x 1)) ∧
    decode? 0xD51CE341 = some (.msr .cnthvCvalEl2 (x 1)) := by
  decide +kernel

theorem cnthp_cnthv_read_write_tval_istatus :
    let m0 := cntState .el2 1000 500
    let p1 := writeSysReg m0 .cnthpCvalEl2 1200
    readSysReg p1 .cnthpCvalEl2 = 1200 ∧
    readSysReg p1 .cnthpTvalEl2 = 200 ∧
    readSysReg (writeSysReg p1 .cnthpCtlEl2 1) .cnthpCtlEl2 = 1 ∧
    readSysReg (writeSysReg m0 .cnthpTvalEl2 0x100) .cnthpCvalEl2 = 1256 ∧
    readSysReg (writeSysReg m0 .cnthpTvalEl2 0xFFFFFFFFFFFFFF9C)
      .cnthpCvalEl2 = 900 ∧
    let pReady := writeSysReg
      (writeSysReg { m0 with timer := { m0.timer with cntpct := 1300 }}
        .cnthpCvalEl2 1200) .cnthpCtlEl2 1
    readSysReg pReady .cnthpCtlEl2 = 5 ∧
    readSysReg pReady .cnthpTvalEl2 = 0xFFFFFF9C ∧
    let v1 := writeSysReg (writeSysReg m0 .cnthvCvalEl2 700) .cnthvCtlEl2 1
    readSysReg v1 .cnthvCvalEl2 = 700 ∧
    readSysReg v1 .cnthvCtlEl2 = 1 ∧
    readSysReg v1 .cnthvTvalEl2 = 200 ∧
    let vReady := writeSysReg
      (writeSysReg { m0 with vtimer := { m0.vtimer with cntpct := 800 }}
        .cnthvCvalEl2 700) .cnthvCtlEl2 3
    readSysReg vReady .cnthvCtlEl2 = 7 ∧
    readSysReg vReady .cnthvTvalEl2 = 0xFFFFFF9C := by
  decide +kernel

theorem cnthp_cnthv_privilege_and_pending :
    sysRegClass .cnthpCtlEl2 = .el2 ∧
    sysRegClass .cnthpCvalEl2 = .el2 ∧
    sysRegClass .cnthvCtlEl2 = .el2 ∧
    sysRegClass .cnthvTvalEl2 = .el2 ∧
    sysRegTrapTarget (cntState .el1 0 0) .cnthpCtlEl2 false = .toEl2 ∧
    sysRegTrapTarget (cntState .el2 0 0) .cnthpCtlEl2 false = .none ∧
    sysRegTrapTarget (cntState .el1 0 0) .cnthvCvalEl2 true = .toEl2 ∧
    let pFired := writeSysReg
      (writeSysReg (cntState .el2 100 0) .cnthpCvalEl2 100)
      .cnthpCtlEl2 1
    hypervisorPhysicalTimerPending pFired ∧
    !hypervisorPhysicalTimerPending
      (writeSysReg pFired .cnthpCtlEl2 3) ∧
    let vFired := writeSysReg
      (writeSysReg (cntState .el2 0 100) .cnthvCvalEl2 100)
      .cnthvCtlEl2 1
    hypervisorVirtualTimerPending vFired ∧
    !hypervisorVirtualTimerPending
      (writeSysReg vFired .cnthvCtlEl2 3) ∧
    let tpHp := tickAndService pFired 1
    ((tpHp.gic.pending >>> 26) &&& 1) = 1 ∧
    let tpHv := tickAndService vFired 1
    ((tpHv.gic.pending >>> 28) &&& 1) = 1 := by
  decide +kernel
