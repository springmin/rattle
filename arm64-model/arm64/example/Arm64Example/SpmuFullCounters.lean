-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64Example.Spmu

open Arm64

/-! Extended FEAT_SPMU System PMU 0 configuration: 16 64-bit event counters
    (SPMCFGR_EL1.N=15, SIZE=0x3F), SPMCNTEN/SPMINTEN/SPMOVS 16-bit masks,
    SPMCR.P resetting all 16 counters, SPMZR_EL0 16-bit zero mask, 64-bit
    counter storage, and bank selection bounds. -/

def spmFullSet (m : MachineState) : MachineState :=
  let m := spmSetCounterValue m 0 0x11
  let m := spmSetCounterValue m 1 0x22
  let m := spmSetCounterValue m 15 0x1122334455667788
  let m := spmSetEvTyperValue m 15 0xABCD1234
  let m := spmSetEvFiltrValue m 15 0x1111
  let m := spmSetEvFilt2RValue m 15 0x2222
  m

theorem spmu_full_counter_profile_and_storage :
    spmCounterMask = 0xFFFF ∧
    spmcfgrValue = 0x1FB3F0F ∧
    ((spmcfgrValue >>> 8) &&& 0x3F) = 0x3F ∧
    (spmcfgrValue &&& 0xFF) = 0x0F ∧
    let m := spmFullSet (spmState .el1 0)
    readSysReg m .spmcfgrEl1 = 0x1FB3F0F ∧
    spmCounterValue m 15 = 0x1122334455667788 ∧
    readSysReg m (.spmSpec .evcntr 15) = 0x1122334455667788 ∧
    readSysReg m (.spmSpec .evtyper 15) = 0xABCD1234 ∧
    readSysReg m (.spmSpec .evfiltr 15) = 0x1111 ∧
    readSysReg m (.spmSpec .evfilt2r 15) = 0x2222 ∧
    readSysReg (writeSysReg m .spmcntensetEl0 0xFFFFFFFFFFFFFFFF)
      .spmcntensetEl0 = 0xFFFF ∧
    readSysReg (writeSysReg m .spmovssetEl0 0xFFFFFFFFFFFFFFFF)
      .spmovssetEl0 = 0xFFFF ∧
    readSysReg (writeSysReg m .spmintensetEl1 0x10000)
      .spmintensetEl1 = 0 ∧
    readSysReg (writeSysReg m .spmintensetEl1 0x8000)
      .spmintensetEl1 = 0x8000 ∧
    let mP := writeSysReg m .spmcrEl0 2
    spmCounterValue mP 0 = 0 ∧ spmCounterValue mP 1 = 0 ∧
    spmCounterValue mP 15 = 0 ∧
    let mZ := writeSysReg m .spmzrEl0 0x8001
    spmCounterValue mZ 0 = 0 ∧
    spmCounterValue mZ 1 = 0x22 ∧
    spmCounterValue mZ 15 = 0 ∧
    let mBank1 := spmState .el1 0 (selr := 1)
    readSysReg mBank1 (.spmSpec .evcntr 0) = 0 ∧
    let mBank1W := writeSysReg mBank1 (.spmSpec .evcntr 0) 0xAA
    readSysReg mBank1W (.spmSpec .evcntr 0) = 0 ∧
    spmCounterValue mBank1W 0 = 0 ∧
    let mOob := writeSysReg m (.spmSpec .evcntr 15) 0x55
    mOob.sys.fgt2.spmu.spmevcntr.length = 16 ∧
    spmCounterValue (spmSetCounterValue m 16 0x99) 16 = 0 ∧
    (spmSetCounterValue m 16 0x99).sys.fgt2.spmu.spmevcntr.length = 16 := by
  native_decide
