-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! PAuth FPAC/PACFail exception mode and TBI/MTE tag interaction. -/

def pm (op : PauthOp) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauth op rd rn rm)))

def pmKeys (mode : PauthMode) : PauthState :=
  { apiaLo := 0x1111222233334444, apiaHi := 0xAAAABBBBCCCCDDDD
    apibLo := 0x5555666677778888, apibHi := 0xEEEEFFFF00001111
    apdaLo := 0x2222333344445555, apdaHi := 0xBBBBCCCCDDDDEEEE
    apdbLo := 0x6666777788889999, apdbHi := 0xFFFF000011112222
    apgaLo := 0x13579BDF2468ACE0, apgaHi := 0xFEDCBA9876543210
    enIA := true, enIB := true, enDA := true, enDB := true
    mode := mode }

theorem pauth_tbi_and_mtx_modes :
    let k := pmKeys {}
    let ptrTag : UInt64 := 0xAB00000000001234
    let ptrMtx : UInt64 := 0x0500000000001234
    let modv : UInt64 := 0x0000000012345678
    let modeTbi : PauthMode := { tbi0 := true }
    let modeTbiTbid : PauthMode := { tbi0 := true, tbid0 := true }
    let modePa2Tbi : PauthMode := { pauth2 := true, tbi0 := true }
    let modePa2Mtx : PauthMode := { pauth2 := true, mtx0 := true }
    let signedTbi := pauthAddPacMode modeTbi false ptrTag modv k.apiaHi k.apiaLo
    let authTbi := pauthAuthPointerMode modeTbi false signedTbi modv
      k.apiaHi k.apiaLo 0
    let badTbi := pauthAuthPointerMode modeTbi false signedTbi 0
      k.apiaHi k.apiaLo 0
    let strippedTbi := pauthStripPointerMode modeTbi false signedTbi
    let signedPa2Tbi := pauthAddPacMode modePa2Tbi false ptrTag modv
      k.apiaHi k.apiaLo
    let authPa2Tbi := pauthAuthPointerMode modePa2Tbi false signedPa2Tbi modv
      k.apiaHi k.apiaLo 0
    let badPa2Tbi := pauthAuthPointerMode modePa2Tbi false signedPa2Tbi 0
      k.apiaHi k.apiaLo 0
    let signedPa2Mtx := pauthAddPacMode modePa2Mtx true ptrMtx modv
      k.apdaHi k.apdaLo
    let authPa2Mtx := pauthAuthPointerMode modePa2Mtx true signedPa2Mtx modv
      k.apdaHi k.apdaLo 0
    let badPa2Mtx := pauthAuthPointerMode modePa2Mtx true signedPa2Mtx 0
      k.apdaHi k.apdaLo 0
    let strippedMtx := pauthStripPointerMode modePa2Mtx true signedPa2Mtx
    modeTbi.effectiveTbi ptrTag false = true ∧
    modeTbi.effectiveTbi ptrTag true = true ∧
    modeTbiTbid.effectiveTbi ptrTag false = true ∧
    modeTbiTbid.effectiveTbi ptrTag true = false ∧
    modePa2Mtx.effectiveMtx ptrMtx false = true ∧
    modePa2Mtx.effectiveMtx ptrMtx true = false ∧
    (signedTbi &&& pauthPacTopByteMask) =
      (ptrTag &&& pauthPacTopByteMask) ∧
    signedTbi ≠ ptrTag ∧
    authTbi.value = ptrTag ∧ authTbi.failed = false ∧
    badTbi.failed = true ∧
    (badTbi.value &&& pauthPacTopByteMask) =
      (ptrTag &&& pauthPacTopByteMask) ∧
    ((badTbi.value >>> 53) &&& 3) = 1 ∧
    strippedTbi = ptrTag ∧
    (signedPa2Tbi &&& pauthPacTopByteMask) =
      (ptrTag &&& pauthPacTopByteMask) ∧
    authPa2Tbi.value = ptrTag ∧ authPa2Tbi.failed = false ∧
    badPa2Tbi.failed = true ∧
    (badPa2Tbi.value &&& pauthPacTopByteMask) =
      (ptrTag &&& pauthPacTopByteMask) ∧
    (signedPa2Mtx &&& pauthTagNibbleMask) =
      (ptrMtx &&& pauthTagNibbleMask) ∧
    signedPa2Mtx ≠ ptrMtx ∧
    authPa2Mtx.value = ptrMtx ∧ authPa2Mtx.failed = false ∧
    badPa2Mtx.failed = true ∧
    (badPa2Mtx.value &&& pauthTagNibbleMask) =
      (ptrMtx &&& pauthTagNibbleMask) ∧
    strippedMtx = ptrMtx := by
  native_decide

def outcomeSyndrome : Outcome → Option UInt32
  | .pacFail _ syn => some syn
  | _ => none

def outcomeRegister (o : Outcome) (r : Reg) : UInt64 :=
  match o with
  | .pacFail s _ => s.getReg r
  | .running s => s.getReg r
  | _ => 0

theorem pauth_fpac_pure_outcomes :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let k := pmKeys { fpac := true }
    let sBase : State :=
      { pc := 0x2000, sp := 0, pauth := k
        regs := ((RegFile.zero.set (x 0) ptr).set (x 1) modv).set
          (x 30) ptr }
    let sPac := match exec sBase (pm .pacia (x 0) (x 1) (x 0)) with
      | .running s => s | _ => {}
    let sBadRegs := (sPac.regs.set (x 1) 0).set (x 30)
      (pauthAddPac ptr modv k.apiaHi k.apiaLo)
    let sBad : State := { sPac with regs := sBadRegs }
    let autA := exec sBad (pm .autia (x 0) (x 1) (x 0))
    let autB := exec sBad (pm .autib (x 0) (x 1) (x 0))
    let autDA := exec sBad (pm .autda (x 0) (x 1) (x 0))
    let autDB := exec sBad (pm .autdb (x 0) (x 1) (x 0))
    let autSp := exec sBad (pm .autiasp (x 30) (x 31) (x 0))
    let sNoFpac : State := { sBad with pauth := pmKeys {} }
    let okNoFpac := match exec sNoFpac (pm .autia (x 0) (x 1) (x 0)) with
      | .running _ => true | _ => false
    let sCombRegs := (sBad.regs.set (x 0) 0x0000123456789ABC).set (x 1) 0
    let sComb : State :=
      { sBad with pauth := pmKeys { fpacCombine := true }, regs := sCombRegs }
    let brCombRegs := (sBad.regs.set (x 0)
      (pauthAddPac ptr modv k.apiaHi k.apiaLo)).set (x 1) 0
    let brCombBase : State :=
      { sComb with pauth := pmKeys { fpacCombine := true } }
    let brComb : State := { brCombBase with regs := brCombRegs }
    let brFail := exec brComb
      (.vFp (.misc (.smeZtOp (.pauthBranch .braa (x 0) (x 1)))))
    let brNoComb : State := { brComb with pauth := pmKeys { fpac := true } }
    let brOk := match exec brNoComb
      (.vFp (.misc (.smeZtOp (.pauthBranch .braa (x 0) (x 1))))) with
      | .running _ => true | _ => false
    outcomeSyndrome autA = some 0 ∧
    outcomeSyndrome autB = some 1 ∧
    outcomeSyndrome autDA = some 2 ∧
    outcomeSyndrome autDB = some 3 ∧
    outcomeSyndrome autSp = some 0 ∧
    outcomeRegister autA (x 0) =
      (match exec sBase (pm .pacia (x 0) (x 1) (x 0)) with
       | .running s => s.getReg (x 0) | _ => 0) ∧
    okNoFpac = true ∧
    outcomeSyndrome brFail = some 0 ∧
    brOk = true := by
  native_decide

theorem pauth_system_fpac_and_tbi :
    let ptr : UInt64 := 0x0000123456789ABC
    let ptrTag : UInt64 := 0xAB00000000001234
    let modv : UInt64 := 0x0000000012345678
    let keys := pmKeys {}
    let signedA := pauthAddPacMode { tbi0 := true } false ptrTag modv
      keys.apiaHi keys.apiaLo
    let wAut := encode (pm .autia (x 0) (x 1) (x 0))
    let wPac := encode (pm .pacia (x 0) (x 1) (x 0))
    let wPacDa := encode (pm .pacda (x 0) (x 1) (x 0))
    let wAutDa := encode (pm .autda (x 0) (x 1) (x 0))
    let fpacMode : PauthMode := { fpac := true }
    let mFpac : MachineState :=
      { cpu := { pc := 0x2000, sp := modv
                 mem := Memory.write32 Memory.zero 0x2000 wAut
                 regs := (RegFile.zero.set (x 0) signedA).set (x 1) modv
                 pauth := pmKeys fpacMode }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, spSel := false, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
                 hcrEl2 := hcrApiBit, scrEl3 := scrApiBit,
                 sctlrEl1 := sctlrEnIaBit } }
    let mFpacBad : MachineState :=
      { mFpac with cpu := { mFpac.cpu with
          regs := (mFpac.cpu.regs.set (x 1) 0) } }
    let okFpac : MachineState := match stepSystemWithSysRegs mFpacBad with
      | .running m => m | _ => {}
    let mFpacEl0 : MachineState :=
      { cpu := { pc := 0x2000, sp := modv
                 mem := Memory.write32 Memory.zero 0x2000 wAut
                 regs := (RegFile.zero.set (x 0) signedA).set (x 1) 0
                 pauth := pmKeys fpacMode }
        sys := { currentEl := .el0,
                 pstate := { el := .el0, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
                 hcrEl2 := hcrE2hBit ||| hcrTgeBit ||| hcrApiBit,
                 scrEl3 := scrApiBit, sctlrEl1 := 0,
                 sctlrEl2 := sctlrEnIbBit } }
    let fpacBus : MachineState :=
      { mFpacEl0 with
        cpu := { mFpacEl0.cpu with
          regs := (mFpacEl0.cpu.regs.set (x 0) signedA) },
        sys := { mFpacEl0.sys with sctlrEl2 := sctlrEnIaBit } }
    let fpacEl0 : MachineState := match stepSystemWithSysRegs fpacBus with
      | .running m => m | _ => {}
    let tcrTbi := (1 : UInt64) <<< 37
    let mTbi : MachineState :=
      { cpu := { pc := 0x2000, sp := modv
                 mem := Memory.write32 (Memory.write32 Memory.zero 0x2000 wPac)
                   0x2004 wAut
                 regs := (RegFile.zero.set (x 0) ptrTag).set (x 1) modv
                 pauth := pmKeys {} }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
                 hcrEl2 := hcrApiBit, scrEl3 := scrApiBit,
                 sctlrEl1 := sctlrEnIaBit, tcrEl1 := tcrTbi } }
    let tbi1 : MachineState := match stepSystemWithSysRegs mTbi with
      | .running m => m | _ => {}
    let tbi2 : MachineState := match stepSystemWithSysRegs tbi1 with
      | .running m => m | _ => {}
    let tcrMtx := ((1 : UInt64) <<< 37) ||| ((1 : UInt64) <<< 38) |||
      ((1 : UInt64) <<< 51) ||| ((1 : UInt64) <<< 52) |||
      ((1 : UInt64) <<< 60) ||| ((1 : UInt64) <<< 61)
    let modeSync : PauthMode := (syncPauthToCpu mTbi).cpu.pauth.mode
    let mModeSync : MachineState := { mTbi with sys := { mTbi.sys with
      tcrEl1 := tcrMtx } }
    let synced := (syncPauthToCpu mModeSync).cpu.pauth.mode
    okFpac.sys.currentEl = .el1 ∧
    okFpac.cpu.pc = 0x400000 ∧
    okFpac.sys.esrEl1 = esrForPacFail 0 ∧
    okFpac.sys.elrEl1 = 0x2000 ∧
    okFpac.cpu.getReg (x 0) = signedA ∧
    fpacEl0.sys.currentEl = .el2 ∧
    fpacEl0.cpu.pc = 0x800400 ∧
    fpacEl0.sys.esrEl2 = esrForPacFail 0 ∧
    fpacEl0.sys.elrEl2 = 0x2000 ∧
    modeSync.tbi0 = true ∧
    modeSync.tbi1 = false ∧
    modeSync.tbid0 = false ∧
    modeSync.tbid1 = false ∧
    modeSync.mtx0 = false ∧
    modeSync.mtx1 = false ∧
    synced.tbi0 = true ∧ synced.tbi1 = true ∧
    synced.tbid0 = true ∧ synced.tbid1 = true ∧
    synced.mtx0 = true ∧ synced.mtx1 = true ∧
    tbi1.cpu.pauth.mode.tbi0 = true ∧
    (tbi1.cpu.getReg (x 0) &&& pauthPacTopByteMask) =
      (ptrTag &&& pauthPacTopByteMask) ∧
    tbi1.cpu.pc = 0x2004 ∧
    tbi2.cpu.getReg (x 0) = ptrTag ∧
    tbi2.cpu.pc = 0x2008 := by
  native_decide
