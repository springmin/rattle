-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_CPA / FEAT_CPA2 checked pointer arithmetic: ADDPT/SUBPT,
    MADDPT/MSUBPT, SVE ADDPT/SUBPT/MADPT/MLAPT, SCTLR2 CPTA/CPTM controls,
    access traps and pointer-check poisoning. -/

def ca (isSub : Bool) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cpaAdd isSub rd rn rm)))

def cm (isSub : Bool) (rd rn rm ra : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cpaMul isSub rd rn rm ra)))

def sa (isSub predicated : Bool) (pg : UInt32) (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCpaAdd isSub predicated pg zd zn zm)))

def sm (isLapt : Bool) (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCpaMul isLapt zd zn zm)))

def cpaEncodingSamples : List (Instr × UInt32) :=
  [ (ca false (x 0) (x 1) (x 2), 0x9A022020)
  , (ca true (x 0) (x 1) (x 2), 0xDA022020)
  , (ca false (x 5) (x 6) (x 7), 0x9A0720C5)
  , (ca true (x 5) (x 6) (x 7), 0xDA0720C5)
  , (cm false (x 0) (x 1) (x 2) (x 3), 0x9B620C20)
  , (cm true (x 0) (x 1) (x 2) (x 3), 0x9B628C20)
  , (cm false (x 5) (x 6) (x 7) (x 8), 0x9B6720C5)
  , (cm true (x 5) (x 6) (x 7) (x 8), 0x9B67A0C5)
  , (sa false false 0 (x 0) (x 0) (x 1), 0x04E10800)
  , (sa false false 0 (x 2) (x 2) (x 3), 0x04E30842)
  , (sa true false 0 (x 0) (x 0) (x 1), 0x04E10C00)
  , (sa true false 0 (x 2) (x 2) (x 3), 0x04E30C42)
  , (sa false true 0 (x 0) (x 0) (x 1), 0x04C40020)
  , (sa false true 1 (x 2) (x 2) (x 3), 0x04C40462)
  , (sa true true 0 (x 0) (x 0) (x 1), 0x04C50020)
  , (sa true true 1 (x 2) (x 2) (x 3), 0x04C50462)
  , (sm false (x 0) (x 2) (x 1), 0x44C1D840)
  , (sm false (x 5) (x 7) (x 6), 0x44C6D8E5)
  , (sm true (x 0) (x 1) (x 2), 0x44C2D020)
  , (sm true (x 5) (x 6) (x 7), 0x44C7D0C5)
  ]

theorem cpa_encodings :
    cpaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (.mrs (x 0) .sctlr2El1) = 0xD5381060 ∧
    encode (.mrs (x 0) .sctlr2El2) = 0xD53C1060 ∧
    encode (.mrs (x 0) .sctlr2El3) = 0xD53E1060 ∧
    decode? 0xD5381060 = some (.mrs (x 0) .sctlr2El1) ∧
    decode? 0xD53C1060 = some (.mrs (x 0) .sctlr2El2) ∧
    decode? 0xD53E1060 = some (.mrs (x 0) .sctlr2El3) ∧
    encode (.msr .sctlr2El1 (x 1)) = 0xD5181061 := by
  decide +kernel

abbrev cpaCtrlSys (el : ExceptionLevel) (scr hcrx s1 s2 s3 : UInt64) :
    MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             scrEl3 := scr, hcrxEl2 := hcrx,
             fgt2 := { sctlr2El1 := s1, sctlr2El2 := s2, sctlr2El3 := s3 } } }

theorem cpa_sctlr2_rw_and_effective_controls :
    readSysReg
      (writeSysReg ({} : MachineState) .sctlr2El1 0xFFFFFFFFFFFFFFFF)
      .sctlr2El1 = sctlr2WritableMask ∧
    (writeSysReg ({} : MachineState) .sctlr2El1 0xFFFFFFFFFFFFFFFF).sys.fgt2.sctlr2El1 =
      sctlr2WritableMask ∧
    (writeSysReg ({} : MachineState) .sctlr2El2 sctlr2CptaBit).sys.fgt2.sctlr2El2 =
      sctlr2CptaBit ∧
    (writeSysReg ({} : MachineState) .sctlr2El3 sctlr2CptmBit).sys.fgt2.sctlr2El3 =
      sctlr2CptmBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2El1
      (sctlr2CptaBit ||| sctlr2CptmBit)) .sctlr2El1 =
      (sctlr2CptaBit ||| sctlr2CptmBit) ∧
    effectiveCpta (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit (sctlr2CptaBit ||| sctlr2CptmBit) 0 0) = true ∧
    effectiveCptm (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit (sctlr2CptaBit ||| sctlr2CptmBit) 0 0) = true ∧
    effectiveCpta (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit sctlr2CptmBit 0 0) = false ∧
    effectiveCptm (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit sctlr2CptmBit 0 0) = false ∧
    effectiveCpta (cpaCtrlSys .el0 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit (sctlr2Cpta0Bit ||| sctlr2Cptm0Bit) 0 0) = true ∧
    effectiveCptm (cpaCtrlSys .el0 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit (sctlr2Cpta0Bit ||| sctlr2Cptm0Bit) 0 0) = true ∧
    effectiveCpta (cpaCtrlSys .el0 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit sctlr2CptaBit 0 0) = false ∧
    effectiveCpta (cpaCtrlSys .el2 scrSctlr2enBit 0 0
      (sctlr2CptaBit ||| sctlr2CptmBit) 0) = true ∧
    effectiveCptm (cpaCtrlSys .el2 scrSctlr2enBit 0 0
      (sctlr2CptaBit ||| sctlr2CptmBit) 0) = true ∧
    effectiveCpta (cpaCtrlSys .el2 0 0 0
      (sctlr2CptaBit ||| sctlr2CptmBit) 0) = false ∧
    effectiveCpta (cpaCtrlSys .el3 0 0 0 0
      (sctlr2CptaBit ||| sctlr2CptmBit)) = true ∧
    effectiveCptm (cpaCtrlSys .el3 0 0 0 0
      (sctlr2CptaBit ||| sctlr2CptmBit)) = true ∧
    effectiveCptm (cpaCtrlSys .el3 0 0 0 0 sctlr2CptmBit) = false ∧
    (syncCpaToCpu (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit sctlr2CptaBit 0 0)).cpu.cpaCpta = true := by
  decide +kernel

theorem cpa_sctlr2_trap_matrix :
    sysRegTrapTarget (cpaCtrlSys .el1
      (scrSctlr2enBit ||| scrHxenBit) hcrxSctlr2enBit 0 0 0)
      .sctlr2El1 false = .none ∧
    sysRegTrapTarget (cpaCtrlSys .el1 0 0 0 0 0) .sctlr2El1 false = .toEl2 ∧
    sysRegTrapTarget (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
      hcrxSctlr2enBit 0 0 0) .sctlr2El1 false = .none ∧
    sysRegTrapTarget (cpaCtrlSys .el1 scrHxenBit hcrxSctlr2enBit 0 0 0)
      .sctlr2El1 true = .toEl3 ∧
    sysRegTrapTarget (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit) 0 0 0 0)
      .sctlr2El1 false = .toEl2 ∧
    sysRegTrapTarget
      { cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit) hcrxSctlr2enBit 0 0 0 with
        sys := { (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
          hcrxSctlr2enBit 0 0 0).sys with hcrEl2 := hcrTvmBit } }
      .sctlr2El1 true = .toEl2 ∧
    sysRegTrapTarget
      { cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit) hcrxSctlr2enBit 0 0 0 with
        sys := { (cpaCtrlSys .el1 (scrSctlr2enBit ||| scrHxenBit)
          hcrxSctlr2enBit 0 0 0).sys with hcrEl2 := hcrTrvmBit } }
      .sctlr2El1 false = .toEl2 ∧
    sysRegTrapTarget (cpaCtrlSys .el0
      (scrSctlr2enBit ||| scrHxenBit) hcrxSctlr2enBit 0 0 0)
      .sctlr2El1 false = .toEl1 ∧
    sysRegTrapTarget (cpaCtrlSys .el2 0 0 0 0 0) .sctlr2El2 false = .toEl3 ∧
    sysRegTrapTarget (cpaCtrlSys .el2 scrSctlr2enBit 0 0 0 0)
      .sctlr2El2 false = .none ∧
    sysRegTrapTarget (cpaCtrlSys .el0 scrSctlr2enBit 0 0 0 0)
      .sctlr2El2 true = .toEl2 ∧
    sysRegTrapTarget (cpaCtrlSys .el3 0 0 0 0 0) .sctlr2El3 false = .none ∧
    sysRegTrapTarget (cpaCtrlSys .el1 0 0 0 0 0) .sctlr2El3 true = .toEl3 := by
  decide +kernel

abbrev cpaPureState (cpta cptm : Bool) (x1 x2 x3 : UInt64) : State :=
  { pc := 0x2000, cpaCpta := cpta, cpaCptm := cptm
    regs := ((RegFile.zero.set (x 1) x1).set (x 2) x2).set (x 3) x3 }

def cpaRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem cpa_scalar_add_sub_and_mul :
    let base : UInt64 := 0x0000123456789ABC
    let offGood : UInt64 := 0x0000000000000100
    let offBad : UInt64 := 0x0100000000000000
    let small : UInt64 := 0x0000000000001000
    let big : UInt64 := 0x0000000000002000
    let overflowA : UInt64 := 0x4000000000000000
    let overflowB : UInt64 := 0x0000000000000004
    let wide : UInt64 := 0x003FFFFFFFFFFFFF
    let bit54 : UInt64 := (1 : UInt64) <<< 54
    let sGood := cpaRun (cpaPureState true true base offGood 0)
      (ca false (x 0) (x 1) (x 2))
    let sBad := cpaRun (cpaPureState true true base offBad 0)
      (ca false (x 0) (x 1) (x 2))
    let sOff := cpaRun (cpaPureState false false base offBad 0)
      (ca false (x 0) (x 1) (x 2))
    let sSub := cpaRun (cpaPureState true true small big 0)
      (ca true (x 0) (x 1) (x 2))
    let sMulOk := cpaRun (cpaPureState true true 3 4 base)
      (cm false (x 0) (x 1) (x 2) (x 3))
    let sMulNeg := cpaRun
      (cpaPureState true true 0xFFFFFFFFFFFFFFFF 2 base)
      (cm false (x 0) (x 1) (x 2) (x 3))
    let sMulOv := cpaRun
      (cpaPureState true true overflowA overflowB base)
      (cm false (x 0) (x 1) (x 2) (x 3))
    let sMulOvOff := cpaRun
      (cpaPureState true false overflowA overflowB base)
      (cm false (x 0) (x 1) (x 2) (x 3))
    let sMulSubOv := cpaRun
      (cpaPureState true true overflowA overflowB base)
      (cm true (x 0) (x 1) (x 2) (x 3))
    sGood.getReg (x 0) = base + offGood ∧
    ((sBad.getReg (x 0) >>> 56) &&& 0xFF) = 0 ∧
    ((sBad.getReg (x 0) >>> 55) &&& 1) = 0 ∧
    ((sBad.getReg (x 0) >>> 54) &&& 1) = 1 ∧
    (sBad.getReg (x 0) &&& wide) = ((base + offBad) &&& wide) ∧
    sOff.getReg (x 0) = base + offBad ∧
    ((sSub.getReg (x 0) >>> 56) &&& 0xFF) = 0 ∧
    ((sSub.getReg (x 0) >>> 54) &&& 3) = 1 ∧
    sMulOk.getReg (x 0) = base + 12 ∧
    sMulNeg.getReg (x 0) = base - 2 ∧
    sMulOv.getReg (x 0) = (base ||| bit54) ∧
    sMulOvOff.getReg (x 0) = base ∧
    sMulSubOv.getReg (x 0) = (base ||| bit54) := by
  native_decide

abbrev cpaSveState (cpta cptm : Bool) (vl : Nat)
    (z0 z1 z2 : ZReg) (p0 : PReg) : State :=
  { pc := 0x2000, cpaCpta := cpta, cpaCptm := cptm
    sve := { vl := vl
             z := fun i =>
               if i.val == 0 then z0
               else if i.val == 1 then z1
               else if i.val == 2 then z2 else ZReg.zero
             p := fun i => if i.val == 0 then p0 else PReg.zero } }

theorem cpa_sve_exec_and_access :
    let base0 : UInt64 := 0x0000123456789000
    let base1 : UInt64 := 0x0000200000000000
    let z0 := (ZReg.zero.setLane 64 0 base0).setLane 64 1 base1
    let z1 := (ZReg.zero.setLane 64 0 0x100).setLane 64 1 0x200
    let pOnly0 := PReg.zero.setBit 0
    let sUnpred := cpaRun (cpaSveState true true 128 z0 z1 ZReg.zero PReg.zero)
      (sa false false 0 (x 3) (x 0) (x 1))
    let sPredAdd := cpaRun (cpaSveState true true 128 z0 z1 ZReg.zero pOnly0)
      (sa false true 0 (x 0) (x 0) (x 1))
    let sPredSub := cpaRun (cpaSveState true true 128 z0 z1 ZReg.zero pOnly0)
      (sa true true 0 (x 0) (x 0) (x 1))
    let zPoisonBase := ZReg.zero.setLane 64 0 0x0000123456789ABC
    let zPoisonOff := ZReg.zero.setLane 64 0 0x0100000000000000
    let sPoison := cpaRun
      (cpaSveState true true 128 zPoisonBase zPoisonOff ZReg.zero PReg.zero)
      (sa false false 0 (x 3) (x 0) (x 1))
    let pBase := ZReg.zero.setLane 64 0 0x0000123456789000
    let pAdd := ZReg.zero.setLane 64 0 0x0000345678900000
    let pMul := (ZReg.zero.setLane 64 0 3).setLane 64 1 0x4000000000000000
    let pFactor := (ZReg.zero.setLane 64 0 4).setLane 64 1 4
    let pAddend := (ZReg.zero.setLane 64 0 (pBase.getLane 64 0)).setLane
      64 1 (pAdd.getLane 64 0)
    let sMadpt := cpaRun (cpaSveState true true 128 pMul pFactor pAddend PReg.zero)
      (sm false (x 0) (x 2) (x 1))
    let sMlapt := cpaRun
      (cpaSveState true true 128 pAddend pMul pFactor PReg.zero)
      (sm true (x 0) (x 1) (x 2))
    let bit54 : UInt64 := (1 : UInt64) <<< 54
    let op := MiscOp.smeZtOp (.sveCpaAdd false false 0 (x 0) (x 0) (x 1))
    let sysCpacrOn : MachineState :=
      { cpu := { pc := 0x2000, sve := { vl := 128 } }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 cpacrEl1 := 0x03330000 } }
    let sysCpacrOff : MachineState :=
      { sysCpacrOn with sys := { sysCpacrOn.sys with cpacrEl1 := 0 } }
    let sysStream : MachineState :=
      { sysCpacrOn with cpu := { sysCpacrOn.cpu with
        sme := { sysCpacrOn.cpu.sme with sm := true } } }
    (sUnpred.sve.getZ (x 3)).getLane 64 0 = base0 + 0x100 ∧
    (sUnpred.sve.getZ (x 3)).getLane 64 1 = base1 + 0x200 ∧
    (sPredAdd.sve.getZ (x 0)).getLane 64 0 = base0 + 0x100 ∧
    (sPredAdd.sve.getZ (x 0)).getLane 64 1 = base1 ∧
    (sPredSub.sve.getZ (x 0)).getLane 64 0 = base0 - 0x100 ∧
    (sPredSub.sve.getZ (x 0)).getLane 64 1 = base1 ∧
    (((sPoison.sve.getZ (x 3)).getLane 64 0 >>> 54) &&& 3) = 1 ∧
    (sMadpt.sve.getZ (x 0)).getLane 64 0 = pBase.getLane 64 0 + 12 ∧
    (sMadpt.sve.getZ (x 0)).getLane 64 1 = pAdd.getLane 64 0 ||| bit54 ∧
    (sMlapt.sve.getZ (x 0)).getLane 64 0 = pBase.getLane 64 0 + 12 ∧
    (sMlapt.sve.getZ (x 0)).getLane 64 1 = pAdd.getLane 64 0 ||| bit54 ∧
    accessTrapOfMisc? sysCpacrOn op = none ∧
    accessTrapOfMisc? sysCpacrOff op =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? sysStream op =
      some { kind := .sme .streaming, target := .el1 } := by
  native_decide

abbrev cpaSysProg (w : UInt32) (sctlr2El1 : UInt64)
    (base off : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.write32 Memory.zero 0x2000 w
             regs := (RegFile.zero.set (x 1) base).set (x 2) off }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             scrEl3 := scrSctlr2enBit ||| scrHxenBit,
             hcrxEl2 := hcrxSctlr2enBit,
             fgt2 := { sctlr2El1 := sctlr2El1 } } }

theorem cpa_system_exec_sync :
    let base : UInt64 := 0x0000123456789ABC
    let offBad : UInt64 := 0x0100000000000000
    let wAdd := encode (ca false (x 0) (x 1) (x 2))
    let mOn := cpaSysProg wAdd sctlr2CptaBit base offBad
    let mOff := cpaSysProg wAdd 0 base offBad
    let on : MachineState := match stepSystemWithSysRegs mOn with
      | .running m => m | _ => {}
    let off : MachineState := match stepSystemWithSysRegs mOff with
      | .running m => m | _ => {}
    on.cpu.cpaCpta = true ∧
    on.cpu.pc = 0x2004 ∧
    ((on.cpu.getReg (x 0) >>> 56) &&& 0xFF) = 0 ∧
    ((on.cpu.getReg (x 0) >>> 54) &&& 3) = 1 ∧
    off.cpu.cpaCpta = false ∧
    off.cpu.pc = 0x2004 ∧
    off.cpu.getReg (x 0) = base + offBad := by
  native_decide
