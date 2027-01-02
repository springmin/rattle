-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.SysRegStep
import Arm64.Exec.MemoryAccess

namespace Arm64

def MachineState.setReg (m : MachineState) (r : Reg) (v : UInt64) (useSp : Bool := false) : MachineState :=
  { m with cpu := m.cpu.setReg r v useSp }

def MachineState.setV (m : MachineState) (r : Reg) (v : VReg) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setV r v } }

def MachineState.setD (m : MachineState) (r : Reg) (v : UInt64) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setD r v } }

def MachineState.setS (m : MachineState) (r : Reg) (v : UInt32) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setS r v } }

private def signedOfSize (v : UInt64) (size : Nat) : UInt64 :=
  match size with
  | 1 => signExtend8 v
  | 2 => signExtend16 v
  | 4 => signExtend32 v
  | _ => v

private def mmuNextOk (m : MachineState) (pc : UInt64) : SystemOutcome :=
  let s : MachineState := { m with cpu := { m.cpu with pc := pc + 4 } }
  let sEsb := if m.instructionWord == esbEncoding then esbOperation s else s
  let s' :=
    if dbgSoftwareStepActive m then
      takeDebugException sEsb (esrForSoftwareStep (dbgSameEl m))
    else sEsb
  .running (tickAndService s' 1)

private inductive FaultLoadLane where
  | loaded (value : UInt64) (m : MachineState)
  | suppressed (m : MachineState)
  | abort (m : MachineState)

private inductive FaultLoadResult where
  | ok (sve : SveState) (m : MachineState)
  | fault (m : MachineState)

private def translateFaultLoadRead (m : MachineState) (va : UInt64) :
    TranslationResult × MachineState :=
  let priv := dataAccessPrivilege m
  match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
  | some e =>
      if checkPermissionFull e.attrs .read priv (nv1Stage1Enabled m)
          (dataPanEnabled m) (dataEpanEnabled m) (s1PermConfig m) then
        (.ok (e.paPage ||| (va &&& 0xFFF)) e.attrs, m)
      else (.fault .permission, m)
  | none =>
      let (tr, mem') := translateStage1ForUpdate m va .read priv
      let mMem := { m with cpu := { m.cpu with mem := mem' } }
      match tr with
      | .ok pa attrs =>
          (.ok pa attrs, { mMem with tlb := mMem.tlb.insert va pa attrs })
      | .fault f => (.fault f, mMem)

/-- Per-element SVE first-fault/non-fault read with stage-1 translation, TLB
    caching and MemSingleNF Device-memory suppression. -/
private def faultLoadLaneRead (m : MachineState) (va : UInt64) (srcBytes : Nat)
    (nonFault firstPending : Bool) : FaultLoadLane :=
  let (tr, m1) := translateFaultLoadRead m va
  match tr with
  | .fault f =>
      if nonFault || !firstPending then .suppressed m1
      else .abort (translationFaultState m f va)
  | .ok pa attrs =>
      let kind := classifyMemAttr m.sys.mairEl1 attrs
      if kind == .device && (nonFault || !firstPending) then
        .suppressed m1
      else
        .loaded (readLeAux m1.cpu.mem pa srcBytes 0) m1

private def sveFaultLoadSystem (m : MachineState) (nonFault signed : Bool)
    (srcBits bits vl : Nat) (pred : PReg) (base : UInt64) (zt : Reg) :
    FaultLoadResult :=
  let srcBytes := srcBits / 8
  let destBytes := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → PReg → Bool → Bool → MachineState → FaultLoadResult
    | 0, _, zacc, ffr, _, _, mAcc =>
        let sve' := { (mAcc.cpu.sve.setZ zt zacc) with ffr := ffr }
        .ok sve' mAcc
    | fuel + 1, i, zacc, ffr, firstPending, faulted, mAcc =>
        let active := svePredLane pred destBytes i
        let va := base + UInt64.ofNat (i * srcBytes)
        if active then
          if faulted then
            let ffr' := clearPredLaneBits ffr destBytes i
            go fuel (i + 1) zacc ffr' false true mAcc
          else
            match faultLoadLaneRead mAcc va srcBytes nonFault firstPending with
            | .abort mAbort => .fault mAbort
            | .suppressed mMid =>
                let ffr' := clearPredLaneBits ffr destBytes i
                go fuel (i + 1) zacc ffr' false true mMid
            | .loaded raw mMid =>
                let v := if signed then signExtendN raw srcBits else raw &&& mask
                let zacc' := zacc.setLane bits i (v &&& mask)
                go fuel (i + 1) zacc' ffr false false mMid
        else
          let ffr' := if faulted then clearPredLaneBits ffr destBytes i else ffr
          go fuel (i + 1) zacc ffr' firstPending faulted mAcc
  go lanes 0 ZReg.zero m.cpu.sve.ffr (not nonFault) false m

inductive MopsMmuOutcome where
  | ok (m : MachineState)
  | fault (m : MachineState)

private def mopsExecCopyBytesMmu (plan : MopsPlan) (rpriv wpriv : AccessPrivilege)
    (rdv rsv rnv : UInt64) (m0 : MachineState) : MopsMmuOutcome :=
  let total := plan.stageBytes
  let rec go : Nat → Nat → MachineState → MopsMmuOutcome
    | 0, copied, m =>
        let cache' := plan.updateCache m.cpu.mopsCache
        let cpu' := mopsCommitCpySuccess
          { m.cpu with mopsCache := cache' } plan rdv rsv rnv
        .ok { m with cpu := cpu' }
    | fuel + 1, copied, m =>
        let offNat := if plan.forward then copied else total - 1 - copied
        let vaDst := plan.memDst + UInt64.ofNat offNat
        let vaSrc := plan.memSrc + UInt64.ofNat offNat
        match mmuLoadByteMops m vaSrc rpriv with
        | .fault mF _ =>
            let cpu' := mopsCommitCpyFault mF.cpu plan rdv rsv rnv copied
            .fault { mF with cpu := cpu' }
        | .ok value m1 =>
            let byte := UInt8.ofNat (value &&& 0xFF).toNat
            match mmuStoreByteMops m1 vaDst byte wpriv with
            | .fault mF _ =>
                let cpu' := mopsCommitCpyFault mF.cpu plan rdv rsv rnv copied
                .fault { mF with cpu := cpu' }
            | .ok _ m2 => go fuel (copied + 1) m2
  go total 0 m0

private def mopsExecSetBytesMmu (plan : MopsPlan) (priv : AccessPrivilege)
    (rdv rnv : UInt64) (m0 : MachineState) : MopsMmuOutcome :=
  let dataByte := UInt8.ofNat ((m0.cpu.getReg plan.rs &&& 0xFF).toNat)
  let total := plan.stageBytes
  let rec go : Nat → Nat → MachineState → MopsMmuOutcome
    | 0, copied, m =>
        let cache' := plan.updateCache m.cpu.mopsCache
        let cpu' := mopsCommitSetSuccess
          { m.cpu with mopsCache := cache' } plan rdv rnv
        .ok { m with cpu := cpu' }
    | fuel + 1, copied, m =>
        let va := plan.memDst + UInt64.ofNat copied
        match mmuStoreByteMops m va dataByte priv with
        | .fault mF _ =>
            let cpu' := mopsCommitSetFault mF.cpu plan rdv rnv copied
            .fault { mF with cpu := cpu' }
        | .ok _ m1 =>
            let m2 :=
              if plan.kind == .setg then
                { m1 with cpu := m1.cpu.setMteTag va (mteTagOfAddress va) }
              else m1
            go fuel (copied + 1) m2
  go total 0 m0

/-- Execute one FEAT_MOPS stage through stage-1 translation byte-by-byte,
    applying CPY/SET option privilege bits, partial-progress register updates
    on the first translation fault, and SETG address-tag updates. -/
def mopsExecStageMmu (m : MachineState) (kind : MopsKind) (stage : MopsStage)
    (options : UInt32) (rd rs rn : Reg) : MopsMmuOutcome :=
  let rdv := m.cpu.getReg rd
  let rsv := m.cpu.getReg rs
  let rnv := m.cpu.getReg rn
  match mopsBuildPlan kind stage options rd rs rn rdv rsv rnv
      m.cpu.flags m.cpu.mopsOptionA with
  | .ok plan =>
      if plan.stageBytes == 0 then
        let cpu' :=
          match kind with
          | .cpy | .cpyf => mopsCommitCpySuccess m.cpu plan rdv rsv rnv
          | .set | .setg => mopsCommitSetSuccess m.cpu plan rdv rnv
        .ok { m with cpu := cpu' }
      else match kind with
      | .cpy | .cpyf =>
          let rpriv :=
            if (options &&& mopsCpyReadUnprivBit) != 0 then unprivAccessPrivilege m
            else dataAccessPrivilege m
          let wpriv :=
            if (options &&& mopsCpyWriteUnprivBit) != 0 then unprivAccessPrivilege m
            else dataAccessPrivilege m
          mopsExecCopyBytesMmu plan rpriv wpriv rdv rsv rnv m
      | .set | .setg =>
          let priv :=
            if (options &&& mopsCpyWriteUnprivBit) != 0 then unprivAccessPrivilege m
            else dataAccessPrivilege m
          mopsExecSetBytesMmu plan priv rdv rnv m
  | _ => .ok m

/-- Execute one instruction with EL1 stage-1 MMU translation for scalar LDR/STR forms. -/
def stepSystemMmu (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  if !mmuEnabledForMachine m then
    stepSystemWithSysRegs m takeSvc
  else
    match trappedInstructionState? m with
    | some trapped => .running (tickAndService trapped 1)
    | none =>
    match debugExceptionBeforeExecution? m with
    | some mDebug => .running (tickAndService mDebug 1)
    | none =>
    match btiPreExecution m with
    | .trapped mBti => .running (tickAndService mBti 1)
    | .normal mBti =>
    match mtePreExecution mBti with
    | .trapped mTag => .running (tickAndService mTag 1)
    | .normal mPre =>
    match mopsPreExecution mPre with
    | .trapped mMops => .running (tickAndService mMops 1)
    | .normal m =>
    let pc := m.cpu.pc
    let w := m.instructionWord
    match decode? w with
    | some (.ldpQ rt rt2 rn imm7) =>
        let va := pairAddressQ (m.cpu.getReg rn true) imm7
        match mmuLoad128Cached m va with
        | .ok lo1 hi1 m1 =>
            match mmuLoad128Cached m1 (va + 16) with
            | .ok lo2 hi2 m2 =>
                mmuNextOk ((m2.setV rt { lo := lo1, hi := hi1 }).setV rt2 { lo := lo2, hi := hi2 }) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.stpQ rt rt2 rn imm7) =>
        let va := pairAddressQ (m.cpu.getReg rn true) imm7
        let v1 := m.cpu.fp.getV rt
        let v2 := m.cpu.fp.getV rt2
        match mmuStore128Cached m va v1.lo v1.hi with
        | .ok _ m1 =>
            match mmuStore128Cached m1 (va + 16) v2.lo v2.hi with
            | .ok _ m2 => mmuNextOk m2 pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.ldrQ rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
        match mmuLoad128Cached m va with
        | .ok lo hi m' => mmuNextOk (m'.setV rt { lo := lo, hi := hi }) pc
        | .fault m' _ => .running m'
    | some (.strQ rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
        let v := m.cpu.fp.getV rt
        match mmuStore128Cached m va v.lo v.hi with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrD rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setD rt v) pc
        | .fault m' _ => .running m'
    | some (.strD rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuStore64Cached m va (m.cpu.fp.getD rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrS rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setS rt v.toUInt32) pc
        | .fault m' _ => .running m'
    | some (.strS rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuStore32Cached m va (m.cpu.fp.getS rt).toUInt64 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldp64 mode rt rt2 rn imm7) =>
        let base := m.cpu.getReg rn true
        let va := if mode == .post then base else pairAddress base imm7
        match mmuLoad64Cached m va with
        | .ok v1 m1 =>
            match mmuLoad64Cached m1 (va + 8) with
            | .ok v2 m2 =>
                let m3 := (m2.setReg rt v1).setReg rt2 v2
                if mode == .offset || mode == .noAlloc then mmuNextOk m3 pc
                else mmuNextOk (m3.setReg rn (pairAddress base imm7) true) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.stp64 mode rt rt2 rn imm7) =>
        let base := m.cpu.getReg rn true
        let va := if mode == .post then base else pairAddress base imm7
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m1 =>
            match mmuStore64Cached m1 (va + 8) (m.cpu.getReg rt2) with
            | .ok _ m2 =>
                if mode == .offset || mode == .noAlloc then mmuNextOk m2 pc
                else mmuNextOk (m2.setReg rn (pairAddress base imm7) true) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.ldr64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldr32 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str32 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuStore32Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrb rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuLoadSized m va 1 with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.strb rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuStoreSized m va (m.cpu.getReg rt) 1 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrh rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuLoadSized m va 2 with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.strh rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuStoreSized m va (m.cpu.getReg rt) 2 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrsb64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuLoadSized m va 1 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 1)) pc
        | .fault m' _ => .running m'
    | some (.ldrsh64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuLoadSized m va 2 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 2)) pc
        | .fault m' _ => .running m'
    | some (.ldrsw rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 4)
        match mmuLoadSized m va 4 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 4)) pc
        | .fault m' _ => .running m'
    | some (.ldr64Post rt rn imm9) =>
        let base := m.cpu.getReg rn true
        match mmuLoad64Cached m base with
        | .ok v m' =>
            let m1 := (m'.setReg rt v).setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true
            mmuNextOk m1 pc
        | .fault m' _ => .running m'
    | some (.str64Post rt rn imm9) =>
        let base := m.cpu.getReg rn true
        match mmuStore64Cached m base (m.cpu.getReg rt) with
        | .ok _ m' =>
            let m1 := m'.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true
            mmuNextOk m1 pc
        | .fault m' _ => .running m'
    | some (.ldr64Pre rt rn imm9) =>
        let addr := m.cpu.getReg rn true + UInt64.ofInt (sextBits imm9 9)
        match mmuLoad64Cached m addr with
        | .ok v m' => mmuNextOk ((m'.setReg rt v).setReg rn addr true) pc
        | .fault m' _ => .running m'
    | some (.str64Pre rt rn imm9) =>
        let addr := m.cpu.getReg rn true + UInt64.ofInt (sextBits imm9 9)
        match mmuStore64Cached m addr (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk (m'.setReg rn addr true) pc
        | .fault m' _ => .running m'
    | some (.ldr64Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str64Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldr32Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str32Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuStore32Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.vFp (.misc (.smeZtOp (.unprivMem isLoad bits signed dest64 pauth authKeyB wb rt rn imm9)))) =>
        if pauth then
          let base := m.cpu.getReg rn true
          let op : PauthOp := if authKeyB then .autdb else .autda
          match m.cpu.pauth.execPauthResult op base 0 0 with
          | .pacFail _ => stepSystemWithSysRegs m takeSvc
          | .ok authBase =>
              let va := authBase + UInt64.ofInt (sextBits (imm9 &&& 0x3FF) 10 * 8)
              match mmuLoadSizedPriv m va 8 (dataAccessPrivilege m) with
              | .ok raw m' =>
                  let m1 := m'.setReg rt raw
                  let m2 := if wb then m1.setReg rn va true else m1
                  mmuNextOk m2 pc
              | .fault m' _ => .running m'
        else
          let va := se9Address (m.cpu.getReg rn true) imm9
          let priv := unprivAccessPrivilege m
          if isLoad then
            match mmuLoadSizedPriv m va (bits.toNat / 8) priv with
            | .ok raw m' =>
                let loaded : UInt64 :=
                  if !signed then raw
                  else if bits == 8 then
                    if dest64 then signExtend8 raw else signExtend8 raw &&& 0xFFFFFFFF
                  else if bits == 16 then
                    if dest64 then signExtend16 raw else signExtend16 raw &&& 0xFFFFFFFF
                  else signExtend32 raw
                mmuNextOk (m'.setReg rt loaded) pc
            | .fault m' _ => .running m'
          else
            match mmuStoreSizedPriv m va (m.cpu.getReg rt) (bits.toNat / 8) priv with
            | .ok _ m' => mmuNextOk m' pc
            | .fault m' _ => .running m'
    | some (.vFp (.misc (.smeZtOp (.unprivAtomicOp bits op acquire release rs rt rn)))) =>
        let va := m.cpu.getReg rn true
        let bytes := bits.toNat / 8
        let mask := laneMaskN bits.toNat
        let priv := unprivAccessPrivilege m
        match mmuLoadSizedPriv m va bytes priv with
        | .ok old m1 =>
            let operand := m1.cpu.getReg rs &&& mask
            let newVal : UInt64 :=
              match op with
              | .ldadd => (old + operand) &&& mask
              | .ldclr => (old &&& ~~~operand) &&& mask
              | .ldset => (old ||| operand) &&& mask
              | .swp => operand &&& mask
              | _ => old
            match mmuStoreSizedPriv m1 va newVal bytes priv with
            | .ok _ m2 => mmuNextOk (m2.setReg rt old) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.vFp (.misc (.smeZtOp (.unprivCas isPair acquire release rs rt rn)))) =>
        let va := m.cpu.getReg rn true
        let priv := unprivAccessPrivilege m
        if !isPair then
          match mmuLoadSizedPriv m va 8 priv with
          | .ok old m1 =>
              let expected := m1.cpu.getReg rs
              if old == expected then
                match mmuStoreSizedPriv m1 va (m1.cpu.getReg rt) 8 priv with
                | .ok _ m2 => mmuNextOk (m2.setReg rs old) pc
                | .fault m2 _ => .running m2
              else mmuNextOk (m1.setReg rs old) pc
          | .fault m1 _ => .running m1
        else
          match mmuLoadSizedPriv m va 8 priv with
          | .ok oldLo m1 =>
              match mmuLoadSizedPriv m1 (va + 8) 8 priv with
              | .ok oldHi m2 =>
                  let rs1 := x (rs.val + 1)
                  let rt1 := x (rt.val + 1)
                  if oldLo == m2.cpu.getReg rs && oldHi == m2.cpu.getReg rs1 then
                    match mmuStoreSizedPriv m2 va (m2.cpu.getReg rt) 8 priv with
                    | .ok _ m3 =>
                        match mmuStoreSizedPriv m3 (va + 8)
                            (m3.cpu.getReg rt1) 8 priv with
                        | .ok _ m4 =>
                            let next1 := (m4.setReg rs oldLo).setReg rs1 oldHi
                            mmuNextOk next1 pc
                        | .fault m4 _ => .running m4
                    | .fault m3 _ => .running m3
                  else
                    let next1 := (m2.setReg rs oldLo).setReg rs1 oldHi
                    mmuNextOk next1 pc
              | .fault m2 _ => .running m2
          | .fault m1 _ => .running m1
    | some (.vFp (.misc (.smeZtOp (.unprivExclLoad bits rt rn)))) =>
        let va := m.cpu.getReg rn true
        let bytes := bits.toNat / 8
        let priv := unprivAccessPrivilege m
        match mmuLoadSizedPriv m va bytes priv with
        | .ok raw m1 =>
            let m2 := m1.setReg rt raw
            let m3 := { m2 with cpu := { m2.cpu with exclusive := some va } }
            mmuNextOk m3 pc
        | .fault m1 _ => .running m1
    | some (.vFp (.misc (.smeZtOp (.unprivExclStore bits release ws rt rn)))) =>
        let va := m.cpu.getReg rn true
        let bytes := bits.toNat / 8
        let priv := unprivAccessPrivilege m
        if m.cpu.exclusive == some va then
          match mmuStoreSizedPriv m va (m.cpu.getReg rt) bytes priv with
          | .ok _ m1 =>
              let m2 := m1.setReg ws 0
              let m3 := { m2 with cpu := { m2.cpu with exclusive := none } }
              mmuNextOk m3 pc
          | .fault m1 _ => .running m1
        else
          mmuNextOk (m.setReg ws 1) pc
    | some (.vFp (.misc (.smeZtOp (.unprivExclLoadPlain bits rt rn)))) =>
        let va := m.cpu.getReg rn true
        let bytes := bits.toNat / 8
        let priv := unprivAccessPrivilege m
        match mmuLoadSizedPriv m va bytes priv with
        | .ok raw m1 =>
            let m2 := m1.setReg rt raw
            let m3 := { m2 with cpu := { m2.cpu with exclusive := some va } }
            mmuNextOk m3 pc
        | .fault m1 _ => .running m1
    | some (.vFp (.misc (.smeZtOp (.unprivPair isLoad mode rt rt2 rn imm7)))) =>
        let base := m.cpu.getReg rn true
        let addr := pairAddress base imm7
        let va := if mode == .post then base else addr
        let priv := unprivAccessPrivilege m
        if isLoad then
          match mmuLoadSizedPriv m va 8 priv with
          | .ok v1 m1 =>
              match mmuLoadSizedPriv m1 (va + 8) 8 priv with
              | .ok v2 m2 =>
                  let m3 := (m2.setReg rt v1).setReg rt2 v2
                  if mode == .offset || mode == .noAlloc then
                    mmuNextOk m3 pc
                  else mmuNextOk (m3.setReg rn addr true) pc
              | .fault m2 _ => .running m2
          | .fault m1 _ => .running m1
        else
          match mmuStoreSizedPriv m va (m.cpu.getReg rt) 8 priv with
          | .ok _ m1 =>
              match mmuStoreSizedPriv m1 (va + 8) (m.cpu.getReg rt2) 8 priv with
              | .ok _ m2 =>
                  if mode == .offset || mode == .noAlloc then
                    mmuNextOk m2 pc
                  else mmuNextOk (m2.setReg rn addr true) pc
              | .fault m2 _ => .running m2
          | .fault m1 _ => .running m1
    | some (.vFp (.misc (.smeZtOp (.mops kind stage options rd rs rn)))) =>
        match mopsExecStageMmu m kind stage options rd rs rn with
        | .ok m' =>
            let mAfter : MachineState :=
              { m' with cpu := { m'.cpu with pc := pc + 4 } }
            finishNormalStep m mAfter
        | .fault mFault => .running (tickAndService mFault 1)
    | some i@(.vFp (.misc (.sveFaultLoad nonFault signed srcBits bits pg zt rn isReg rm imm4))) =>
        match trappedInstructionState? m with
        | some trapped => .running (tickAndService trapped 1)
        | none =>
            let vl :=
              if m.cpu.sme.sm then effectiveStreamingVl m
              else effectiveNonStreamingVl m
            let shift := if srcBits == 8 then 0 else if srcBits == 16 then 1
              else if srcBits == 32 then 2 else 3
            let mulVlBytes := (vl / bits.toNat) * (srcBits.toNat / 8)
            let addr := m.cpu.getReg rn true +
              (if nonFault then
                 UInt64.ofInt (sextBits imm4 4 * Int.ofNat mulVlBytes)
               else if isReg then lsl64 (m.cpu.getReg rm) shift
               else 0)
            let pred := m.cpu.sve.getP pg.toNat
            match sveFaultLoadSystem m nonFault signed srcBits.toNat bits.toNat
                vl pred addr zt with
            | .fault mAbort => .running mAbort
            | .ok sve' m' =>
                let cpu := { m'.cpu with pc := pc + 4, sve := sve' }
                .running (tickAndService { m' with cpu := cpu } 1)
    | _ => stepSystemWithSysRegs m takeSvc

end Arm64
