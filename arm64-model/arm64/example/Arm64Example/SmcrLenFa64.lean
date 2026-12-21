-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SMCR_EL1/EL2/EL3.LEN streaming VL selection and FA64 streaming legality. -/

def smcrLenVal (len : UInt64) (fa64 : Bool) : UInt64 :=
  (len &&& 0xF) ||| smcrEzt0Bit ||| (if fa64 then smcrFa64Bit else 0)

def lenState (el : ExceptionLevel) (hcr l1 l2 l3 : UInt64)
    (baseVl : Nat := 512) : MachineState :=
  { cpu := { sve := { vl := baseVl } }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             smcrEl1 := l1, smcrEl2 := l2, smcrEl3 := l3 } }

theorem streaming_vl_selection :
    effectiveStreamingVl (lenState .el1 0 (smcrLenVal 1 false)
      (smcrLenVal 3 false) (smcrLenVal 1 false)) = 256 ∧
    effectiveStreamingVl (lenState .el1 0 (smcrLenVal 0 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false)) = 128 ∧
    effectiveStreamingVl (lenState .el1 0 (smcrLenVal 2 false)
      (smcrLenVal 3 false) (smcrLenVal 1 false)) = 256 ∧
    effectiveStreamingVl (lenState .el1 0 (smcrLenVal 3 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false)) = 512 ∧
    effectiveStreamingVl (lenState .el2 0 (smcrLenVal 0 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false)) = 512 ∧
    effectiveStreamingVl (lenState .el0 (hcrE2hBit ||| hcrTgeBit)
      (smcrLenVal 0 false) (smcrLenVal 1 false) (smcrLenVal 3 false)) = 256 ∧
    effectiveStreamingVl (lenState .el0 0 (smcrLenVal 0 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false)) = 128 ∧
    effectiveStreamingVl (lenState .el3 0 (smcrLenVal 0 false)
      (smcrLenVal 0 false) (smcrLenVal 1 false)) = 256 ∧
    -- Base/implemented VL caps the SMCR-selected value.
    effectiveStreamingVl (lenState .el1 0 (smcrLenVal 3 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false) 256) = 256 := by
  decide +kernel

theorem full_a64_enabled_matrix :
    let fa := smcrFa64Bit ||| smcrEzt0Bit
    let nofa := smcrEzt0Bit
    isFullA64Enabled (lenState .el1 0 fa fa fa) = true ∧
    isFullA64Enabled (lenState .el1 0 nofa fa fa) = false ∧
    isFullA64Enabled (lenState .el1 0 fa nofa fa) = false ∧
    isFullA64Enabled (lenState .el1 0 fa fa nofa) = false ∧
    isFullA64Enabled (lenState .el2 0 nofa fa fa) = true ∧
    isFullA64Enabled (lenState .el2 0 fa nofa fa) = false ∧
    isFullA64Enabled (lenState .el2 0 fa fa nofa) = false ∧
    isFullA64Enabled (lenState .el0 (hcrE2hBit ||| hcrTgeBit)
      nofa fa fa) = true ∧
    isFullA64Enabled (lenState .el0 (hcrE2hBit ||| hcrTgeBit)
      fa nofa fa) = false ∧
    isFullA64Enabled (lenState .el0 0 nofa fa fa) = false ∧
    isFullA64Enabled (lenState .el3 0 nofa nofa fa) = true ∧
    isFullA64Enabled (lenState .el3 0 fa fa nofa) = false := by
  decide +kernel

def cptrEl3AllowR : UInt64 := 0x1100

def streamProgState (w : UInt32) (el : ExceptionLevel) (cpacr : UInt64)
    (l1 l2 l3 : UInt64) (sm za : Bool) (baseVl : Nat := 512)
    (x8 : UInt64 := 0) : MachineState :=
  let m := lenState el 0 l1 l2 l3 baseVl
  { m with
      cpu := { m.cpu with
        pc := 0x2000
        mem := Memory.zero.write32 0x2000 w
        sme := { sm := sm, zaActive := za }
        regs := RegFile.zero.set (x 8) x8 }
      sys := { m.sys with
        cpacrEl1 := cpacr
        cptrEl3 := cptrEl3AllowR
        vbarEl1 := 0x400000
        vbarEl2 := 0x800000
        vbarEl3 := 0x600000 } }

def runStream (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem streaming_ptrue_uses_smcr_len :
    let pt := encode (.vFp (.misc (.svePtrue false 8 31 0)))
    let allow := 0x03330000
    let svl128 := runStream
      (streamProgState pt .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 3 false) (smcrLenVal 3 false) true false 256)
    let svl256 := runStream
      (streamProgState pt .el1 allow (smcrLenVal 1 false)
        (smcrLenVal 3 false) (smcrLenVal 3 false) true false 256)
    svl128.cpu.pc = 0x2004 ∧
    svl128.cpu.sve.vl = 256 ∧
    (svl128.cpu.sve.getP 0).getBit 0 = true ∧
    (svl128.cpu.sve.getP 0).getBit 15 = true ∧
    (svl128.cpu.sve.getP 0).getBit 16 = false ∧
    svl256.cpu.pc = 0x2004 ∧
    svl256.cpu.sve.vl = 256 ∧
    (svl256.cpu.sve.getP 0).getBit 15 = true ∧
    (svl256.cpu.sve.getP 0).getBit 16 = true ∧
    (svl256.cpu.sve.getP 0).getBit 31 = true ∧
    (svl256.cpu.sve.getP 0).getBit 32 = false := by
  native_decide

def filledZaState : SmeState :=
  { sm := true, zaActive := true,
    za := fun j => ZReg.zero.setLane 8 0 (0x40 + UInt64.ofNat j.val) }

theorem streaming_sme_zeroza_uses_smcr_len :
    let w := encode (.vFp (.misc (.smeZtOp (.zeroZa 4 2 (x 8) 4))))
    let allow := 0x03330000
    let m128 :=
      let m := streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 3 false) (smcrLenVal 3 false) true true 256
      { m with cpu := { m.cpu with sme := filledZaState } }
    let m256 :=
      let m := streamProgState w .el1 allow (smcrLenVal 1 false)
        (smcrLenVal 3 false) (smcrLenVal 3 false) true true 256
      { m with cpu := { m.cpu with sme := filledZaState } }
    let s128 := runStream m128
    let s256 := runStream m256
    s128.cpu.pc = 0x2004 ∧
    (smeGetRow s128.cpu.sme 12).getLane 8 0 = 0 ∧
    (smeGetRow s128.cpu.sme 15).getLane 8 0 = 0 ∧
    (smeGetRow s128.cpu.sme 20).getLane 8 0 = 0x54 ∧
    s256.cpu.pc = 0x2004 ∧
    (smeGetRow s256.cpu.sme 12).getLane 8 0 = 0x4C ∧
    (smeGetRow s256.cpu.sme 20).getLane 8 0 = 0 ∧
    (smeGetRow s256.cpu.sme 23).getLane 8 0 = 0 := by
  native_decide

theorem fa64_sve_nonstreaming_traps :
    let w := encode (.vFp (.misc (.sveFexpa 32 (x 0) (x 1))))
    let allow := 0x03330000
    let denied := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 0 false) (smcrLenVal 0 false) true false 128)
    let allowed := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 true)
        (smcrLenVal 0 true) (smcrLenVal 0 true) true false 128)
    let nonStream := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 0 false) (smcrLenVal 0 false) false false 128)
    denied.sys.currentEl = .el1 ∧
    denied.cpu.pc = 0x400000 ∧
    denied.sys.elrEl1 = 0x2000 ∧
    denied.sys.esrEl1 = 0x76000001 ∧
    allowed.sys.currentEl = .el1 ∧
    allowed.cpu.pc = 0x2004 ∧
    nonStream.sys.currentEl = .el1 ∧
    nonStream.cpu.pc = 0x2004 := by
  native_decide

theorem fa64_neon_vector_traps :
    let w := encode (.vadd4s (x 0) (x 1) (x 2))
    let allow := 0x03330000
    let denied := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 0 false) (smcrLenVal 0 false) true false 128)
    let allowed := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 true)
        (smcrLenVal 0 true) (smcrLenVal 0 true) true false 128)
    let nonStream := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 0 false) (smcrLenVal 0 false) false false 128)
    denied.sys.currentEl = .el1 ∧
    denied.cpu.pc = 0x400000 ∧
    denied.sys.elrEl1 = 0x2000 ∧
    denied.sys.esrEl1 = 0x76000001 ∧
    allowed.sys.currentEl = .el1 ∧
    allowed.cpu.pc = 0x2004 ∧
    nonStream.sys.currentEl = .el1 ∧
    nonStream.cpu.pc = 0x2004 := by
  native_decide

theorem fa64_scalar_a64_allowed_in_streaming :
    let w := encode (.addImm (x 0) (x 0) 1 false)
    let allow := 0x03330000
    let s := runStream
      (streamProgState w .el1 allow (smcrLenVal 0 false)
        (smcrLenVal 0 false) (smcrLenVal 0 false) true false 128)
    s.sys.currentEl = .el1 ∧
    s.cpu.pc = 0x2004 ∧
    s.cpu.getReg (x 0) = 1 := by
  native_decide

theorem smcr_len_msr_updates_streaming_vl :
    let msr := encode (.msr .smcrEl1 (x 1))
    let pt := encode (.vFp (.misc (.svePtrue false 8 31 0)))
    let mem :=
      (Memory.zero.write32 0x2000 msr).write32 0x2004 pt
    let allow := 0x03330000
    let m0 := lenState .el1 0 (smcrLenVal 0 false)
      (smcrLenVal 3 false) (smcrLenVal 3 false) 256
    let m1 : MachineState :=
      { m0 with
          cpu := { m0.cpu with
            pc := 0x2000
            mem := mem
            regs := RegFile.zero.set (x 1) 1
            sme := { sm := true } }
          sys := { m0.sys with
            cpacrEl1 := allow
            cptrEl3 := cptrEl3AllowR
            vbarEl1 := 0x400000
            vbarEl2 := 0x800000
            vbarEl3 := 0x600000 } }
    let s1 := runStream m1
    let s2 := runStream { s1 with cpu := { s1.cpu with pc := 0x2004 } }
    s1.cpu.pc = 0x2004 ∧
    s1.sys.smcrEl1 &&& 0xF = 1 ∧
    s2.cpu.pc = 0x2008 ∧
    (s2.cpu.sve.getP 0).getBit 16 = true ∧
    (s2.cpu.sve.getP 0).getBit 31 = true ∧
    (s2.cpu.sve.getP 0).getBit 32 = false ∧
    s2.cpu.sve.vl = 256 := by
  native_decide
