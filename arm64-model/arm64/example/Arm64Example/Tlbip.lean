-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SYSINSTR128 TLBIP aliases of SYSP: pair-register encodings,
    encode/decode round trips, odd register rejection, two-address and
    two-ASID invalidation, range pairs, stage-2 dirty-state clearing, and
    EL0/HCR_EL2/FGT trap routing. -/

abbrev tlbipInstr (isVa isInner : Bool) (rt rt2 : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.tlbip isVa isInner rt rt2)))

abbrev tlbipOpInstr (op2 : UInt32) (isInner : Bool) (rt rt2 : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.tlbipOp op2 isInner rt rt2)))

theorem tlbip_encodings :
    encode (tlbipInstr true false (x 0) (x 1)) = 0xD5488720 ∧
    decode? 0xD5488720 = some (tlbipInstr true false (x 0) (x 1)) ∧
    encode (tlbipInstr true true (x 2) (x 3)) = 0xD5488322 ∧
    decode? 0xD5488322 = some (tlbipInstr true true (x 2) (x 3)) ∧
    encode (tlbipInstr false false (x 0) (x 1)) = 0xD5488700 ∧
    decode? 0xD5488700 = some (tlbipInstr false false (x 0) (x 1)) ∧
    encode (tlbipInstr false true (x 30) (x 31)) = 0xD548831E ∧
    decode? 0xD548831E = some (tlbipInstr false true (x 30) (x 31)) ∧
    encode (tlbipInstr true false (x 31) (x 31)) = 0xD548873F ∧
    decode? 0xD548873F = some (tlbipInstr true false (x 31) (x 31)) ∧
    encode (tlbipOpInstr 0x101 true (x 0) (x 1)) = 0xD5488220 ∧
    decode? 0xD5488220 = some (tlbipOpInstr 0x101 true (x 0) (x 1)) ∧
    encode (tlbipOpInstr 0x401 false (x 4) (x 5)) = 0xD5488124 ∧
    decode? 0xD5488124 = some (tlbipOpInstr 0x401 false (x 4) (x 5)) ∧
    encode (tlbipOpInstr 0x500 false (x 6) (x 7)) = 0xD54C8646 ∧
    decode? 0xD54C8646 = some (tlbipOpInstr 0x500 false (x 6) (x 7)) ∧
    decode? 0xD5488721 = none ∧
    decode? 0xD5488723 = none ∧
    encode (tlbipInstr true false (x 1) (x 2)) = 0 ∧
    encode (tlbipInstr true false (x 0) (x 2)) = 0 ∧
    encode (tlbipInstr true false (x 30) (x 30)) = 0 := by
  decide +kernel

def tlbipTlb : TlbState :=
  { entries :=
      [ { vaPage := 0x1000, paPage := 0xA000, asid := 1 }
      , { vaPage := 0x2000, paPage := 0xB000, asid := 2 }
      , { vaPage := 0x3000, paPage := 0xC000, asid := 3 }
      , { vaPage := 0x5000, paPage := 0xD000, asid := 4 } ] }

def tlbipState (el : ExceptionLevel) (instr : Instr)
    (regs : RegFile := RegFile.zero)
    (tlb : TlbState := tlbipTlb) (hcr scr hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := regs
             mem := Memory.zero.write32 0x2000 (encode instr) }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, scrEl3 := scr, hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbipRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def tlbipRegs : RegFile :=
  let r := RegFile.zero
  let r := r.set (x 0) 0x1000
  let r := r.set (x 1) 0x3000
  let r := r.set (x 2) 0x2000
  let r := r.set (x 3) 0x3000
  let r := r.set (x 4) ((1 : UInt64) <<< 48)
  let r := r.set (x 5) ((2 : UInt64) <<< 48)
  let r := r.set (x 6) (((1 : UInt64) <<< 46) ||| 1)
  let r := r.set (x 7) (((1 : UInt64) <<< 46) ||| 3)
  r

theorem tlbip_pair_invalidation :
    let va := tlbipRun (tlbipState .el1
      (tlbipInstr true false (x 0) (x 1)) tlbipRegs)
    let vais := tlbipRun (tlbipState .el1
      (tlbipInstr true true (x 2) (x 3)) tlbipRegs)
    let all := tlbipRun (tlbipState .el1
      (tlbipInstr false false (x 0) (x 1)) tlbipRegs)
    let aside := tlbipRun (tlbipState .el1
      (tlbipOpInstr 0x402 true (x 4) (x 5)) tlbipRegs)
    let range := tlbipRun (tlbipState .el1
      (tlbipOpInstr 0x101 true (x 6) (x 7)) tlbipRegs)
    va.cpu.pc = 0x2004 ∧
    va.tlb.entries.map (fun e => e.vaPage) = [0x2000, 0x5000] ∧
    vais.tlb.entries.map (fun e => e.vaPage) = [0x1000, 0x5000] ∧
    all.tlb.entries.length = 0 ∧
    aside.tlb.entries.map (fun e => e.vaPage) = [0x3000, 0x5000] ∧
    range.tlb.entries.map (fun e => e.vaPage) = [0x5000] ∧
    va.cpu.getReg (x 0) = 0x1000 ∧ va.cpu.getReg (x 1) = 0x3000 := by
  native_decide

def tlbipDirtyTlb : TlbState :=
  let t1 := ({ } : TlbState).insertStage2 0x1000 0x8000 0x483 true false
  t1.insertStage2 0x2000 0x9000 0x483 false false

theorem tlbip_stage2_dirty_pair :
    let d := tlbipRun (tlbipState .el2
      (tlbipOpInstr 0x500 false (x 0) (x 1)) RegFile.zero tlbipDirtyTlb)
    let os := tlbipRun (tlbipState .el3
      (tlbipOpInstr 0x502 false (x 0) (x 1)) RegFile.zero tlbipDirtyTlb)
    let bad := tlbipRun (tlbipState .el1
      (tlbipOpInstr 0x500 false (x 0) (x 1)) RegFile.zero tlbipDirtyTlb
      (hcr := hcrTtlbBit))
    d.cpu.pc = 0x2004 ∧
    (d.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    (d.tlb.lookup 0x2000).map (fun e => e.attrs) = some 0x483 ∧
    os.cpu.pc = 0x2004 ∧
    (os.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x403 ∧
    bad.sys.currentEl = .el1 ∧ bad.cpu.pc = 0x400000 ∧
    bad.sys.esrEl1 = esrForUndefinedInstruction ∧
    (bad.tlb.lookup 0x1000).map (fun e => e.attrs) = some 0x483 := by
  native_decide

theorem tlbip_trap_routing :
    let el0 := tlbipRun (tlbipState .el0
      (tlbipInstr true false (x 0) (x 1)) tlbipRegs)
    let ttlb := tlbipRun (tlbipState .el1
      (tlbipInstr true false (x 0) (x 1)) tlbipRegs (hcr := hcrTtlbBit))
    let bis := tlbipRun (tlbipState .el1
      (tlbipInstr true true (x 2) (x 3)) tlbipRegs (hcr := hcrTtlbisBit))
    let fgt := tlbipRun (tlbipState .el1
      (tlbipInstr true true (x 2) (x 3)) tlbipRegs
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 29))
    let bos := tlbipRun (tlbipState .el1
      (tlbipOpInstr 0x401 false (x 0) (x 1)) tlbipRegs
      (hcr := hcrTtlbbosBit))
    el0.sys.currentEl = .el1 ∧ el0.cpu.pc = 0x400400 ∧
    el0.sys.esrEl1 = esrForTlbiTrap true false (x 0) ∧
    ttlb.sys.currentEl = .el2 ∧ ttlb.cpu.pc = 0x800400 ∧
    ttlb.sys.esrEl2 = esrForTlbiTrap true false (x 0) ∧
    bis.sys.currentEl = .el2 ∧
    bis.sys.esrEl2 = esrForTlbiTrap true true (x 2) ∧
    fgt.sys.currentEl = .el2 ∧
    fgt.sys.esrEl2 = esrForTlbiTrap true true (x 2) ∧
    bos.sys.currentEl = .el2 ∧
    bos.sys.esrEl2 = esrForTlbiOpTrap 0x401 false (x 0) := by
  native_decide
