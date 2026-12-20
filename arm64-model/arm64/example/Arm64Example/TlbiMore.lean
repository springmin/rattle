-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Additional TLBI variants: VAAE1/VALE1/VAALE1 and IS forms. -/

theorem tlbi_more_encodes :
    encode (.vFp (.misc (.tlbiOp 3 false (x 3)))) = 0xD5088763 ∧
    encode (.vFp (.misc (.tlbiOp 3 true (x 3)))) = 0xD5088363 ∧
    encode (.vFp (.misc (.tlbiOp 5 false (x 3)))) = 0xD50887A3 ∧
    encode (.vFp (.misc (.tlbiOp 5 true (x 3)))) = 0xD50883A3 ∧
    encode (.vFp (.misc (.tlbiOp 7 false (x 3)))) = 0xD50887E3 ∧
    encode (.vFp (.misc (.tlbiOp 7 true (x 3)))) = 0xD50883E3 := by
  decide +kernel

theorem tlbi_more_roundtrips :
    decode? (encode (.vFp (.misc (.tlbiOp 3 false (x 3))))) =
      some (.vFp (.misc (.tlbiOp 3 false (x 3)))) ∧
    decode? (encode (.vFp (.misc (.tlbiOp 5 true (x 7))))) =
      some (.vFp (.misc (.tlbiOp 5 true (x 7)))) ∧
    decode? (encode (.vFp (.misc (.tlbiOp 7 false (x 9))))) =
      some (.vFp (.misc (.tlbiOp 7 false (x 9)))) := by
  decide +kernel

def tlbiMoreProgram (op2 : UInt32) : Memory :=
  let mem := Memory.zero.write32 0x2000
    (encode (.vFp (.misc (.tlbiOp op2 false (x 1)))))
  mem.write32 0x2004 (encode .nop)

def tlbiMoreTlb : TlbState :=
  (({ } : TlbState).insert 0x1000 0x8000 0x403).insert 0x2000 0x9000 0x403

def tlbiMoreState (el : ExceptionLevel) (hcr : UInt64) (op2 : UInt32)
    (tlb : TlbState := tlbiMoreTlb) : MachineState :=
  { cpu := { pc := 0x2000, mem := tlbiMoreProgram op2,
             regs := RegFile.zero.set (x 1) 0x1234 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbiMoreStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem tlbi_vaae1_vale1_vaale1_el1_invalidate_page :
    let r3 := tlbiMoreStep (tlbiMoreState .el1 0 3)
    let r5 := tlbiMoreStep (tlbiMoreState .el1 0 5)
    let r7 := tlbiMoreStep (tlbiMoreState .el1 0 7)
    r3.sys.currentEl = .el1 ∧ r3.cpu.pc = 0x2004 ∧
    r3.tlb.lookup 0x1000 = none ∧ r3.tlb.entries.length = 1 ∧
    r5.sys.currentEl = .el1 ∧ r5.cpu.pc = 0x2004 ∧
    r5.tlb.lookup 0x1000 = none ∧ r5.tlb.entries.length = 1 ∧
    r7.sys.currentEl = .el1 ∧ r7.cpu.pc = 0x2004 ∧
    r7.tlb.lookup 0x1000 = none ∧ r7.tlb.entries.length = 1 := by
  native_decide

theorem tlbi_more_ttlb_traps_el2 :
    let r := tlbiMoreStep (tlbiMoreState .el1 hcrTtlbBit 5)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForTlbiOpTrap 5 false (x 1) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.tlb.entries.length = 2 := by
  native_decide

theorem tlbi_more_el0_traps_el1 :
    let r := tlbiMoreStep (tlbiMoreState .el0 0 7)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForTlbiOpTrap 7 false (x 1) ∧
    r.tlb.entries.length = 2 := by
  native_decide


theorem tlbi_aside1_encodes :
    encode (.vFp (.misc (.tlbiOp 2 false (x 2)))) = 0xD5088742 ∧
    encode (.vFp (.misc (.tlbiOp 2 true (x 2)))) = 0xD5088342 := by
  decide +kernel

theorem tlbi_aside1_roundtrip :
    decode? (encode (.vFp (.misc (.tlbiOp 2 false (x 2))))) =
      some (.vFp (.misc (.tlbiOp 2 false (x 2)))) ∧
    decode? (encode (.vFp (.misc (.tlbiOp 2 true (x 2))))) =
      some (.vFp (.misc (.tlbiOp 2 true (x 2)))) := by
  decide +kernel

def tlbiAsidProgram : Memory :=
  let mem := Memory.zero.write32 0x2000
    (encode (.vFp (.misc (.tlbiOp 2 false (x 1)))))
  mem.write32 0x2004 (encode .nop)

def tlbiAsidTlb : TlbState :=
  (({ } : TlbState).insertAsid 0x1000 0x8000 0x403 0x12).insertAsid
    0x2000 0x9000 0x403 0x34

def tlbiAsidState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := tlbiAsidProgram,
             regs := RegFile.zero.set (x 1) (0x0012000000000000 : UInt64) }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlbiAsidTlb }

theorem tlbi_aside1_el1_invalidates_matching_asid :
    let r := tlbiMoreStep (tlbiAsidState .el1 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.tlb.lookup 0x1000 = none ∧
    (r.tlb.lookup 0x2000).map (fun e => e.paPage) = some 0x9000 ∧
    r.tlb.entries.length = 1 := by
  native_decide

theorem tlbi_aside1_ttlb_traps_el2 :
    let r := tlbiMoreStep (tlbiAsidState .el1 hcrTtlbBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForTlbiOpTrap 2 false (x 1) ∧
    r.tlb.entries.length = 2 := by
  native_decide
