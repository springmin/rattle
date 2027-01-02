-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LSUI SWPT/SWPTA/SWPTAL/SWPTL unprivileged atomic swap:
    encodings, decode/encode round trips, 32/64-bit swap semantics, WZR/XZR
    destination and acquire-suppression behavior, and UAO/PAN-sensitive
    unprivileged stage-1 MMU access. -/

def swptI (bits : UInt32) (acquire release : Bool)
    (rs rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivAtomicOp bits .swp acquire release rs rt rn)))

def swptEncodingSamples : List (Instr × UInt32) :=
  [ (swptI 32 false false (x 1) (x 0) (x 2), 0x19218440)
  , (swptI 64 false false (x 1) (x 0) (x 2), 0x59218440)
  , (swptI 64 true false (x 3) (x 4) (x 5), 0x59A384A4)
  , (swptI 32 true true (x 7) (x 6) (x 8), 0x19E78506)
  , (swptI 64 false true (x 9) (x 10) (x 11), 0x5969856A)
  , (swptI 32 false false (x 1) (x 31) (x 2), 0x1921845F)
  , (swptI 64 false true (x 9) (x 31) (x 11), 0x5969857F)
  ]

theorem lsui_swpt_encodings :
    swptEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x19A1845F = some (swptI 32 false false (x 1) (x 31) (x 2)) ∧
    encode (swptI 32 true false (x 1) (x 31) (x 2)) = 0x1921845F := by
  decide +kernel

def swptRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem lsui_swpt_pure_semantics :
    let mem := Memory.write64 Memory.zero 0x9000 0x11223344FFFFFFFE
    let r32 := swptRun
      { mem := mem
        regs := (((RegFile.zero.set (x 1) 0xFFFFFFFF00000003).set
          (x 2) 0xAAAA).set (x 3) 0x9000) }
      (swptI 32 false false (x 1) (x 2) (x 3))
    let r64 := swptRun
      { mem := Memory.write64 Memory.zero 0x9000 0x0123456789ABCDEF
        regs := (((RegFile.zero.set (x 1) 0xFEDCBA9876543210).set
          (x 4) 0).set (x 5) 0x9000) }
      (swptI 64 true false (x 1) (x 4) (x 5))
    r32.getReg (x 2) = 0x00000000FFFFFFFE ∧
    r32.getReg (x 3) = 0x9000 ∧
    r32.pc = 0x2004 ∧
    r32.mem.read64 0x9000 = 0x1122334400000003 ∧
    r64.getReg (x 4) = 0x0123456789ABCDEF ∧
    r64.mem.read64 0x9000 = 0xFEDCBA9876543210 := by
  native_decide

def swptMmuMem (leaf : UInt64) (instr : UInt32) (old : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x8000 old
  let mem := mem.write32 0x400000 instr
  mem.write32 0x400004 (encode .nop)

def swptMmuState (leaf : UInt64) (instr : UInt32) (old operand : UInt64) :
    MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
             mem := swptMmuMem leaf instr old,
             regs := (((RegFile.zero.set (x 1) 0x1000).set (x 3) operand).set
               (x 4) 0xDEAD) }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def swptMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

theorem lsui_swpt_unpriv_mmu :
    let w := encode (swptI 32 false false (x 3) (x 4) (x 1))
    let old := 0x11223344FFFFFFFE
    let rUser := swptMmuStep (swptMmuState 0x8443 w old 3)
    let rPrivFault := swptMmuStep (swptMmuState 0x8403 w old 3)
    rUser.cpu.pc = 0x400004 ∧
    rUser.cpu.getReg (x 4) = 0x00000000FFFFFFFE ∧
    rUser.cpu.mem.read64 0x8000 = 0x1122334400000003 ∧
    rPrivFault.cpu.pc = 0x500200 ∧
    rPrivFault.sys.farEl1 = 0x1000 ∧
    rPrivFault.sys.elrEl1 = 0x400000 ∧
    rPrivFault.sys.esrEl1 = 0x9000000F ∧
    rPrivFault.cpu.getReg (x 4) = 0xDEAD ∧
    rPrivFault.cpu.mem.read64 0x8000 = old := by
  native_decide
