-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_RME_GPC3 APAS alias of SYS #6, C7, C0, #0, Xt: encoding,
    decode/encode round trips and architectural no-op execution (GPC3
    association itself is impdef and outside the architected state model). -/

def apasInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.apas rt))))

theorem apas_encodings :
    encode (apasInstr (x 0)) = 0xD50E7000 ∧
    decode? 0xD50E7000 = some (apasInstr (x 0)) ∧
    encode (apasInstr (x 5)) = 0xD50E7005 ∧
    decode? 0xD50E7005 = some (apasInstr (x 5)) ∧
    encode (apasInstr (x 31)) = 0xD50E701F ∧
    decode? 0xD50E701F = some (apasInstr (x 31)) := by
  decide +kernel

def apasRun (el : ExceptionLevel) (rt : Reg) : State :=
  let instr := apasInstr rt
  let mem := Memory.write32 Memory.zero 0x2000 (encode instr)
  let regs := (RegFile.zero.set (x 5) 0x1122334455667788).set (x 31) 0x99
  let s0 : State := { pc := 0x2000, regs := regs, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem apas_noop_execution :
    let r := apasRun .el1 (x 5)
    let r31 := apasRun .el1 (x 31)
    r.pc = 0x2004 ∧
    r.getReg (x 5) = 0x1122334455667788 ∧
    r.getReg (x 31) = 0 ∧
    r31.pc = 0x2004 ∧
    r31.getReg (x 5) = 0x1122334455667788 := by
  native_decide

theorem apas_no_access_trap :
    accessTrapOfInstr? ({} : MachineState) (apasInstr (x 5)) = none := by
  native_decide
