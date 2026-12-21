-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD SHA1 and SHA256 crypto instructions. -/

def ashSha1Round (kind : VSha1Kind) (qd sn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha1Round kind qd sn vm)))

def ashSha1H (sd sn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha1H sd sn)))

def ashSha1Su0 (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha1Su0 vd vn vm)))

def ashSha1Su1 (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha1Su1 vd vn)))

def ashSha256Hash (isH2 : Bool) (qd qn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha256Hash isH2 qd qn vm)))

def ashSha256Su0 (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha256Su0 vd vn)))

def ashSha256Su1 (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSha256Su1 vd vn vm)))

def ashEncodingSamples : List (Instr × UInt32) :=
  [ (ashSha1Round .sha1c (x 4) (x 2) (x 3), 0x5E030044)
  , (ashSha1Round .sha1p (x 4) (x 2) (x 3), 0x5E031044)
  , (ashSha1Round .sha1m (x 4) (x 2) (x 3), 0x5E032044)
  , (ashSha1Su0 (x 4) (x 2) (x 3), 0x5E033044)
  , (ashSha256Hash false (x 4) (x 2) (x 3), 0x5E034044)
  , (ashSha256Hash true (x 4) (x 2) (x 3), 0x5E035044)
  , (ashSha256Su1 (x 4) (x 2) (x 3), 0x5E036044)
  , (ashSha1H (x 4) (x 2), 0x5E280844)
  , (ashSha1Su1 (x 4) (x 2), 0x5E281844)
  , (ashSha256Su0 (x 4) (x 2), 0x5E282844)
  , (ashSha1Round .sha1c (x 31) (x 31) (x 31), 0x5E1F03FF)
  , (ashSha256Su0 (x 31) (x 31), 0x5E282BFF)
  ]

theorem adv_simd_sha_encodings :
    ashEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  decide +kernel

def ashFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def ashRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def ashWords (w0 w1 w2 w3 : UInt64) : VReg :=
  { lo := w0 ||| (w1 <<< 32), hi := w2 ||| (w3 <<< 32) }

theorem adv_simd_sha1_exec :
    let xr := ashWords 0x01234567 0x89ABCDEF 0xFEDCBA98 0x76543210
    let yv : VReg := { lo := 0xF0E1D2C3, hi := 0xFFFFFFFFFFFFFFFF }
    let w := ashWords 0x0BADF00D 0x11111111 0x22222222 0x33333333
    let s0 : State := { pc := 0x2000, fp := ashFp [(4, xr), (2, yv), (3, w)] }
    let rC := ashRun s0 (ashSha1Round .sha1c (x 4) (x 2) (x 3))
    let rP := ashRun s0 (ashSha1Round .sha1p (x 4) (x 2) (x 3))
    let rM := ashRun s0 (ashSha1Round .sha1m (x 4) (x 2) (x 3))
    let sH : State :=
      { pc := 0x2000, fp := ashFp [(2, { lo := 0x12345678, hi := 0xABCDEF01 })] }
    let rH := ashRun sH (ashSha1H (x 4) (x 2))
    let d0 : VReg := { lo := 0x1111111122222222, hi := 0x3333333344444444 }
    let n0 : VReg := { lo := 0x5555555566666666, hi := 0x7777777788888888 }
    let m0 : VReg := { lo := 0x99999999AAAAAAAA, hi := 0xBBBBBBBBCCCCCCCC }
    let sU0 : State := { pc := 0x2000, fp := ashFp [(4, d0), (2, n0), (3, m0)] }
    let rU0 := ashRun sU0 (ashSha1Su0 (x 4) (x 2) (x 3))
    let d1 : VReg := { lo := 0x0123456789ABCDEF, hi := 0x1111222233334444 }
    let n1 : VReg := { lo := 0x5555666677778888, hi := 0x9999AAAABBBBCCCC }
    let sU1 : State := { pc := 0x2000, fp := ashFp [(4, d1), (2, n1)] }
    let rU1 := ashRun sU1 (ashSha1Su1 (x 4) (x 2))
    rC.pc = 0x2004 ∧
    rC.fp.getV (x 4) =
      ({ lo := 0x229AB225AA35C4A4, hi := 0x07F54A92E0426207 } : VReg) ∧
    rP.fp.getV (x 4) =
      ({ lo := 0x2F56C52CE1359AC8, hi := 0xC886ED457A1C3CA2 } : VReg) ∧
    rM.fp.getV (x 4) =
      ({ lo := 0x71F7C3FF990C0237, hi := 0x07F54A92D91D5FE7 } : VReg) ∧
    rH.fp.getV (x 4) = ({ lo := 0x048D159E, hi := 0 } : VReg) ∧
    rU0.fp.getV (x 4) =
      ({ lo := 0xBBBBBBBBCCCCCCCC, hi := 0xDDDDDDDDEEEEEEEE } : VReg) ∧
    rU1.fp.getV (x 4) =
      ({ lo := 0x75311357B9FD5713, hi := 0x51D8EA635555DDDD } : VReg) := by
  native_decide

theorem adv_simd_sha256_exec :
    let xr := ashWords 0x6A09E667 0xBB67AE85 0x3C6EF372 0xA54FF53A
    let yr := ashWords 0x510E527F 0x9B05688C 0x1F83D9AB 0x5BE0CD19
    let w := ashWords 0x428A2F98 0x71374491 0xB5C0FBCF 0xE9B5DBA5
    let s0 : State := { pc := 0x2000, fp := ashFp [(4, xr), (2, yr), (3, w)] }
    let rH := ashRun s0 (ashSha256Hash false (x 4) (x 2) (x 3))
    let rH2 := ashRun s0 (ashSha256Hash true (x 4) (x 2) (x 3))
    let d := ashWords 0x00000001 0x00000002 0x00000003 0x00000004
    let n := ashWords 0x00000010 0x00000011 0x00000012 0x00000013
    let sU0 : State := { pc := 0x2000, fp := ashFp [(4, d), (2, n)] }
    let rU0 := ashRun sU0 (ashSha256Su0 (x 4) (x 2))
    let dm := ashWords 0x11111111 0x22222222 0x33333333 0x44444444
    let nm := ashWords 0x55555555 0x66666666 0x77777777 0x88888888
    let mm := ashWords 0x99999999 0xAAAAAAAA 0xBBBBBBBB 0xCCCCCCCC
    let sU1 : State :=
      { pc := 0x2000, fp := ashFp [(4, dm), (2, nm), (3, mm)] }
    let rU1 := ashRun sU1 (ashSha256Su1 (x 4) (x 2) (x 3))
    rH.pc = 0x2004 ∧
    rH.fp.getV (x 4) =
      ({ lo := 0xF3DD6C3F0A24B1AA, hi := 0xFC08884D7AD96290 } : VReg) ∧
    rH2.fp.getV (x 4) =
      ({ lo := 0x7DEAA091EDE75284, hi := 0xD7D8FE10A49488BF } : VReg) ∧
    rU0.fp.getV (x 4) =
      ({ lo := 0x0600C00204008001, hi := 0x2004000608010003 } : VReg) ∧
    rU1.fp.getV (x 4) =
      ({ lo := 0x9966666521FBBBBB, hi := 0xDDB603E3665E45E7 } : VReg) := by
  native_decide

def ashSystemState (sm : Bool) (cpacr : UInt64) (fa64 : Bool) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := if fa64 then smcrFa64Bit else 0,
             smcrEl2 := if fa64 then smcrFa64Bit else 0,
             smcrEl3 := if fa64 then smcrFa64Bit else 0 } }

theorem adv_simd_sha_access_checks :
    let instr := ashSha1Round .sha1c (x 4) (x 2) (x 3)
    let instr2 := ashSha256Hash false (x 4) (x 2) (x 3)
    miscNeedsFa64 (.smeZtOp (.vSha1Round .sha1c (x 4) (x 2) (x 3))) = true ∧
    instrNeedsFa64 instr = true ∧
    instrNeedsFa64 instr2 = true ∧
    accessTrapOfInstr? (ashSystemState false 0x03330000 false) instr = none ∧
    accessTrapOfInstr? (ashSystemState false 0 false) instr =
      some { kind := .fpAccess, target := .el1 } ∧
    accessTrapOfInstr? (ashSystemState true 0x03330000 false) instr2 =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfInstr? (ashSystemState true 0x03330000 true) instr2 = none := by
  native_decide
