-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.Step

namespace Arm64

inductive RunResult where
  | halted (code : Int)
  | fault (reason : String)
  | svc (nr : UInt64) (args : Array UInt64) (s : State)
  | outOfFuel

/-- Run without servicing system calls; useful for pure model tests. -/
def run? (s : State) (fuel : Nat := 100000) : RunResult :=
  match fuel with
  | 0 => .outOfFuel
  | n + 1 =>
    match step s with
    | .running s' => run? s' n
    | .halted c => .halted c
    | .fault r => .fault r
    | .eret _ => .fault "ERET requires the system-state executor"
    | .eretPac _ _ => .fault "ERETAA/ERETAB require the system-state executor"
    | .pacFail _ _ => .fault "PACFail requires the system-state executor"
    | .sysRead _ _ _ => .fault "MRS requires the system-state executor"
    | .sysWrite _ _ _ => .fault "MSR requires the system-state executor"
    | .sysRead128 _ _ _ => .fault "MRRS requires the system-state executor"
    | .sysWrite128 _ _ _ => .fault "MSRR requires the system-state executor"
    | .hvc _ _ => .fault "HVC requires the system-state executor"
    | .smc _ _ => .fault "SMC requires the system-state executor"
    | .tlbi _ _ _ _ => .fault "TLBI requires the system-state executor"
    | .tlbiOp _ _ _ _ => .fault "TLBI requires the system-state executor"
    | .tlbip _ _ _ _ _ => .fault "TLBIP requires the system-state executor"
    | .tlbipOp _ _ _ _ _ => .fault "TLBIP requires the system-state executor"
    | .dcZva s' rt => run? (dcZvaState s' rt) n
    | .dcSetWay s' _ _ => run? s' n
    | .atOp _ _ _ => .fault "AT requires the system-state executor"
    | .wait s' _ _ => run? s' n
    | .gcs _ _ => .fault "GCS requires the system-state executor"
    | .rcw _ _ _ _ _ _ _ _ _ _ =>
        .fault "RCW requires the system-state executor"
    | .svc s' _ =>
        let nr := s'.getReg (x 8)
        match nr with
        | 93 => .halted (s'.getReg (x 0)).toNat
        | 94 => .halted (s'.getReg (x 0)).toNat
        | 231 => .halted (s'.getReg (x 0)).toNat
        | _ =>
            .svc nr #[s'.getReg (x 0), s'.getReg (x 1), s'.getReg (x 2),
                      s'.getReg (x 3), s'.getReg (x 4), s'.getReg (x 5)] s'

end Arm64
