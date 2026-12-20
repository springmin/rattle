-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.MmuStep
import Arm64User.Machine.Process

open Arm64
open Arm64User.Linux

namespace Arm64User.Machine

structure Scheduler where
  table : ProcessTable := {}
  ready : List UInt64 := []
  current : Option UInt64 := none
  blocked : List UInt64 := []
  quantumLeft : Nat := 2
deriving Inhabited

def Scheduler.enqueue (s : Scheduler) (pid : UInt64) : Scheduler :=
  { s with ready := s.ready ++ [pid] }

def Scheduler.spawn (s : Scheduler) (p : Process := {}) : Scheduler × UInt64 :=
  let (t', pid) := s.table.spawn p
  ({ s with table := t' }.enqueue pid, pid)

def Scheduler.pickNext (s : Scheduler) : Scheduler :=
  let next :=
    match s.current, s.ready with
    | none, [] => s
    | none, p :: ps => { s with current := some p, ready := ps }
    | some _p, [] => s
    | some p, q :: qs => { s with current := some q, ready := qs ++ [p] }
  { next with quantumLeft := 2 }

def Scheduler.tick (s : Scheduler) : Scheduler :=
  if s.quantumLeft == 0 then s.pickNext
  else { s with quantumLeft := s.quantumLeft - 1 }

def Scheduler.quantumTick (s : Scheduler) : Scheduler := s.tick

def Scheduler.replaceProcess (s : Scheduler) (pid : UInt64) (p : Process) : Scheduler :=
  let entries' := s.table.entries.map (fun e => if e.1 == pid then (e.1, p) else e)
  let table' : ProcessTable := { s.table with entries := entries' }
  { s with table := table' }

/-- Execute one instruction of the current scheduled process and account one quantum tick.
    When the previous quantum is exhausted, rotate to the next runnable process first. -/
def Scheduler.stepCurrent (s : Scheduler) : Scheduler × Option SystemOutcome :=
  let s0 := if s.quantumLeft == 0 then s.pickNext else s
  match s0.current with
  | none => (s0.pickNext, none)
  | some pid =>
      match s0.table.find? pid with
      | none => (s0.pickNext, none)
      | some p =>
          let out := stepSystemMmu p.machine
          match out with
          | .running m' =>
              let s' := s0.replaceProcess pid { p with machine := m' }
              (s'.tick, some out)
          | .halted c =>
              let c' : UInt64 := if c < 0 then 0 else c.toNat.toUInt64
              let s' := s0.replaceProcess pid { p with exitCode := some c' }
              (s'.pickNext, some out)
          | _ => (s0.pickNext, some out)


/-- Remove a process from the runnable/current state and mark it blocked on futex. -/
def Scheduler.blockPid (s : Scheduler) (pid : UInt64) : Scheduler :=
  let ready' := s.ready.filter (fun p => p != pid)
  let current' := if s.current == some pid then none else s.current
  let blocked' := if s.blocked.contains pid then s.blocked else s.blocked ++ [pid]
  let s0 := { s with ready := ready', current := current', blocked := blocked' }
  if s0.current.isNone then s0.pickNext else s0

/-- Block the process/thread identified by `tid` (used by futex wait). -/
def Scheduler.blockTid (s : Scheduler) (tid : UInt64) : Scheduler :=
  match s.table.findThread? tid with
  | none => s
  | some (pid, _) => s.blockPid pid

/-- Re-enqueue a blocked process after futex wake. -/
def Scheduler.unblockPid (s : Scheduler) (pid : UInt64) : Scheduler :=
  let blocked' := s.blocked.filter (fun p => p != pid)
  let already := s.current == some pid || s.ready.contains pid
  let ready' := if already then s.ready else s.ready ++ [pid]
  { s with blocked := blocked', ready := ready' }

def Scheduler.unblockTid (s : Scheduler) (tid : UInt64) : Scheduler :=
  match s.table.findThread? tid with
  | none => s
  | some (pid, _) => s.unblockPid pid

/-- Execute a futex WAIT for the currently scheduled process. On success the process
is removed from the ready queue and placed in the blocked list, then the scheduler
picks the next runnable process. -/
def Scheduler.futexWaitCurrent (s : Scheduler) (addr expected bitset : UInt64) :
    Scheduler × UInt64 :=
  match s.current with
  | none => (s, errnoValue esrch)
  | some pid =>
      match s.table.find? pid with
      | none => (s, errnoValue esrch)
      | some p =>
          let (t', r) := s.table.futexWait pid p.tid addr expected bitset
          if r == 0 then
            let s' := s.blockTid p.tid
            ({ s' with table := t' }, r)
          else (s, r)

/-- Execute futex WAKE and re-enqueue all woken threads' processes. -/
def Scheduler.futexWakeCurrent (s : Scheduler) (addr bitset limit : UInt64) :
    Scheduler × UInt64 :=
  let (t', woken) := s.table.futexWakeWaiters addr bitset limit
  let s0 := { s with table := t' }
  let s1 := woken.foldl (fun acc w => acc.unblockTid w.tid) s0
  (s1, woken.length.toUInt64)

end Arm64User.Machine
