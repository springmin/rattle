-- SPDX-License-Identifier: Apache-2.0
namespace Arm64User.Linux

abbrev SigSet := UInt64

def sigBit (signo : Nat) : SigSet :=
  if signo == 0 || signo >= 64 then 0
  else (1 : UInt64) <<< UInt64.ofNat signo

abbrev sigHup : Nat := 1
abbrev sigInt : Nat := 2
abbrev sigIll : Nat := 4
abbrev sigKill : Nat := 9
abbrev sigSegv : Nat := 11
abbrev sigTerm : Nat := 15
abbrev sigUsr1 : Nat := 10
abbrev sigUsr2 : Nat := 12
abbrev sigAlrm : Nat := 14
abbrev sigChld : Nat := 17
abbrev sigVtalrm : Nat := 26
abbrev sigProf : Nat := 27
abbrev sigStop : Nat := 19

/-- siginfo si_code values for user-generated signals (int32 values). -/
abbrev siUserCode : Int32 := 0
abbrev siTkillCode : Int32 := -6
abbrev siQueueCode : Int32 := -1
abbrev siIllIllopc : Int32 := 1
abbrev siSegvMapErr : Int32 := 1
abbrev siSegvAccErr : Int32 := 2

/-- Linux AArch64 siginfo_t layout (128 bytes) and SIGCHLD si_code. -/
abbrev siginfoSize : Nat := 128
abbrev siginfoSignoOffset : Nat := 0
abbrev siginfoErrnoOffset : Nat := 4
abbrev siginfoCodeOffset : Nat := 8
abbrev siginfoPidOffset : Nat := 16
abbrev siginfoUidOffset : Nat := 20
abbrev siginfoStatusOffset : Nat := 24
abbrev siginfoUtimeOffset : Nat := 32
abbrev siginfoStimeOffset : Nat := 40
abbrev cldExited : UInt32 := 1

/-- AArch64 ESR values populated into the signal frame `esr_context`. -/
abbrev esrUnknownInsn : UInt64 := 0x02000000
abbrev esrDataAbortLowerEl : UInt64 := 0x92000000
abbrev esrDataAbortTranslationL0 : UInt64 := 0x04
abbrev esrDataAbortPermissionL3 : UInt64 := 0x0F

def esrDataAbort (isWrite unmapped : Bool) : UInt64 :=
  esrDataAbortLowerEl |||
  (if isWrite then (0x40 : UInt64) else 0) |||
  (if unmapped then esrDataAbortTranslationL0 else esrDataAbortPermissionL3)

/-- Linux real-time signal range (AArch64 asm-generic numbering). -/
abbrev sigRtMin : Nat := 32
abbrev sigRtMax : Nat := 63

def isRealtimeSigno (signo : Nat) : Bool :=
  signo >= sigRtMin && signo <= sigRtMax

/-- A queued real-time signal entry with its siginfo metadata. -/
structure QueuedSignal where
  signo : Nat
  code : Int32 := 0
  value : UInt64 := 0
  payload : List UInt8 := []
deriving DecidableEq, Repr, Inhabited

structure SignalQueue where
  entries : List QueuedSignal := []
deriving DecidableEq, Repr, Inhabited

def SignalQueue.raise (q : SignalQueue) (e : QueuedSignal) : SignalQueue :=
  { q with entries := q.entries ++ [e] }

/-- Pop the oldest queued instance of `signo` (FIFO per signal number). -/
def SignalQueue.pop (q : SignalQueue) (signo : Nat) :
    Option QueuedSignal × SignalQueue :=
  let rec go (acc : List QueuedSignal) : List QueuedSignal →
      Option QueuedSignal × List QueuedSignal
    | [] => (none, q.entries)
    | e :: rest =>
        if e.signo == signo then (some e, acc.reverse ++ rest)
        else go (e :: acc) rest
  let (item?, entries') := go [] q.entries
  (item?, { entries := entries' })

/-- AArch64 Linux task signal state: pending and blocked signal sets. -/
structure SignalState where
  pending : SigSet := 0
  blocked : SigSet := 0
  queue : SignalQueue := {}
deriving DecidableEq, Repr, Inhabited

def SignalState.raise (s : SignalState) (signo : Nat) : SignalState :=
  { s with pending := s.pending ||| sigBit signo }

def SignalState.block (s : SignalState) (signo : Nat) : SignalState :=
  if signo == sigKill || signo == sigStop then s
  else { s with blocked := s.blocked ||| sigBit signo }

def SignalState.unblock (s : SignalState) (signo : Nat) : SignalState :=
  { s with blocked := s.blocked &&& ~~~(sigBit signo) }

def SignalState.deliverableSet (s : SignalState) : SigSet :=
  s.pending &&& ~~~s.blocked

private def findSignal (fuel : Nat) (x : SigSet) : Option Nat :=
  match fuel with
  | 0 => none
  | n + 1 =>
      let signo := 64 - n
      if (x &&& sigBit signo) != 0 then some signo
      else findSignal n x

/-- Pick the lowest-numbered deliverable signal, Linux's usual priority. -/
def SignalState.nextDeliverable? (s : SignalState) : Option Nat :=
  let due := s.deliverableSet
  if (due &&& sigBit sigKill) != 0 then some sigKill
  else if (due &&& sigBit sigStop) != 0 then some sigStop
  else findSignal 63 due

/-- Raise a signal with siginfo metadata: real-time signals append to a
    per-signal FIFO, standard signals replace the pending metadata entry. -/
def SignalState.raiseEntry (s : SignalState) (entry : QueuedSignal) : SignalState :=
  let s1 := s.raise entry.signo
  if isRealtimeSigno entry.signo then
    { s1 with queue := s.queue.raise entry }
  else
    { s1 with queue :=
      { entries := entry :: s.queue.entries.filter (fun e => e.signo != entry.signo) } }

/-- Raise `signo` with a raw 128-byte siginfo payload. -/
def SignalState.raiseQueued (s : SignalState) (signo : Nat) (payload : List UInt8) :
    SignalState :=
  s.raiseEntry { signo := signo, payload := payload }

/-- Raise `signo` with `si_code` metadata (e.g. SI_TKILL for thread-directed
    signals) and no full user payload copy. -/
def SignalState.raiseInfo (s : SignalState) (signo : Nat) (code : Int32)
    (value : UInt64 := 0) : SignalState :=
  s.raiseEntry { signo := signo, code := code, value := value }

/-- Consume one pending instance of `signo`, returning its queued metadata and
    retaining the pending bit while additional real-time instances remain. -/
def SignalState.takeQueued (s : SignalState) (signo : Nat) :
    Option QueuedSignal × SignalState :=
  let (entry?, q') := s.queue.pop signo
  let more := isRealtimeSigno signo && q'.entries.any (fun e => e.signo == signo)
  let pending' := if more then s.pending else s.pending &&& ~~~(sigBit signo)
  (entry?, { s with pending := pending', queue := q' })

def SignalState.takeDeliverable (s : SignalState) : Option Nat × SignalState :=
  match s.nextDeliverable? with
  | none => (none, s)
  | some signo =>
      let (_, s') := s.takeQueued signo
      (some signo, s')

theorem sigkill_cannot_be_blocked :
    (({} : SignalState).block sigKill).blocked = 0 := by decide

theorem signal_priority_kill_first :
    let s := (({} : SignalState).raise sigSegv).raise sigKill
    s.nextDeliverable? = some sigKill := by decide

theorem blocked_signal_not_delivered :
    let s := (({} : SignalState).block sigInt).raise sigInt
    s.nextDeliverable? = none := by decide

theorem take_signal_clears_pending :
    let s := ({} : SignalState).raise sigChld
    let (sig, s') := s.takeDeliverable
    sig = some sigChld ∧ s'.pending = 0 := by decide

/-- Process-directed (thread-group) pending signals shared by every thread. -/
structure ThreadGroupSignalState where
  pending : SigSet := 0
deriving DecidableEq, Repr, Inhabited

def ThreadGroupSignalState.raise (g : ThreadGroupSignalState) (signo : Nat) :
    ThreadGroupSignalState :=
  { g with pending := g.pending ||| sigBit signo }

/-- Take the next process-directed signal deliverable to a thread blocking `blocked`. -/
def ThreadGroupSignalState.takeFor (g : ThreadGroupSignalState) (blocked : SigSet) :
    Option Nat × ThreadGroupSignalState :=
  let probe : SignalState := { pending := g.pending, blocked := blocked }
  match probe.nextDeliverable? with
  | none => (none, g)
  | some signo =>
      (some signo, { g with pending := g.pending &&& ~~~(sigBit signo) })

theorem group_blocked_signal_remains_pending :
    let g := ({} : ThreadGroupSignalState).raise sigInt
    let (sig, g') := g.takeFor (sigBit sigInt)
    sig = none ∧ g'.pending = sigBit sigInt := by decide

theorem group_signal_routed_to_unblocked_thread :
    let g := ({} : ThreadGroupSignalState).raise sigUsr1
    let (sig, g') := g.takeFor 0
    sig = some sigUsr1 ∧ g'.pending = 0 := by decide

theorem group_signal_priority_matches_thread :
    let g := ({} : ThreadGroupSignalState).raise sigUsr2
    let (g2) := g.raise sigUsr1
    let (sig, g') := g2.takeFor 0
    sig = some sigUsr1 ∧ g'.pending = sigBit sigUsr2 := by decide

theorem si_tkill_code_is_minus_six : siTkillCode = -6 := by decide

theorem si_user_code_is_zero : siUserCode = 0 := by decide

theorem si_queue_code_is_minus_one : siQueueCode = -1 := by decide

theorem esr_unknown_insn_value : esrUnknownInsn = 0x02000000 := by decide

theorem esr_data_abort_read_map :
    esrDataAbort false true = 0x92000004 := by decide

theorem esr_data_abort_write_perm :
    esrDataAbort true false = 0x9200004F := by decide

theorem rt_queue_fifo :
    let q := ({ entries := [] } : SignalQueue).raise
        { signo := sigRtMin, code := siQueueCode, value := 1 } |>.raise
        { signo := sigRtMin, code := siQueueCode, value := 2 }
    let (a, q1) := q.pop sigRtMin
    let (b, q2) := q1.pop sigRtMin
    let (c, q3) := q2.pop sigRtMin
    a.map (fun e => e.value) = some 1 ∧
    b.map (fun e => e.value) = some 2 ∧
    c = none ∧ q3.entries = [] := by
  decide

theorem rt_queue_distinct_signal_numbers :
    let q := ({ entries := [] } : SignalQueue).raise
        { signo := 32, value := 10 } |>.raise { signo := 33, value := 20 }
    let (a, q1) := q.pop 33
    let (b, q2) := q1.pop 32
    a.map (fun e => e.value) = some 20 ∧
    b.map (fun e => e.value) = some 10 ∧ q2.entries = [] := by
  decide

end Arm64User.Linux
