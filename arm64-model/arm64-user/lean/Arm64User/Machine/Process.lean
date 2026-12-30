-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64User.Linux.Abi
import Arm64User.Linux.Syscall
import Arm64User.Linux.Signal
import Arm64User.Linux.Vdso
import Arm64User.Linux.Elf
import Arm64User.Linux.Script
import Arm64User.Machine.Fd

namespace Arm64User.Machine

open Arm64
open Arm64User.Linux

/-- A thread in the initial Linux thread-group model. -/
structure Thread where
  tid : UInt64 := 0
  pc : UInt64 := 0
  sp : UInt64 := 0
  tls : UInt64 := 0
  clearChildTid : Option UInt64 := none
  signals : SignalState := {}
deriving DecidableEq, Repr, Inhabited

/-- A Linux signal action stored for each signal number. -/
structure SignalAction where
  handler : UInt64 := 0
  flags : UInt64 := 0
  restorer : UInt64 := 0
  mask : SigSet := 0
deriving DecidableEq, Repr, Inhabited

/-- Alternate signal stack metadata (Linux stack_t model). -/
structure SigAltStack where
  sp : UInt64 := 0
  size : UInt64 := 0
  flags : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A waiter blocked on a futex word. -/
structure FutexWaiter where
  tid : UInt64 := 0
  addr : UInt64 := 0
  bitset : UInt64 := 0xFFFFFFFF
deriving DecidableEq, Repr, Inhabited

/-- A key-management record (serial, type, description, payload, keyring, revoked). -/
structure KeyRecord where
  id : UInt64 := 0
  keyType : String := ""
  description : String := ""
  payload : List UInt8 := []
  keyring : UInt64 := 0
  revoked : Bool := false
deriving Inhabited

structure MsgQueue where
  id : UInt64 := 0
  key : UInt64 := 0
  mode : UInt64 := 0
  qbytes : UInt64 := msgQueueBytes
  messages : List (UInt64 × List UInt8) := []
deriving Inhabited

structure SemSet where
  id : UInt64 := 0
  key : UInt64 := 0
  mode : UInt64 := 0
  values : List UInt64 := []
deriving Inhabited

structure ShmSeg where
  id : UInt64 := 0
  key : UInt64 := 0
  size : UInt64 := 0
  mode : UInt64 := 0
deriving Inhabited

structure MqMessage where
  prio : UInt64 := 0
  payload : List UInt8 := []
deriving Inhabited

structure MqQueue where
  id : UInt64 := 0
  name : String := ""
  flags : UInt64 := 0
  maxmsg : UInt64 := mqDefaultMaxmsg
  msgsize : UInt64 := mqDefaultMsgsize
  messages : List MqMessage := []
deriving Inhabited

structure BpfMapState where
  id : UInt64 := 0
  mapType : UInt64 := 0
  keySize : UInt64 := 0
  valueSize : UInt64 := 0
  maxEntries : UInt64 := 0
  frozen : Bool := false
  entries : List (UInt64 × UInt64) := []
deriving Inhabited

structure BpfProgState where
  id : UInt64 := 0
  progType : UInt64 := 0
  insnCount : UInt64 := 0
deriving Inhabited

structure PerfEventState where
  id : UInt64 := 0
  attrType : UInt64 := 0
  attrSize : UInt64 := 0
  config : UInt64 := 0
  pid : UInt64 := 0
  cpu : UInt64 := 0
  flags : UInt64 := 0
deriving Inhabited

/-- A blocked wait4 waiter (parent pid, child filter, status/rusage user buffers). -/
structure AioEvent where
  data : UInt64 := 0
  obj : UInt64 := 0
  res : UInt64 := 0
  res2 : UInt64 := 0
deriving Inhabited

structure AioContext where
  maxEvents : UInt64 := 0
  events : List AioEvent := []
deriving Inhabited

structure Wait4Waiter where
  pid : UInt64 := 0
  callerPgid : UInt64 := 0
  filterPid : UInt64 := 0
  statusAddr : UInt64 := 0
  options : UInt64 := 0
  rusage : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A blocked waitid waiter (parent pid, idtype/selector and user buffers). -/
structure WaitidWaiter where
  pid : UInt64 := 0
  idtype : UInt64 := 0
  selectId : UInt64 := 0
  infop : UInt64 := 0
  options : UInt64 := 0
  rusage : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- One modeled POSIX interval timer (ITIMER_REAL/VIRTUAL/PROF). -/
structure ItimerState where
  intervalNs : UInt64 := 0
  nextExpiry : Option UInt64 := none
deriving DecidableEq, Repr, Inhabited

abbrev ItimerTable := List (UInt64 × ItimerState)

def defaultItimers : ItimerTable :=
  [(itimerReal, {}), (itimerVirtual, {}), (itimerProf, {})]

/-- A single AArch64 Linux user process managed by the initial `UserMachine` model. -/
structure Process where
  machine : MachineState := {}
  brkBase : UInt64 := 0x10000000
  brkCurrent : UInt64 := 0x10000000
  mmapNext : UInt64 := 0x20000000
  exitCode : Option UInt64 := none
  signals : SignalState := {}
  vdso : VdsoState := {}
  handlers : List (Nat × SignalAction) := []
  altStack : SigAltStack := {}
  pid : UInt64 := 1
  tid : UInt64 := 1
  clearTid : Option UInt64 := none
  robustListHead : UInt64 := 0
  robustListLen : UInt64 := 0
  rseqArea : UInt64 := 0
  rseqLen : UInt64 := 0
  rseqSig : UInt64 := 0
  membarrierRegs : UInt64 := 0
  cwd : String := ""
  rlimits : List (UInt64 × Rlimit) := defaultRlimits
  itimers : ItimerTable := defaultItimers
  posixTimers : List (UInt64 × PosixTimerState) := []
  nextPosixTimerId : UInt64 := 1
  umask : UInt64 := umaskDefault
  uid : UInt64 := 0
  euid : UInt64 := 0
  suid : UInt64 := 0
  fsuid : UInt64 := 0
  cpuAffinity : UInt64 := affinityActiveMask
  nice : Int := 0
  schedPolicy : UInt64 := schedOther
  schedPriority : UInt64 := 0
  pdeathsig : UInt64 := 0
  dumpable : UInt64 := prctlDefaultDumpable
  noNewPrivs : UInt64 := 0
  landlockDomains : UInt64 := 0
  comm : List UInt8 := taskCommEncoding prctlDefaultComm
  gid : UInt64 := 0
  egid : UInt64 := 0
  sgid : UInt64 := 0
  fsgid : UInt64 := 0
  groups : List UInt64 := []
  fds : FdTable := defaultFdTable
  fileMappings : List FileMapping := []
  vmId : UInt64 := 0
  threads : List Thread := []
  parentPid : UInt64 := 0
  pgid : UInt64 := 0
  sid : UInt64 := 0
  mainExited : Bool := false
  mainExitCode : UInt64 := 0
  lsmAttrSet : UInt64 := 0
  lsmCtxId : UInt64 := 0
  lsmCtxLen : UInt64 := 0
  memReleased : Bool := false
  mempolicyStart : UInt64 := 0
  mempolicyLen : UInt64 := 0
  mempolicyHomeNode : UInt64 := 0
  mempolicyMode : UInt64 := 0
  mempolicyNodes : UInt64 := 0
  mbindStart : UInt64 := 0
  mbindLen : UInt64 := 0
  mbindMode : UInt64 := 0
  mbindNodes : UInt64 := 0
  mbindFlags : UInt64 := 0
  ioPriority : UInt64 := ioprioDefault
  capEffective : UInt64 := capabilityFullMask
  capPermitted : UInt64 := capabilityFullMask
  capInheritable : UInt64 := 0
  personality : UInt64 := 0
  nsMask : UInt64 := 0
  pkeyMask : UInt64 := 0
  seccompMode : UInt64 := 0
  seccompFlags : UInt64 := 0
  migrateOldMask : UInt64 := 0
  migrateNewMask : UInt64 := 0
  migrateMaxNode : UInt64 := 0
  chrootPath : String := ""
  ptraceTracer : UInt64 := 0
deriving Inhabited

/-- Current per-process file-descriptor limit from RLIMIT_NOFILE. -/
def Process.fdLimit (p : Process) : Nat :=
  (rlimitGet p.rlimits rlimitNofile).cur.toNat

/-- Linux wait status for a normally-exited process. -/
def waitStatusOfExit (code : UInt64) : UInt64 :=
  (code &&& 0xFF) <<< 8

/-- Write a 16-byte Linux rlimit64 structure at `addr`. -/
def rlimitWrite (mem : Memory) (addr : UInt64) (lim : Rlimit) : Memory :=
  (mem.write64 addr lim.cur).write64 (addr + 8) lim.max

/-- Clear a 128-byte Linux siginfo_t in memory. -/
def clearSiginfo (mem : Memory) (addr : UInt64) : Memory :=
  (List.range (siginfoSize / 8)).foldl
    (fun m i => m.write64 (addr + UInt64.ofNat (i * 8)) 0) mem

/-- Read 128 raw bytes of a user siginfo_t buffer. -/
def readSiginfoBytes (mem : Memory) (addr : UInt64) : List UInt8 :=
  (List.range siginfoSize).map (fun i => mem.read8 (addr + UInt64.ofNat i))

/-- Write a SIGCHLD/CLD_EXITED siginfo_t for a reaped child. -/
def writeChildExitSiginfo (mem : Memory) (addr childPid code : UInt64) : Memory :=
  let m := clearSiginfo mem addr
  let m := m.write32 (addr + UInt64.ofNat siginfoSignoOffset) (UInt32.ofNat sigChld)
  let m := m.write32 (addr + UInt64.ofNat siginfoErrnoOffset) 0
  let m := m.write32 (addr + UInt64.ofNat siginfoCodeOffset) cldExited
  let m := m.write32 (addr + UInt64.ofNat siginfoPidOffset) childPid.toUInt32
  let m := m.write32 (addr + UInt64.ofNat siginfoUidOffset) 0
  m.write32 (addr + UInt64.ofNat siginfoStatusOffset) code.toUInt32

/-- Exit the calling thread; the process becomes a zombie only when no live
    threads remain in its thread group. -/
def Process.exitThread (p : Process) (tid code : UInt64) : Process :=
  if tid == p.tid then
    let mem :=
      match p.clearTid with
      | some addr => p.machine.cpu.mem.write32 addr 0
      | none => p.machine.cpu.mem
    let p1 := { p with clearTid := none, machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
    if p1.threads.isEmpty then
      { p1 with exitCode := some code, fds := [] }
    else
      { p1 with mainExited := true, mainExitCode := code }
  else
    match p.threads.find? (fun th => th.tid == tid) with
    | none => p
    | some th =>
        let mem :=
          match th.clearChildTid with
          | some addr => p.machine.cpu.mem.write32 addr 0
          | none => p.machine.cpu.mem
        let ths := p.threads.filter (fun t => t.tid != tid)
        let p1 := { p with threads := ths, machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
        if p1.mainExited && ths.isEmpty then
          { p1 with exitCode := some p1.mainExitCode, fds := [] }
        else p1

/-- `exit_group`: terminate every thread in the process thread group. -/
def Process.exitGroup (p : Process) (code : UInt64) : Process :=
  { p with exitCode := some code, threads := [], mainExited := true,
           mainExitCode := code, fds := [] }

/-- AArch64 Linux signal frame state saved on stack delivery. -/
structure SignalFrame where
  signo : Nat
  savedPc : UInt64
  savedSp : UInt64
  savedBlocked : SigSet
deriving DecidableEq, Repr, Inhabited

def Process.deliverNextSignal (p : Process) : Option (SignalFrame × Process) :=
  match p.signals.takeDeliverable with
  | (none, _) => none
  | (some signo, sigs') =>
      let frame : SignalFrame :=
        { signo := signo, savedPc := p.machine.cpu.pc, savedSp := p.machine.cpu.sp,
          savedBlocked := p.signals.blocked }
      let p' := { p with signals := { sigs' with blocked := sigs'.blocked ||| sigBit signo } }
      some (frame, p')

def Process.restoreSignalFrame (p : Process) (frame : SignalFrame) : Process :=
  { p with
      machine := { p.machine with cpu := { p.machine.cpu with
        pc := frame.savedPc, sp := frame.savedSp } }
      signals := { p.signals with blocked := frame.savedBlocked } }

def SignalFrame.memorySize : Nat := 32

def SignalFrame.writeToMemory (frame : SignalFrame) (mem : Memory) (addr : UInt64) : Memory :=
  let mem := mem.write64 addr (UInt64.ofNat frame.signo)
  let mem := mem.write64 (addr + 8) frame.savedPc
  let mem := mem.write64 (addr + 16) frame.savedSp
  mem.write64 (addr + 24) frame.savedBlocked

def SignalFrame.readFromMemory (mem : Memory) (addr : UInt64) : SignalFrame :=
  { signo := (mem.read64 addr).toNat,
    savedPc := mem.read64 (addr + 8),
    savedSp := mem.read64 (addr + 16),
    savedBlocked := mem.read64 (addr + 24) }

private def writeCStringBytes (mem : Memory) (addr : UInt64) : List UInt8 → Memory
  | [] => mem
  | b :: bs => writeCStringBytes (mem.write8 addr b) (addr + 1) bs

private def writeStrings (mem : Memory) (cursor : UInt64) :
    List String → Memory × UInt64 × List UInt64
  | [] => (mem, cursor, [])
  | s :: ss =>
      let bytes := s.toUTF8.toList
      let len := bytes.length + 1
      let addr := cursor - UInt64.ofNat len
      let mem1 := writeCStringBytes mem addr bytes
      let mem1 := mem1.write8 (addr + UInt64.ofNat bytes.length) 0
      let (mem2, cursor2, addrs) := writeStrings mem1 addr ss
      (mem2, cursor2, addr :: addrs)

/-- Set up a minimal Linux initial stack with argv/envp strings and pointer arrays. -/
def setupUserStack (mem : Memory) (argv envp : List String) (sp : UInt64) :
    Memory × UInt64 :=
  let (mem1, cursor1, argvAddrs) := writeStrings mem sp argv
  let (mem2, cursor2, envpAddrs) := writeStrings mem1 cursor1 envp
  -- Align the initial SP down to 16 bytes while keeping argc/argv/envp
  -- contiguous. The pointer arrays are pushed high-to-low, so pass the
  -- reversed desired low-to-high order.
  let aligned := cursor2 &&& ~~~(0xF : UInt64)
  let totalWords := argvAddrs.length + 1 + envpAddrs.length + 1
  let base := if totalWords % 2 == 0 then aligned - 8 else aligned
  let rec pushList (m : Memory) (a : UInt64) : List UInt64 → Memory × UInt64
    | [] => (m, a)
    | x :: xs =>
        let a' := a - 8
        let m' := m.write64 a' x
        pushList m' a' xs
  let (mem3, ptr1) := pushList mem2 base (envpAddrs ++ [0]).reverse
  let (mem4, ptr2) := pushList mem3 ptr1 (argvAddrs ++ [0]).reverse
  let spFinal := ptr2 - 8
  let mem5 := mem4.write64 spFinal (UInt64.ofNat argv.length)
  (mem5, spFinal)

private def matchesBytes (mem : Memory) (a : UInt64) : List UInt8 → Bool
  | [] => mem.read8 a == 0
  | b :: bs => (mem.read8 a == b) && matchesBytes mem (a + 1) bs

private def scanString (mem : Memory) (sp : UInt64) (bytes : List UInt8) :
    Nat → Nat → Option UInt64
  | 0, _ => none
  | fuel + 1, off =>
      let cur := sp + UInt64.ofNat off
      if matchesBytes mem cur bytes then some cur else scanString mem sp bytes fuel (off + 1)

def addressOfString (mem : Memory) (sp : UInt64) (target : String) : Option UInt64 :=
  scanString mem sp target.toUTF8.toList 4096 0

/-- Replace the process image with a freshly loaded ELF image and initial stack. -/
def Process.execve (p : Process) (image : Arm64User.Elf.Image)
    (argv envp : List String) : Process :=
  let (mem, sp) := setupUserStack image.mem argv envp image.sp
  let vdso := ({ p.vdso with base := 0x7FFF_0000, valid := true } : VdsoState)
  let mem := vdso.writePage mem
  { p with
      machine := { p.machine with
        cpu := { ({} : State) with pc := image.entry, sp := sp, mem := mem },
        sys := { p.machine.sys with currentEl := .el0, pstate := { el := .el0 } } },
      vdso := vdso,
      brkBase := 0x10000000,
      brkCurrent := 0x10000000,
      mmapNext := 0x20000000,
      tid := p.pid,
      vmId := 0,
      threads := [],
      handlers := p.handlers.filter (fun e => e.2.handler == sigIgn),
      fds := p.fds.filter (fun e => !e.2.cloexec),
      altStack := {},
      membarrierRegs := 0,
      mainExited := false,
      mainExitCode := 0,
      exitCode := none }

def Process.installSigaction (p : Process) (signo : Nat) (action : SignalAction) : Process :=
  { p with handlers := (signo, action) :: p.handlers.filter (fun e => e.1 != signo) }

def Process.sigactionFor (p : Process) (signo : Nat) : SignalAction :=
  match p.handlers.find? (fun e => e.1 == signo) with
  | some e => e.2
  | none => {}

def Process.registerSignalHandler (p : Process) (signo : Nat)
    (handler : UInt64) : Process :=
  p.installSigaction signo { handler := handler }

def Process.handlerFor (p : Process) (signo : Nat) : Option UInt64 :=
  (p.handlers.find? (fun e => e.1 == signo)).map (fun e => e.2.handler)

/-- Deliver the next signal by writing a frame on the user/alternate stack and jumping to its handler. -/
def Process.deliverSignalToHandlerWithSavedMask (p : Process) (savedBlocked : SigSet) :
    Option (SignalFrame × Process) :=
  match p.signals.takeDeliverable with
  | (none, _) => none
  | (some signo, sigs') =>
      let action := p.sigactionFor signo
      if action.handler == sigDfl || action.handler == sigIgn then none
      else
        let oldSp := p.machine.cpu.sp
        let useAlt := (action.flags &&& saOnStack) != 0 &&
          p.altStack.size != 0 && p.altStack.flags != ssDisable
        let baseSp := if useAlt then p.altStack.sp + p.altStack.size else oldSp
        let frameAddr := (baseSp - UInt64.ofNat SignalFrame.memorySize) &&& ~~~(0xF : UInt64)
        let frame : SignalFrame :=
          { signo := signo, savedPc := p.machine.cpu.pc, savedSp := oldSp,
            savedBlocked := savedBlocked }
        let mem := frame.writeToMemory p.machine.cpu.mem frameAddr
        let cpu := { p.machine.cpu with pc := action.handler, sp := frameAddr, mem := mem }
        let p' :=
          { p with
              machine := { p.machine with cpu := cpu },
              signals := { sigs' with
                blocked := sigs'.blocked ||| sigBit signo ||| action.mask } }
        some (frame, p')

def Process.deliverSignalToHandler (p : Process) : Option (SignalFrame × Process) :=
  p.deliverSignalToHandlerWithSavedMask p.signals.blocked

/-- Return from a signal handler using the frame stored at `frameAddr`. -/
def Process.returnFromSignalHandler (p : Process) (frameAddr : UInt64) : Process :=
  let frame := SignalFrame.readFromMemory p.machine.cpu.mem frameAddr
  { p with
      machine := { p.machine with
        cpu := { p.machine.cpu with pc := frame.savedPc, sp := frame.savedSp } },
      signals := { p.signals with blocked := frame.savedBlocked } }

def Process.installVdso (p : Process) (base : UInt64) : Process :=
  { p with vdso := p.vdso.install base }

def Process.installVdsoPage (p : Process) (base : UInt64) : Process :=
  let vdso := p.vdso.install base
  let mem := vdso.writePage p.machine.cpu.mem
  { p with vdso := vdso, machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }

def Process.raiseSignal (p : Process) (signo : Nat) : Process :=
  { p with signals := p.signals.raise signo }

def Process.blockSignal (p : Process) (signo : Nat) : Process :=
  { p with signals := p.signals.block signo }

def Process.itimer? (p : Process) (which : UInt64) : ItimerState :=
  match p.itimers.find? (fun e => e.1 == which) with
  | some e => e.2
  | none => {}

def Process.setItimer (p : Process) (which : UInt64) (st : ItimerState) : Process :=
  { p with itimers := p.itimers.map (fun e =>
      if e.1 == which then (e.1, st) else e) }

def Process.setResuid (p : Process) (ruid euid suid : UInt64) : Option Process :=
  let ok (v : UInt64) : Bool :=
    p.euid == 0 || v == invalidId || v == p.uid || v == p.euid || v == p.suid
  if !ok ruid || !ok euid || !ok suid then none
  else
    let nu := if ruid == invalidId then p.uid else ruid
    let ne := if euid == invalidId then p.euid else euid
    let ns := if suid == invalidId then p.suid else suid
    let nf := if euid == invalidId then p.fsuid else ne
    some { p with uid := nu, euid := ne, suid := ns, fsuid := nf }

def Process.setResgid (p : Process) (rgid egid sgid : UInt64) : Option Process :=
  let ok (v : UInt64) : Bool :=
    p.euid == 0 || v == invalidId || v == p.gid || v == p.egid || v == p.sgid
  if !ok rgid || !ok egid || !ok sgid then none
  else
    let ng := if rgid == invalidId then p.gid else rgid
    let ne := if egid == invalidId then p.egid else egid
    let ns := if sgid == invalidId then p.sgid else sgid
    let nf := if egid == invalidId then p.fsgid else ne
    some { p with gid := ng, egid := ne, sgid := ns, fsgid := nf }

def Process.setReuid (p : Process) (ruid euid : UInt64) : Option Process :=
  let ok (v : UInt64) : Bool :=
    p.euid == 0 || v == invalidId || v == p.uid || v == p.euid || v == p.suid
  if !ok ruid || !ok euid then none
  else
    let nu := if ruid == invalidId then p.uid else ruid
    let ne := if euid == invalidId then p.euid else euid
    let ns := if ruid != invalidId || euid != invalidId then ne else p.suid
    let nf := if euid != invalidId then ne else p.fsuid
    some { p with uid := nu, euid := ne, suid := ns, fsuid := nf }

def Process.setRegid (p : Process) (rgid egid : UInt64) : Option Process :=
  let ok (v : UInt64) : Bool :=
    p.euid == 0 || v == invalidId || v == p.gid || v == p.egid || v == p.sgid
  if !ok rgid || !ok egid then none
  else
    let ng := if rgid == invalidId then p.gid else rgid
    let ne := if egid == invalidId then p.egid else egid
    let ns := if rgid != invalidId || egid != invalidId then ne else p.sgid
    let nf := if egid != invalidId then ne else p.fsgid
    some { p with gid := ng, egid := ne, sgid := ns, fsgid := nf }

def Process.setUid (p : Process) (v : UInt64) : Option Process :=
  if p.euid == 0 then
    some { p with uid := v, euid := v, suid := v, fsuid := v }
  else if v == p.uid || v == p.euid || v == p.suid then
    some { p with euid := v, fsuid := v }
  else none

def Process.setGid (p : Process) (v : UInt64) : Option Process :=
  if p.euid == 0 then
    some { p with gid := v, egid := v, sgid := v, fsgid := v }
  else if v == p.gid || v == p.egid || v == p.sgid then
    some { p with egid := v, fsgid := v }
  else none

def Process.setFsuid (p : Process) (v : UInt64) : Process :=
  let allowed := p.euid == 0 || v == p.uid || v == p.euid ||
    v == p.suid || v == p.fsuid
  if allowed then { p with fsuid := v } else p

def Process.setFsgid (p : Process) (v : UInt64) : Process :=
  let allowed := p.euid == 0 || v == p.gid || v == p.egid ||
    v == p.sgid || v == p.fsgid
  if allowed then { p with fsgid := v } else p

def itimerSignal (which : UInt64) : Nat :=
  if which == itimerReal then sigAlrm
  else if which == itimerVirtual then sigVtalrm
  else if which == itimerProf then sigProf
  else 0

private def timevalToNs (sec usec : UInt64) : Option UInt64 :=
  if usec >= microsPerSec then none
  else
    let sub := usec * 1000
    if sec > (0xFFFFFFFFFFFFFFFF - sub) / nanosPerSec then none
    else some (sec * nanosPerSec + sub)

private def writeItimerval (mem : Memory) (addr intervalNs valueNs : UInt64) : Memory :=
  let m := mem.write64 addr (intervalNs / nanosPerSec)
  let m := m.write64 (addr + 8) ((intervalNs % nanosPerSec) / 1000)
  let m := m.write64 (addr + 16) (valueNs / nanosPerSec)
  m.write64 (addr + 24) ((valueNs % nanosPerSec) / 1000)

private def itimerRemaining (st : ItimerState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

private def tickItimerState (st : ItimerState) (target : UInt64) : ItimerState × Bool :=
  match st.nextExpiry with
  | none => (st, false)
  | some d =>
      if target < d then (st, false)
      else
        if st.intervalNs == 0 then
          ({ st with nextExpiry := none }, true)
        else
          let count := (target - d) / st.intervalNs + 1
          let prod := count * st.intervalNs
          let next? : Option UInt64 :=
            if count != 0 && prod / count != st.intervalNs then none
            else
              let nd := d + prod
              if nd < d then none else some nd
          ({ st with nextExpiry := next? }, true)

private def tickItimers (target : UInt64) (pending : SigSet) :
    List (UInt64 × ItimerState) → List (UInt64 × ItimerState) × SigSet
  | [] => ([], pending)
  | (which, st) :: rest =>
      let (st', fired) := tickItimerState st target
      let (rest', pending') := tickItimers target pending rest
      let pending'' := if fired then pending' ||| sigBit (itimerSignal which) else pending'
      ((which, st') :: rest', pending'')

private def tickPosixTimerState (realBase target : UInt64) (st : PosixTimerState) :
    PosixTimerState × Bool :=
  let now := clockNowNsWith realBase st.clockId target
  match st.nextExpiry with
  | none => (st, false)
  | some d =>
      if now < d then (st, false)
      else if st.intervalNs == 0 then
        ({ st with nextExpiry := none }, true)
      else
        let count := (now - d) / st.intervalNs + 1
        let prod := count * st.intervalNs
        let next? : Option UInt64 :=
          if count != 0 && prod / count != st.intervalNs then none
          else
            let nd := d + prod
            if nd < d then none else some nd
        ({ st with nextExpiry := next?, overrun := st.overrun + (count - 1) }, true)

private def tickPosixTimers (realBase target : UInt64) (pending : SigSet) :
    List (UInt64 × PosixTimerState) → List (UInt64 × PosixTimerState) × SigSet
  | [] => ([], pending)
  | (id, st) :: rest =>
      let (st', fired) := tickPosixTimerState realBase target st
      let (rest', pending') := tickPosixTimers realBase target pending rest
      let pending'' :=
        if fired && st'.notify != sigevNone && st'.signo > 0 && st'.signo < 64 then
          pending' ||| sigBit st'.signo
        else pending'
      ((id, st') :: rest', pending'')

def pageAlignUp (n : UInt64) : UInt64 :=
  (n + 0xFFF) &&& ~~~(0xFFF : UInt64)

def Process.applyBrk (p : Process) (addr : UInt64) : Process × UInt64 :=
  if addr == 0 then
    (p, p.brkCurrent)
  else if addr < p.brkBase then
    (p, p.brkCurrent)
  else
    let p' := { p with brkCurrent := addr }
    (p', addr)

def Process.applyMmap (p : Process) (addr len prot flags fd offset : UInt64) : Process × UInt64 :=
  let _ := prot
  let _ := flags
  let _ := fd
  let _ := offset
  let size := pageAlignUp (if len == 0 then 1 else len)
  let base := if addr != 0 then addr else p.mmapNext
  let next := pageAlignUp (base + size)
  ({ p with mmapNext := next }, base)

/-- Clone a thread/process state, writing parent/child tid words when requested. -/
def Process.cloneThread (p : Process) (newTid flags childStack parentTid childTid tls : UInt64) : Process :=
  let mem := p.machine.cpu.mem
  let mem :=
    if (flags &&& cloneParentSetTid) != 0 && parentTid != 0 then
      mem.write32 parentTid newTid.toUInt32
    else mem
  let mem :=
    if (flags &&& (cloneChildSetTid ||| cloneChildClearTid)) != 0 && childTid != 0 then
      mem.write32 childTid newTid.toUInt32
    else mem
  let childSp := if childStack != 0 then childStack else p.machine.cpu.sp
  let clearTid :=
    if (flags &&& cloneChildClearTid) != 0 && childTid != 0 then some childTid else none
  let th : Thread :=
    { tid := newTid, pc := p.machine.cpu.pc, sp := childSp, tls := tls,
      clearChildTid := clearTid }
  let p' := { p with machine := { p.machine with
    cpu := { p.machine.cpu with mem := mem } } }
  if (flags &&& Arm64User.Linux.cloneThread) != 0 then
    { p' with threads := p'.threads ++ [th] }
  else p'

/-- Total byte length described by a Linux iovec array. Returns none when
    iovcnt exceeds IOV_MAX or the accumulated length overflows. -/
def iovecTotalBytes (mem : Memory) (iov : UInt64) (iovcnt : Nat) : Option UInt64 :=
  if iovcnt > iovMaxCount.toNat then none
  else
    let rec go (i : Nat) (acc : UInt64) : Option UInt64 :=
      if i >= iovcnt then some acc
      else
        let len := mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes + 8))
        if acc + len < acc then none
        else go (i + 1) (acc + len)
    go 0 0

def gatherIovecBytesAt (mem : Memory) (iov : UInt64) (iovcnt : Nat) :
    Option (List UInt8) :=
  if iovcnt > iovMaxCount.toNat then none
  else
    let rec go (i : Nat) (acc : List UInt8) : Option (List UInt8) :=
      if i >= iovcnt then some acc
      else
        let base := mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes))
        let len := (mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes + 8))).toNat
        if len > 16_777_216 || acc.length + len > 16_777_216 then none
        else go (i + 1) (acc ++ fdReadBytesAt mem base len)
    go 0 []

def scatterIovecBytesAt (mem : Memory) (iov : UInt64) (iovcnt : Nat)
    (data : List UInt8) : Option (Memory × Nat) :=
  if iovcnt > iovMaxCount.toNat then none
  else Id.run do
    let mut m := mem
    let mut rest := data
    let mut written := 0
    for i in [:iovcnt] do
      if !rest.isEmpty then
        let base := mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes))
        let len := (mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes + 8))).toNat
        let n := min len rest.length
        let chunk := rest.take n
        m := fdWriteBytesAt m base chunk
        rest := rest.drop n
        written := written + n
    return some (m, written)

def getrandomLimit : Nat := 1_048_576

/-- Read a NUL-terminated path string from modeled memory. -/
def readCStringAt (mem : Memory) (addr : UInt64) : Option String :=
  let rec go (i : Nat) (acc : List UInt8) : Option String :=
    if i >= 4096 then none
    else
      let b := mem.read8 (addr + UInt64.ofNat i)
      if b == 0 then some (String.fromUTF8! (ByteArray.mk acc.toArray))
      else go (i + 1) (acc ++ [b])
  go 0 []

private def readStringVectorAt (mem : Memory) (vecPtr : UInt64) : List String :=
  if vecPtr == 0 then []
  else
    let rec go (i : Nat) (acc : List String) : List String :=
      if i >= 128 then acc
      else
        let ptr := mem.read64 (vecPtr + UInt64.ofNat (i * 8))
        if ptr == 0 then acc
        else
          match readCStringAt mem ptr with
          | none => acc
          | some s => go (i + 1) (acc ++ [s])
    go 0 []

def signedUInt64ToInt (v : UInt64) : Int :=
  if isError v then -(Int.ofNat (errnoOf v).toNat) else Int.ofNat v.toNat

def clearStatStruct (mem : Memory) (addr : UInt64) : Memory :=
  (List.range (statStructSize / 8)).foldl
    (fun m i => m.write64 (addr + UInt64.ofNat (i * 8)) 0) mem

def writeStatStruct (mem : Memory) (addr : UInt64) (size : Nat)
    (mode : UInt32) (nlink : UInt32) (uid gid : UInt32 := 0) : Memory :=
  let m := clearStatStruct mem addr
  let m := m.write64 (addr + UInt64.ofNat statInoOffset) 1
  let m := m.write32 (addr + UInt64.ofNat statModeOffset) mode
  let m := m.write32 (addr + UInt64.ofNat statNlinkOffset) nlink
  let m := m.write32 (addr + UInt64.ofNat statUidOffset) uid
  let m := m.write32 (addr + UInt64.ofNat statGidOffset) gid
  let m := m.write64 (addr + UInt64.ofNat statSizeOffset) (UInt64.ofNat size)
  let m := m.write32 (addr + UInt64.ofNat statBlksizeOffset) statBlksizeValue
  m.write64 (addr + UInt64.ofNat statBlocksOffset) (UInt64.ofNat ((size + 511) / 512))

def writeFileStatStruct (mem : Memory) (addr : UInt64) (size : Nat)
    (perms : UInt32 := defaultFilePerm) (uid gid : UInt32 := 0) : Memory :=
  writeStatStruct mem addr size (statSIFReg ||| (perms &&& statPermMask)) 1 uid gid

def writeDirStatStruct (mem : Memory) (addr : UInt64)
    (perms : UInt32 := defaultDirPerm) (uid gid : UInt32 := 0) : Memory :=
  writeStatStruct mem addr 4096 (statSIFDir ||| (perms &&& statPermMask)) 2 uid gid

def writeLnkStatStruct (mem : Memory) (addr : UInt64) (targetLen : Nat)
    (uid gid : UInt32 := 0) : Memory :=
  writeStatStruct mem addr targetLen statFileModeLnk 1 uid gid

def writeStatxStruct (mem : Memory) (addr : UInt64) (size : Nat)
    (mode : UInt16) (nlink : UInt32) (uid gid : UInt32 := 0) : Memory :=
  let m := (List.range (statxStructSize / 8)).foldl
    (fun m i => m.write64 (addr + UInt64.ofNat (i * 8)) 0) mem
  let m := m.write32 (addr + UInt64.ofNat stxMaskOffset) statxBasicStats
  let m := m.write32 (addr + UInt64.ofNat stxBlksizeOffset) statBlksizeValue
  let m := m.write32 (addr + UInt64.ofNat stxNlinkOffset) nlink
  let m := m.write32 (addr + UInt64.ofNat stxUidOffset) uid
  let m := m.write32 (addr + UInt64.ofNat stxGidOffset) gid
  let m := m.write8 (addr + UInt64.ofNat stxModeOffset) (UInt8.ofNat (mode &&& 0xFF).toNat)
  let m := m.write8 (addr + UInt64.ofNat (stxModeOffset + 1)) (UInt8.ofNat ((mode >>> 8) &&& 0xFF).toNat)
  let m := m.write64 (addr + UInt64.ofNat stxInoOffset) 1
  let m := m.write64 (addr + UInt64.ofNat stxSizeOffset) (UInt64.ofNat size)
  m.write64 (addr + UInt64.ofNat stxBlocksOffset) (UInt64.ofNat ((size + 511) / 512))

/-- Read a NUL-terminated task name from user memory, truncating to 15 bytes
    and NUL-padding to the 16-byte Linux `comm` buffer. -/
def readTaskCommFromUser (mem : Memory) (addr : UInt64) : List UInt8 :=
  let rec go (fuel i : Nat) (acc : List UInt8) : List UInt8 :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
        let b := mem.read8 (addr + UInt64.ofNat i)
        if b == 0 then acc else go fuel (i + 1) (acc ++ [b])
  let chars := go (taskCommSize - 1) 0 []
  chars ++ List.replicate (taskCommSize - chars.length) 0

/-- Write the deterministic 120-byte Linux AArch64 `struct statfs`. -/
def writeStatfsStruct (mem : Memory) (addr : UInt64) : Memory :=
  let m := fdZeroBytesAt mem addr statfsStructSize
  let m := m.write64 (addr + UInt64.ofNat statfsTypeOffset) statfsTypeVal
  let m := m.write64 (addr + UInt64.ofNat statfsBsizeOffset) statfsBsize
  let m := m.write64 (addr + UInt64.ofNat statfsBlocksOffset) statfsBlocks
  let m := m.write64 (addr + UInt64.ofNat statfsBfreeOffset) statfsBfree
  let m := m.write64 (addr + UInt64.ofNat statfsBavailOffset) statfsBavail
  let m := m.write64 (addr + UInt64.ofNat statfsFilesOffset) statfsFiles
  let m := m.write64 (addr + UInt64.ofNat statfsFfreeOffset) statfsFfree
  let m := m.write64 (addr + UInt64.ofNat statfsFsidOffset) 0
  let m := m.write64 (addr + UInt64.ofNat statfsNamelenOffset) statfsNamelen
  let m := m.write64 (addr + UInt64.ofNat statfsFrsizeOffset) statfsFrsize
  m.write64 (addr + UInt64.ofNat statfsFlagsOffset) statfsFlags

/-- Write one NUL-padded `new_utsname` field into the zeroed 390-byte buffer. -/
def writeUtsField (mem : Memory) (buf : UInt64) (offset : Nat) (s : String) : Memory :=
  let bytes := s.toUTF8.toList.take (utsFieldSize - 1)
  fdWriteBytesAt mem (buf + UInt64.ofNat offset) bytes

/-- Populate a Linux `struct new_utsname` with caller-supplied nodename and
    domainname fields. -/
def writeNewUtsnameWith (mem : Memory) (buf : UInt64) (nodename domainname : String) :
    Memory :=
  let m := fdZeroBytesAt mem buf utsStructSize
  let m := writeUtsField m buf utsSysnameOffset utsSysname
  let m := writeUtsField m buf utsNodenameOffset nodename
  let m := writeUtsField m buf utsReleaseOffset utsRelease
  let m := writeUtsField m buf utsVersionOffset utsVersion
  let m := writeUtsField m buf utsMachineOffset utsMachine
  writeUtsField m buf utsDomainnameOffset domainname

/-- Populate a Linux `struct new_utsname` (six 65-byte NUL-padded fields). -/
def writeNewUtsname (mem : Memory) (buf : UInt64) : Memory :=
  writeNewUtsnameWith mem buf utsNodename utsDomainname

def writeListAt (content : List UInt8) (off : Nat) (data : List UInt8) : List UInt8 :=
  let headPart := content.take off
  let padded := headPart ++ List.replicate (off - headPart.length) 0
  let tailPart := content.drop (off + data.length)
  padded ++ data ++ tailPart

def truncateList (content : List UInt8) (newLen : Nat) : List UInt8 :=
  if newLen < content.length then content.take newLen
  else content ++ List.replicate (newLen - content.length) 0

/-- Pure syscall dispatcher; IO syscalls (read/write) are completed by the runner. -/
def Process.applySyscall (p : Process) (sys : Syscall) : Process × UInt64 :=
  match sys with
  | .brk addr => p.applyBrk addr
  | .mmap addr len prot flags fd offset =>
      let (p', res) := p.applyMmap addr len prot flags fd offset
      (p', res)
  | .munmap _ _ => (p, 0)
  | .mprotect _ _ _ => (p, 0)
  | .close fd =>
      if (p.fds.lookup fd).isSome then ({ p with fds := p.fds.remove fd }, 0)
      else (p, errnoValue ebadf)
  | .closeRange first last flags =>
      let first32 := first &&& 0xFFFFFFFF
      let last32 := last &&& 0xFFFFFFFF
      let flags32 := flags &&& 0xFFFFFFFF
      if (flags32 &&& ~~~closeRangeSupportedFlagsMask) != 0 then
        (p, errnoValue einval)
      else if first32 > last32 then
        (p, errnoValue einval)
      else
        let inRange := fun fd => fd >= first32 && fd <= last32
        if (flags32 &&& closeRangeCloexec) != 0 then
          let fds' := p.fds.map (fun e =>
            if inRange e.1 then (e.1, { e.2 with cloexec := true }) else e)
          ({ p with fds := fds' }, 0)
        else
          let fds' := p.fds.filter (fun e => !(inRange e.1))
          ({ p with fds := fds' }, 0)
  | .dup oldfd =>
      match p.fds.lookup oldfd with
      | none => (p, errnoValue ebadf)
      | some entry =>
          match p.fds.lowestFree (p.fdLimit) with
          | none => (p, errnoValue emfile)
          | some newfd =>
              ({ p with fds := p.fds.setEntry newfd { entry with cloexec := false } }, newfd)
  | .dup3 oldfd newfd flags =>
      if (flags &&& ~~~dup3SupportedFlagsMask) != 0 || oldfd == newfd then
        (p, errnoValue einval)
      else
        match p.fds.lookup oldfd with
        | none => (p, errnoValue ebadf)
        | some entry =>
            if newfd.toNat >= p.fdLimit then (p, errnoValue ebadf)
            else
              let cloexec := (flags &&& oCloexec) != 0
              ({ p with fds := p.fds.setEntry newfd { entry with cloexec := cloexec } }, newfd)
  | .pipe2 _ _ => (p, errnoValue enosys)
  | .execve _ _ _ => (p, errnoValue enosys)
  | .uname buf =>
      if buf == 0 then (p, errnoValue efault)
      else
        let mem := writeNewUtsname p.machine.cpu.mem buf
        let cpu := { p.machine.cpu with mem := mem }
        let machine := { p.machine with cpu := cpu }
        ({ p with machine := machine }, 0)
  | .getpid => (p, p.pid)
  | .gettid => (p, p.tid)
  | .schedYield => (p, 0)
  | .sync => (p, 0)
  | .getcpu cpuPtr nodePtr _cache =>
      let mem := p.machine.cpu.mem
      let mem :=
        if cpuPtr != 0 then mem.write32 cpuPtr (UInt32.ofNat affinityCpuId.toNat)
        else mem
      let mem :=
        if nodePtr != 0 then mem.write32 nodePtr (UInt32.ofNat affinityNodeId.toNat)
        else mem
      ({ p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }, 0)
  | .memfdCreate _ _ => (p, errnoValue enosys)
  | .statfs _ _ => (p, errnoValue enosys)
  | .fstatfs _ _ => (p, errnoValue enosys)
  | .fchmodat2 _ _ _ _ => (p, errnoValue enosys)
  | .fallocate _ _ _ _ => (p, errnoValue enosys)
  | .openat2 _ _ _ _ => (p, errnoValue enosys)
  | .msync _ _ _ => (p, errnoValue enosys)
  | .madvise _ _ _ => (p, errnoValue enosys)
  | .schedSetparam _ _ => (p, errnoValue enosys)
  | .schedSetscheduler _ _ _ => (p, errnoValue enosys)
  | .schedGetscheduler _ => (p, p.schedPolicy)
  | .schedGetparam _ _ => (p, errnoValue enosys)
  | .schedGetPriorityMax policy =>
      match schedPolicyPriorityMax? policy with
      | some v => (p, v)
      | none => (p, errnoValue einval)
  | .schedGetPriorityMin policy =>
      match schedPolicyPriorityMin? policy with
      | some v => (p, v)
      | none => (p, errnoValue einval)
  | .schedRrGetInterval _ _ => (p, errnoValue enosys)
  | .setpriority _ _ _ => (p, errnoValue enosys)
  | .getpriority _ _ => (p, errnoValue enosys)
  | .prctl option arg2 _arg3 _arg4 _arg5 =>
      if option == prSetPdeathsig then
        if arg2 > prctlMaxSignal then (p, errnoValue einval)
        else ({ p with pdeathsig := arg2 }, 0)
      else if option == prGetPdeathsig then
        if arg2 == 0 then (p, errnoValue efault)
        else
          let mem := p.machine.cpu.mem.write32 arg2 p.pdeathsig.toUInt32
          ({ p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }, 0)
      else if option == prGetDumpable then (p, p.dumpable)
      else if option == prSetDumpable then
        if arg2 > 1 then (p, errnoValue einval)
        else ({ p with dumpable := arg2 }, 0)
      else if option == prSetName then
        if arg2 == 0 then (p, errnoValue efault)
        else ({ p with comm := readTaskCommFromUser p.machine.cpu.mem arg2 }, 0)
      else if option == prGetName then
        if arg2 == 0 then (p, errnoValue efault)
        else
          let mem := fdWriteBytesAt p.machine.cpu.mem arg2 p.comm
          ({ p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }, 0)
      else if option == prSetNoNewPrivs then
        if arg2 != 1 then (p, errnoValue einval)
        else ({ p with noNewPrivs := 1 }, 0)
      else if option == prGetNoNewPrivs then (p, p.noNewPrivs)
      else (p, errnoValue einval)
  | .clone _ _ _ _ _ => (p, errnoValue enosys)
  | .setpgid _ _ => (p, errnoValue enosys)
  | .getpgid _ => (p, p.pgid)
  | .getsid _ => (p, p.sid)
  | .setsid => (p, p.sid)
  | .futex _ _ _ _ _ _ => (p, errnoValue enosys)
  | .getppid => (p, p.parentPid)
  | .getuid => (p, p.uid)
  | .geteuid => (p, p.euid)
  | .getgid => (p, p.gid)
  | .getegid => (p, p.egid)
  | .setTidAddress addr =>
      ({ p with clearTid := if addr == 0 then none else some addr }, p.tid)
  | .setRobustList head len =>
      if len != robustListHeadSize then (p, errnoValue einval)
      else ({ p with robustListHead := head, robustListLen := len }, 0)
  | .getRobustList targetPid headPtr lenPtr =>
      let target := if targetPid == 0 then p.pid else targetPid
      if target != p.pid then (p, errnoValue esrch)
      else if headPtr == 0 || lenPtr == 0 then (p, errnoValue efault)
      else
        let mem := p.machine.cpu.mem.write64 headPtr p.robustListHead
        let mem := mem.write64 lenPtr p.robustListLen
        ({ p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem } } }, 0)
  | .rseq area len flags sig =>
      if len != rseqAreaSize then (p, errnoValue einval)
      else if flags == 0 then
        if area == 0 || (area &&& 31) != 0 then (p, errnoValue einval)
        else if p.rseqArea != 0 then (p, errnoValue ebusy)
        else ({ p with rseqArea := area, rseqLen := len, rseqSig := sig }, 0)
      else if flags == rseqFlagUnregister then
        if p.rseqArea == 0 || area != p.rseqArea || len != p.rseqLen then
          (p, errnoValue einval)
        else ({ p with rseqArea := 0, rseqLen := 0, rseqSig := 0 }, 0)
      else (p, errnoValue einval)
  | .membarrier cmd flags =>
      let flagsOk := flags == 0 ||
        (cmd == membarrierCmdPrivateExpeditedRseq && flags == membarrierCmdFlagCpu)
      if !flagsOk then (p, errnoValue einval)
      else if cmd == membarrierCmdQuery then (p, membarrierQueryMask)
      else if cmd == membarrierCmdGlobal || cmd == membarrierCmdGlobalExpedited then
        (p, 0)
      else if cmd == membarrierCmdRegisterGlobalExpedited ||
          cmd == membarrierCmdRegisterPrivateExpedited ||
          cmd == membarrierCmdRegisterPrivateExpeditedSyncCore ||
          cmd == membarrierCmdRegisterPrivateExpeditedRseq then
        ({ p with membarrierRegs := p.membarrierRegs ||| cmd }, 0)
      else if cmd == membarrierCmdGetRegistrations then (p, p.membarrierRegs)
      else if cmd == membarrierCmdPrivateExpedited then
        if (p.membarrierRegs &&& membarrierCmdRegisterPrivateExpedited) != 0 then
          (p, 0)
        else (p, errnoValue eperm)
      else if cmd == membarrierCmdPrivateExpeditedSyncCore then
        if (p.membarrierRegs &&& membarrierCmdRegisterPrivateExpeditedSyncCore) != 0 then
          (p, 0)
        else (p, errnoValue eperm)
      else if cmd == membarrierCmdPrivateExpeditedRseq then
        if (p.membarrierRegs &&& membarrierCmdRegisterPrivateExpeditedRseq) != 0 then
          (p, 0)
        else (p, errnoValue eperm)
      else (p, errnoValue einval)
  | .getrandom buf count flags =>
      if !getrandomValidFlags flags then (p, errnoValue einval)
      else
        let n := min count.toNat getrandomLimit
        let mem := (List.range n).foldl
          (fun m i => m.write8 (buf + UInt64.ofNat i) (getrandomByte i))
          p.machine.cpu.mem
        ({ p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem } } }, UInt64.ofNat n)
  | .writev _ iov iovcnt =>
      match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
      | some total => (p, total)
      | none => (p, errnoValue einval)
  | .readv _ iov iovcnt =>
      match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
      | some _ => (p, 0)
      | none => (p, errnoValue einval)
  | .kill pid signo =>
      let _ := pid
      ({ p with signals := p.signals.raise signo.toNat }, 0)
  | .rtSigaction signo act oldact =>
      if signo == 0 || signo >= 64 then (p, errnoValue einval)
      else
        let oldAct := p.sigactionFor signo.toNat
        let mem := p.machine.cpu.mem
        let mem :=
          if oldact != 0 then
            let mem := mem.write64 oldact oldAct.handler
            let mem := mem.write64 (oldact + 8) oldAct.flags
            let mem := mem.write64 (oldact + 16) oldAct.restorer
            mem.write64 (oldact + 24) oldAct.mask
          else mem
        let pAct :=
          if act != 0 then
            let action : SignalAction :=
              { handler := mem.read64 act,
                flags := mem.read64 (act + 8),
                restorer := mem.read64 (act + 16),
                mask := mem.read64 (act + 24) }
            p.installSigaction signo.toNat action
          else p
        ({ pAct with machine := { pAct.machine with
            cpu := { pAct.machine.cpu with mem := mem } } }, 0)
  | .sigaltstack ss oldss =>
      let mem0 := p.machine.cpu.mem
      let mem1 :=
        if oldss != 0 then
          let mem := mem0.write64 oldss p.altStack.sp
          let mem := mem.write32 (oldss + 8) p.altStack.flags.toUInt32
          mem.write64 (oldss + 16) p.altStack.size
        else mem0
      let alt' :=
        if ss == 0 then p.altStack
        else
          let sp := mem1.read64 ss
          let flags := (mem1.read32 (ss + 8)).toUInt64
          let size := mem1.read64 (ss + 16)
          if flags == ssDisable then {} else { sp := sp, size := size, flags := flags }
      ({ p with
          altStack := alt',
          machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem1 } } }, 0)
  | .rtSigprocmask how set oldset =>
      let _ := oldset
      let mask := p.machine.cpu.mem.read64 set
      let blocked :=
        if how == 0 then p.signals.blocked ||| mask
        else if how == 1 then p.signals.blocked &&& ~~~mask
        else if how == 2 then mask
        else p.signals.blocked
      ({ p with signals := { p.signals with blocked := blocked } }, 0)
  | .exit code =>
      if p.threads.isEmpty then ({ p with exitCode := some code }, 0)
      else ({ p with mainExited := true, mainExitCode := code }, 0)
  | .exitGroup code => (p.exitGroup code, 0)
  | .wait4 _ _ _ _ => (p, errnoValue enosys)
  | .waitid _ _ _ _ _ => (p, errnoValue enosys)
  | .prlimit64 targetPidArg resource newLimit oldLimit =>
      let target := if targetPidArg == 0 then p.pid else targetPidArg
      if target != p.pid then (p, errnoValue esrch)
      else if resource >= rlimitNlimits then (p, errnoValue einval)
      else
        let old := rlimitGet p.rlimits resource
        let mem := p.machine.cpu.mem
        if newLimit != 0 then
          let newCur := mem.read64 newLimit
          let newMax := mem.read64 (newLimit + 8)
          if newCur > newMax then (p, errnoValue einval)
          else
            let mem' := if oldLimit != 0 then rlimitWrite mem oldLimit old else mem
            let p' := { p with
              rlimits := rlimitSet p.rlimits resource { cur := newCur, max := newMax },
              machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem' } } }
            (p', 0)
        else
          let mem' := if oldLimit != 0 then rlimitWrite mem oldLimit old else mem
          ({ p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }, 0)
  | .clockGettime _ ts =>
      let mem := p.machine.cpu.mem.write64 ts (1700000000 : UInt64)
      let mem := mem.write64 (ts + 8) (123 : UInt64)
      let cpu := { p.machine.cpu with mem := mem }
      ({ p with machine := { p.machine with cpu := cpu } }, 0)
  | .rtSigreturn =>
      let frameAddr := p.machine.cpu.sp
      let p' := p.returnFromSignalHandler frameAddr
      (p', 0)
  | .getrlimit resource rlim =>
      if resource >= rlimitNlimits then (p, errnoValue einval)
      else if rlim == 0 then (p, errnoValue efault)
      else
        let lim := rlimitGet p.rlimits resource
        let mem := rlimitWrite p.machine.cpu.mem rlim lim
        ({ p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }, 0)
  | .setrlimit resource rlim =>
      if resource >= rlimitNlimits then (p, errnoValue einval)
      else if rlim == 0 then (p, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        let cur := mem.read64 rlim
        let max := mem.read64 (rlim + 8)
        if cur > max then (p, errnoValue einval)
        else
          ({ p with rlimits := rlimitSet p.rlimits resource { cur := cur, max := max } }, 0)
  | .unknown _ _ _ _ _ _ _ => (p, errnoValue enosys)
  | _ => (p, errnoValue enosys)

/-- Modeled Landlock ruleset. -/
structure LandlockRuleset where
  handledFs : UInt64 := 0
  handledNet : UInt64 := 0
  rules : List (String × UInt64) := []
  restricted : Bool := false
deriving Inhabited

/-- Modeled io_uring ring state (core metadata). -/
structure IoUringState where
  entries : Nat := 0
  cqEntries : Nat := 0
  flags : UInt64 := 0
  enabled : Bool := true
  submitCount : Nat := 0
  registeredFiles : Nat := 0
  registeredBuffers : Nat := 0
  eventfdFd : UInt64 := 0
deriving Inhabited

/-- Modeled fsopen/fsconfig/fsmount filesystem context. -/
structure FsContextState where
  fsType : String := ""
  pickedPath : String := ""
  optionCount : Nat := 0
  created : Bool := false
  reconfigured : Bool := false
deriving Inhabited

/-- Modeled mount object returned by fsmount/open_tree. -/
structure MountState where
  sourcePath : String := ""
  fsType : String := ""
  clone : Bool := false
  mountAttr : UInt64 := 0
  propagation : UInt64 := 0
  attached : Bool := false
  attachedPath : String := ""
  contextId : UInt64 := 0
deriving Inhabited

/-- Process/thread table with futex wait queues used by the Linux ABI model. -/
structure ProcessTable where
  nextPid : UInt64 := 1
  nextTid : UInt64 := 1
  entries : List (UInt64 × Process) := []
  futexWaiters : List FutexWaiter := []
  wait4Waiters : List Wait4Waiter := []
  waitidWaiters : List WaitidWaiter := []
  pipes : List (UInt64 × PipeState) := []
  nextPipeId : UInt64 := 1
  eventfds : List (UInt64 × EventFdState) := []
  nextEventFdId : UInt64 := 1
  epolls : List (UInt64 × EpollState) := []
  nextEpollId : UInt64 := 1
  sockets : List (UInt64 × SocketState) := []
  nextSocketId : UInt64 := 1
  nextEphemeralPort : UInt32 := 40000
  signalfds : List (UInt64 × SignalFdState) := []
  nextSignalFdId : UInt64 := 1
  timerfds : List (UInt64 × TimerFdState) := []
  nextTimerFdId : UInt64 := 1
  inotifies : List (UInt64 × InotifyState) := []
  nextInotifyId : UInt64 := 1
  nextWatchDesc : UInt32 := 1
  nextInotifyCookie : UInt32 := 1
  virtualNs : UInt64 := 0
  realtimeBaseNs : UInt64 := clockRealtimeBaseNs
  nodename : String := utsNodename
  domainname : String := utsDomainname
  xattrs : List (String × List (String × List UInt8)) := []
  owners : List (String × UInt64 × UInt64) := []
  filesystem : List (String × List UInt8) := []
  openFiles : FileDescTable := []
  nextFileId : UInt64 := 1
  directories : List String := []
  symlinks : List (String × String) := []
  modes : List (String × UInt32) := []
  flocks : List (String × UInt64 × Nat) := []
  rulesets : List (UInt64 × LandlockRuleset) := []
  nextRulesetId : UInt64 := 1
  ioUrings : List (UInt64 × IoUringState) := []
  nextIoUringId : UInt64 := 1
  fsContexts : List (UInt64 × FsContextState) := []
  nextFsContextId : UInt64 := 1
  mounts : List (UInt64 × MountState) := []
  nextMountId : UInt64 := 1
  swaps : List (String × UInt64) := []
  rebootCmd : UInt64 := 0
  cadEnabled : Bool := true
  atimes : List (String × UInt64) := []
  mtimes : List (String × UInt64) := []
  acctPath : String := ""
  aioContexts : List (UInt64 × AioContext) := []
  nextAioId : UInt64 := 1
  timexModes : UInt64 := 0
  timexOffset : UInt64 := 0
  timexStatus : UInt64 := 0
  keys : List KeyRecord := []
  nextKeyId : UInt64 := 1
  handles : List (UInt64 × String) := []
  nextHandleId : UInt64 := 1
  syslogData : List UInt8 := syslogDefaultMessage.toUTF8.toList
  consoleLevel : UInt64 := 7
  quotaEnabled : Bool := false
  quotaId : UInt64 := 0
  kexecLoaded : Bool := false
  kexecFileLoaded : Bool := false
  modules : List (String × UInt64) := []
  nextModuleId : UInt64 := 1
  msgQueues : List MsgQueue := []
  nextMsgId : UInt64 := 1
  semSets : List SemSet := []
  nextSemId : UInt64 := 1
  shmSegs : List ShmSeg := []
  nextShmId : UInt64 := 1
  shmAttaches : List (UInt64 × UInt64 × UInt64) := []
  mqQueues : List MqQueue := []
  nextMqId : UInt64 := 1
  fanotifyInstances : List (UInt64 × UInt64 × UInt64) := []
  nextFanotifyId : UInt64 := 1
  userfaultfds : List (UInt64 × UInt64) := []
  nextUffdId : UInt64 := 1
  bpfMaps : List BpfMapState := []
  bpfProgs : List BpfProgState := []
  nextBpfId : UInt64 := 1
  perfEvents : List PerfEventState := []
  nextPerfId : UInt64 := 1
deriving Inhabited

def ProcessTable.spawn (t : ProcessTable) (p : Process := {}) : ProcessTable × UInt64 :=
  let pid := t.nextPid
  let pgid := if p.pgid == 0 then pid else p.pgid
  let sid := if p.sid == 0 then pid else p.sid
  let vmId := if p.vmId == 0 then pid else p.vmId
  let p' := { p with pid := pid, tid := pid, pgid := pgid, sid := sid, vmId := vmId }
  let nextTid := if t.nextTid <= pid then pid + 1 else t.nextTid
  ({ t with nextPid := pid + 1, nextTid := nextTid,
            entries := t.entries ++ [(pid, p')] }, pid)

def ProcessTable.find? (t : ProcessTable) (pid : UInt64) : Option Process :=
  (t.entries.find? (fun e => e.1 == pid)).map (·.2)

def ProcessTable.inotifyFind? (t : ProcessTable) (inotifyId : UInt64) : Option InotifyState :=
  (t.inotifies.find? (fun e => e.1 == inotifyId)).map (·.2)

def ProcessTable.inotifySet (t : ProcessTable) (inotifyId : UInt64)
    (state : InotifyState) : ProcessTable :=
  { t with inotifies := t.inotifies.map (fun e =>
      if e.1 == inotifyId then (e.1, state) else e) }

def ProcessTable.inotifyDeliverRaw (t : ProcessTable) (watchPath : String)
    (mask cookie : UInt32) (name : String) : ProcessTable :=
  { t with inotifies := t.inotifies.map (fun e =>
      match e.2.watches.find? (fun w => w.path == watchPath && (w.mask &&& mask) != 0) with
      | none => e
      | some w =>
          let ev : InotifyEvent :=
            { wd := w.wd, mask := mask, cookie := cookie, name := name }
          (e.1, { e.2 with events := e.2.events ++ [ev] })) }

def ProcessTable.inotifyNotifyPathOnly (t : ProcessTable) (path : String)
    (mask : UInt32) : ProcessTable :=
  t.inotifyDeliverRaw path mask 0 ""

def ProcessTable.inotifyNotifyObject (t : ProcessTable) (path : String)
    (mask : UInt32) : ProcessTable :=
  let t1 := t.inotifyDeliverRaw path mask 0 ""
  if path == "" then t1
  else
    let parent := pathParent path
    let name := pathBaseName path
    let t2 := t1.inotifyDeliverRaw parent mask 0 name
    if parent == "" then t2.inotifyDeliverRaw "." mask 0 name else t2

def ProcessTable.inotifyNotifyChild (t : ProcessTable) (childPath : String)
    (mask cookie : UInt32) : ProcessTable :=
  if childPath == "" then t
  else
    let parent := pathParent childPath
    let name := pathBaseName childPath
    let t1 := t.inotifyDeliverRaw parent mask cookie name
    if parent == "" then t1.inotifyDeliverRaw "." mask cookie name else t1

def ProcessTable.inotifyNotifyDelete (t : ProcessTable) (path : String)
    (isDir : Bool) : ProcessTable :=
  let t1 := t.inotifyNotifyPathOnly path inAttrib
  let inotifies' := t1.inotifies.map (fun (e : UInt64 × InotifyState) =>
    let matched := e.2.watches.filter (fun (w : InotifyWatch) => w.path == path)
    if matched.isEmpty then e
    else
      let selfEvents := matched.map (fun (w : InotifyWatch) =>
        ({ wd := w.wd, mask := inDeleteSelf, cookie := 0, name := "" } : InotifyEvent))
      let ignoredEvents := matched.map (fun (w : InotifyWatch) =>
        ({ wd := w.wd, mask := inIgnored, cookie := 0, name := "" } : InotifyEvent))
      let remaining := e.2.watches.filter (fun (w : InotifyWatch) => w.path != path)
      let st' := { e.2 with watches := remaining, events := e.2.events ++ selfEvents ++ ignoredEvents }
      (e.1, st'))
  let t2 := { t1 with inotifies := inotifies' }
  t2.inotifyNotifyChild path (inDelete ||| (if isDir then inIsdir else 0)) 0

def ProcessTable.renameNotify (t : ProcessTable) (oldPath newPath : String)
    (isDir : Bool) : ProcessTable :=
  let cookie := t.nextInotifyCookie
  let isdirBit := if isDir then inIsdir else 0
  let t1 := t.inotifyNotifyChild oldPath (inMovedFrom ||| isdirBit) cookie
  let t2 := t1.inotifyNotifyChild newPath (inMovedTo ||| isdirBit) cookie
  { t2 with nextInotifyCookie := cookie + 1 }

/-- Advance virtual time to `target` (never backwards) and fire every due
    process interval timer, raising its POSIX signal. -/
def ProcessTable.advanceVirtualTime (t : ProcessTable) (target : UInt64) : ProcessTable :=
  let target := if target < t.virtualNs then t.virtualNs else target
  let entries' := t.entries.map (fun e =>
    let (its, fired) := tickItimers target 0 e.2.itimers
    let (pts, ptFired) := tickPosixTimers t.realtimeBaseNs target 0 e.2.posixTimers
    let p1 := { e.2 with itimers := its, posixTimers := pts }
    let p' := { p1 with signals :=
      { p1.signals with pending := p1.signals.pending ||| fired ||| ptFired } }
    (e.1, p'))
  { t with entries := entries', virtualNs := target }

def ProcessTable.execve (t : ProcessTable) (pid : UInt64)
    (image : Arm64User.Elf.Image) (argv envp : List String) : Option ProcessTable :=
  match t.find? pid with
  | none => none
  | some p =>
      some { t with entries := t.entries.map (fun e =>
        if e.1 == pid then (e.1, p.execve image argv envp) else e) }

def ProcessTable.fork (t : ProcessTable) (pid : UInt64) : Option (ProcessTable × UInt64) :=
  match t.find? pid with
  | none => none
  | some p =>
      let (t', childPid) := t.spawn p
      let entries' := t'.entries.map (fun e =>
        if e.1 == childPid then (e.1, { e.2 with parentPid := pid, vmId := childPid }) else e)
      some ({ t' with entries := entries' }, childPid)

/-- Copy the shared VM fields (memory, brk, mmapNext) from `sourcePid` to all
    processes sharing the same non-zero `vmId`. -/
def ProcessTable.syncVmFrom (t : ProcessTable) (sourcePid : UInt64) : ProcessTable :=
  match t.find? sourcePid with
  | none => t
  | some src =>
      if src.vmId == 0 then t
      else
        { t with entries := t.entries.map (fun e =>
            if e.1 != sourcePid && e.2.vmId == src.vmId then
              (e.1, { e.2 with
                brkBase := src.brkBase,
                brkCurrent := src.brkCurrent,
                mmapNext := src.mmapNext,
                machine := { e.2.machine with
                  cpu := { e.2.machine.cpu with mem := src.machine.cpu.mem } } })
            else e) }

def ProcessTable.hasPendingSignal (t : ProcessTable) (pid : UInt64) (signo : Nat) : Bool :=
  match t.find? pid with
  | some p => (p.signals.pending &&& sigBit signo) != 0
  | none => false

def ProcessTable.deliverSignal (t : ProcessTable) (pid : UInt64) (signo : Nat) : ProcessTable :=
  { t with entries := t.entries.map (fun e =>
      if e.1 == pid then (e.1, e.2.raiseSignal signo) else e) }

/-- Clone a thread inside a process (CLONE_THREAD) or create a new process entry. -/
def ProcessTable.cloneThread (t : ProcessTable) (pid flags childStack parentTid childTid tls : UInt64) :
    Option (ProcessTable × UInt64) :=
  match t.find? pid with
  | none => none
  | some p =>
      let tid := t.nextTid
      let p' := p.cloneThread tid flags childStack parentTid childTid tls
      if (flags &&& Arm64User.Linux.cloneThread) != 0 then
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        some ({ t with nextTid := tid + 1, entries := entries' }, tid)
      else
        let childMachine :=
          { p'.machine with cpu := { p'.machine.cpu with
              sp := if childStack != 0 then childStack else p.machine.cpu.sp } }
        let parentVm := if p.vmId == 0 then pid else p.vmId
        let childVm := if (flags &&& Arm64User.Linux.cloneVm) != 0 then parentVm else tid
        let child : Process :=
          { p' with pid := tid, tid := tid, vmId := childVm, threads := [], parentPid := pid,
                    mainExited := false, mainExitCode := 0,
                    posixTimers := [], nextPosixTimerId := 1,
                    exitCode := none, machine := childMachine }
        let entries' :=
          (t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)) ++ [(tid, child)]
        let nextPid := if t.nextPid <= tid then tid + 1 else t.nextPid
        some ({ t with nextPid := nextPid, nextTid := tid + 1, entries := entries' }, tid)

def ProcessTable.clone3Syscall (t : ProcessTable) (pid argsPtr size : UInt64) :
    ProcessTable × UInt64 :=
  if size < clone3ArgsSizeVer0 then (t, errnoValue einval)
  else if size > clone3ArgsMaxSize then (t, errnoValue e2big)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if argsPtr == 0 then (t, errnoValue efault)
        else
          let mem := p.machine.cpu.mem
          let flags := mem.read64 argsPtr
          let childTid := mem.read64 (argsPtr + 16)
          let parentTid := mem.read64 (argsPtr + 24)
          let exitSignal := mem.read64 (argsPtr + 32)
          let stack := mem.read64 (argsPtr + 40)
          let stackSize := mem.read64 (argsPtr + 48)
          let tls := mem.read64 (argsPtr + 56)
          let setTidSize :=
            if size >= clone3ArgsSizeVer1 then mem.read64 (argsPtr + 72) else 0
          if (flags &&& 0xFF) != 0 then (t, errnoValue einval)
          else if (flags &&& ~~~clone3SupportedFlagsMask) != 0 then
            (t, errnoValue einval)
          else if exitSignal > 64 then (t, errnoValue einval)
          else if stackSize != 0 && (stack == 0 || stack + stackSize < stack) then
            (t, errnoValue einval)
          else if setTidSize > 0 then (t, errnoValue einval)
          else
            let childStack := if stackSize != 0 then stack + stackSize else 0
            match t.cloneThread pid flags childStack parentTid childTid tls with
            | some (t', r) => (t', r)
            | none => (t, errnoValue esrch)

/-- Look up a thread by tid across all process entries. -/
def ProcessTable.findThread? (t : ProcessTable) (tid : UInt64) : Option (UInt64 × Thread) :=
  match t.entries.find? (fun e => e.2.tid == tid || e.2.threads.any (fun th => th.tid == tid)) with
  | none => none
  | some (pid, p) =>
      if p.tid == tid then
        some (pid, { tid := p.tid, pc := p.machine.cpu.pc, sp := p.machine.cpu.sp,
                     tls := 0, clearChildTid := none, signals := p.signals })
      else (p.threads.find? (fun th => th.tid == tid)).map (fun th => (pid, th))

/-- Validate the futex word and enqueue a waiter. -/
def ProcessTable.futexWait (t : ProcessTable) (pid tid addr expected bitset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let word := (p.machine.cpu.mem.read32 addr).toUInt64
      if word != (expected &&& 0xFFFFFFFF) then (t, errnoValue eagain)
      else
        ({ t with futexWaiters := t.futexWaiters ++
            [{ tid := tid, addr := addr, bitset := bitset }] }, 0)

def futexWakeSplit : List FutexWaiter → UInt64 → UInt64 → UInt64 →
    List FutexWaiter × List FutexWaiter
  | [], _, _, _ => ([], [])
  | w :: ws, addr, bitset, limit =>
      if limit > 0 && w.addr == addr && (w.bitset &&& bitset) != 0 then
        let (rest, woken) := futexWakeSplit ws addr bitset (limit - 1)
        (rest, w :: woken)
      else
        let (rest, woken) := futexWakeSplit ws addr bitset limit
        (w :: rest, woken)

/-- Wake up to `limit` futex waiters and return the woken list for scheduling. -/
def ProcessTable.futexWakeWaiters (t : ProcessTable) (addr bitset limit : UInt64) :
    ProcessTable × List FutexWaiter :=
  let (rest, woken) := futexWakeSplit t.futexWaiters addr bitset limit
  ({ t with futexWaiters := rest }, woken)

/-- Wake up to `limit` futex waiters matching `addr` and `bitset`. -/
def ProcessTable.futexWake (t : ProcessTable) (addr bitset limit : UInt64) :
    ProcessTable × UInt64 :=
  let (t', woken) := t.futexWakeWaiters addr bitset limit
  (t', woken.length.toUInt64)

/-- Linux futex syscall dispatcher supporting WAIT/WAKE and bitset variants. -/
def futexWaitvCheck (mem : Memory) (waiters : UInt64) (idx left : Nat) : Option Bool :=
  match left with
  | 0 => some true
  | n + 1 =>
      let base := waiters + UInt64.ofNat (idx * futexWaitvSize)
      let expected := mem.read64 base
      let uaddr := mem.read64 (base + 8)
      let metaWord := mem.read64 (base + 16)
      let wflags := metaWord &&& 0xFFFFFFFF
      let reserved := metaWord >>> 32
      if (wflags &&& ~~~(futex2SizeMask ||| futex2Private)) != 0 ||
          (wflags &&& futex2SizeMask) != futex2SizeU32 || reserved != 0 then
        none
      else if mem.read32 uaddr != expected.toUInt32 then some false
      else futexWaitvCheck mem waiters (idx + 1) n

def futexWaitvWaiters (mem : Memory) (waiters : UInt64) (tid : UInt64)
    (idx left : Nat) : List FutexWaiter :=
  match left with
  | 0 => []
  | n + 1 =>
      let base := waiters + UInt64.ofNat (idx * futexWaitvSize)
      let uaddr := mem.read64 (base + 8)
      { tid := tid, addr := uaddr, bitset := 0xFFFFFFFF } ::
        futexWaitvWaiters mem waiters tid (idx + 1) n

def ProcessTable.futexWaitv (t : ProcessTable) (pid waiters nr flags timeout clockid : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if clockid != 0 && clockid != 1 then (t, errnoValue einval)
  else if nr == 0 || nr > futexWaitvMax then (t, errnoValue einval)
  else if waiters == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let timeoutValid :=
          if timeout == 0 then true
          else mem.read64 (timeout + 8) < 1000000000
        if !timeoutValid then (t, errnoValue einval)
        else
          let zeroTimeout :=
            if timeout == 0 then false
            else mem.read64 timeout == 0 && mem.read64 (timeout + 8) == 0
          match futexWaitvCheck mem waiters 0 nr.toNat with
          | none => (t, errnoValue einval)
          | some false => (t, errnoValue eagain)
          | some true =>
              if zeroTimeout then (t, errnoValue etimedout)
              else
                let ws := futexWaitvWaiters mem waiters p.tid 0 nr.toNat
                ({ t with futexWaiters := t.futexWaiters ++ ws }, 0)

def futex2FlagsValid (flags : UInt64) : Bool :=
  if (flags &&& ~~~futex2SupportedFlagsMask) != 0 then false
  else (flags &&& futex2SizeMask) == futex2SizeU32

def ProcessTable.futexWake2Syscall (t : ProcessTable) (pid uaddr nrWake flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := pid
  if !futex2FlagsValid flags then (t, errnoValue einval)
  else if uaddr == 0 then (t, errnoValue efault)
  else t.futexWake uaddr 0xFFFFFFFF nrWake

def ProcessTable.futexWait2Syscall (t : ProcessTable) (pid uaddr val mask flags timeout
    clockid : UInt64) : ProcessTable × UInt64 :=
  if !futex2FlagsValid flags then (t, errnoValue einval)
  else if mask == 0 || mask > 0xFFFFFFFF then (t, errnoValue einval)
  else if clockid != clockRealtime && clockid != clockMonotonic then
    (t, errnoValue einval)
  else if uaddr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        if timeout != 0 && mem.read64 (timeout + 8) >= 1000000000 then
          (t, errnoValue einval)
        else
          let cur := (mem.read32 uaddr).toUInt64
          if (cur &&& mask) != (val &&& mask) then (t, errnoValue eagain)
          else
            let zeroTimeout := timeout != 0 && mem.read64 timeout == 0 &&
              mem.read64 (timeout + 8) == 0
            if zeroTimeout then (t, errnoValue etimedout)
            else
              ({ t with futexWaiters := t.futexWaiters ++
                  [{ tid := p.tid, addr := uaddr, bitset := mask }] }, 0)

def futexRequeueSplit : List FutexWaiter → UInt64 → UInt64 → UInt64 → UInt64 →
    List FutexWaiter × Nat × Nat
  | [], _, _, _, _ => ([], 0, 0)
  | w :: ws, src, dst, wakeLeft, reqLeft =>
      if w.addr == src && wakeLeft > 0 then
        let (rest, woken, requeued) :=
          futexRequeueSplit ws src dst (wakeLeft - 1) reqLeft
        (rest, woken + 1, requeued)
      else if w.addr == src && reqLeft > 0 then
        let w' := { w with addr := dst }
        let (rest, woken, requeued) :=
          futexRequeueSplit ws src dst wakeLeft (reqLeft - 1)
        (w' :: rest, woken, requeued + 1)
      else
        let (rest, woken, requeued) :=
          futexRequeueSplit ws src dst wakeLeft reqLeft
        (w :: rest, woken, requeued)

def ProcessTable.futexRequeue2Syscall (t : ProcessTable) (pid waiters flags nrWake
    nrRequeue : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if waiters == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let srcBase := waiters
        let dstBase := waiters + UInt64.ofNat futexWaitvSize
        let srcMeta := mem.read64 (srcBase + 16)
        let dstMeta := mem.read64 (dstBase + 16)
        let srcFlags := srcMeta &&& 0xFFFFFFFF
        let dstFlags := dstMeta &&& 0xFFFFFFFF
        let srcReserved := srcMeta >>> 32
        let dstReserved := dstMeta >>> 32
        if !futex2FlagsValid srcFlags || !futex2FlagsValid dstFlags ||
            srcReserved != 0 || dstReserved != 0 then (t, errnoValue einval)
        else
          let srcAddr := mem.read64 (srcBase + 8)
          let dstAddr := mem.read64 (dstBase + 8)
          if srcAddr == 0 || dstAddr == 0 then (t, errnoValue efault)
          else
            let (rest, woken, requeued) :=
              futexRequeueSplit t.futexWaiters srcAddr dstAddr nrWake nrRequeue
            ({ t with futexWaiters := rest },
              UInt64.ofNat (woken + requeued))

def ProcessTable.applyFutex (t : ProcessTable) (pid uaddr op val timeout uaddr2 val3 : UInt64) :
    ProcessTable × UInt64 :=
  let _ := timeout
  let _ := uaddr2
  let cmd := futexCmd op
  if cmd == Arm64User.Linux.futexWait || cmd == Arm64User.Linux.futexWaitBitset then
    let bitset := if cmd == Arm64User.Linux.futexWaitBitset then val3 else 0xFFFFFFFF
    let tid := match t.find? pid with | some p => p.tid | none => pid
    t.futexWait pid tid uaddr val bitset
  else if cmd == Arm64User.Linux.futexWake || cmd == Arm64User.Linux.futexWakeBitset then
    let bitset := if cmd == Arm64User.Linux.futexWakeBitset then val3 else 0xFFFFFFFF
    t.futexWake uaddr bitset val
  else (t, errnoValue einval)

/-- Exit one thread in a process entry, updating zombie status when the last
    thread of the thread group exits. -/
def ProcessTable.exitThread (t : ProcessTable) (pid tid code : UInt64) : ProcessTable :=
  { t with entries := t.entries.map (fun e =>
      if e.1 == pid then (e.1, e.2.exitThread tid code) else e) }

def ProcessTable.exitGroup (t : ProcessTable) (pid code : UInt64) : ProcessTable :=
  { t with entries := t.entries.map (fun e =>
      if e.1 == pid then (e.1, e.2.exitGroup code) else e) }

/-- Linux wait4/waitpid pid filter: positive pid matches one child,
    zero matches the caller's process group, -1 matches any child,
    and other negative values match children in process group `-pid`. -/
def waitPidMatches (callerPgid filterPid childPid childPgid : UInt64) : Bool :=
  if filterPid == 0 then
    childPgid == callerPgid
  else if filterPid == 0xFFFFFFFFFFFFFFFF then
    true
  else if isError filterPid then
    childPgid == (0 - filterPid)
  else
    filterPid == childPid

private def zeroRusageWords (m : Memory) (addr : UInt64) : Nat → Memory
  | 0 => m
  | n + 1 => zeroRusageWords (m.write64 (addr + UInt64.ofNat (n * 8)) 0) addr n

def ProcessTable.callerPgidOf (t : ProcessTable) (parentPid : UInt64) : UInt64 :=
  match t.find? parentPid with
  | some p => p.pgid
  | none => 0

def ProcessTable.findExitedChildFor? (t : ProcessTable) (parentPid callerPgid filterPid : UInt64) :
    Option (UInt64 × Process) :=
  t.entries.find? (fun e =>
    e.2.parentPid == parentPid &&
    waitPidMatches callerPgid filterPid e.1 e.2.pgid &&
    match e.2.exitCode with | some _ => true | none => false)

def ProcessTable.findExitedChild? (t : ProcessTable) (parentPid filterPid : UInt64) :
    Option (UInt64 × Process) :=
  t.findExitedChildFor? parentPid (t.callerPgidOf parentPid) filterPid

def ProcessTable.hasMatchingChild (t : ProcessTable) (parentPid filterPid : UInt64) : Bool :=
  let callerPgid := t.callerPgidOf parentPid
  t.entries.any (fun e =>
    e.2.parentPid == parentPid &&
    waitPidMatches callerPgid filterPid e.1 e.2.pgid)

/-- Reap one exited child: encode its wait status into the parent's memory,
    zero rusage when requested, and remove the child table entry. -/
def ProcessTable.reapChild (t : ProcessTable) (parentPid childPid : UInt64)
    (child : Process) (statusAddr rusage : UInt64) : ProcessTable :=
  let code := match child.exitCode with | some c => c | none => 0
  let status := waitStatusOfExit code
  let entries' := t.entries.map (fun e =>
    if e.1 == parentPid then
      let p := e.2
      let mem :=
        if statusAddr != 0 then
          p.machine.cpu.mem.write32 statusAddr status.toUInt32
        else p.machine.cpu.mem
      let mem := if rusage != 0 then zeroRusageWords mem rusage 18 else mem
      (e.1, { p with machine := { p.machine with
        cpu := { p.machine.cpu with mem := mem } } })
    else e)
  let entries'' := entries'.filter (fun e => e.1 != childPid)
  { t with entries := entries'' }

def ProcessTable.setProcessReg (t : ProcessTable) (pid : UInt64) (r : Reg) (v : UInt64) :
    ProcessTable :=
  { t with entries := t.entries.map (fun e =>
      if e.1 == pid then
        (e.1, { e.2 with machine := { e.2.machine with
          cpu := e.2.machine.cpu.setReg r v } })
      else e) }

private def wait4WakeLoop (ws : List Wait4Waiter) (t : ProcessTable)
    (remaining : List Wait4Waiter) (woken : List UInt64) : ProcessTable × List UInt64 :=
  match ws with
  | [] => ({ t with wait4Waiters := remaining }, woken)
  | w :: rest =>
      match t.findExitedChildFor? w.pid w.callerPgid w.filterPid with
      | some (childPid, child) =>
          let t' := t.reapChild w.pid childPid child w.statusAddr w.rusage
          let t'' := t'.setProcessReg w.pid (x 0) childPid
          wait4WakeLoop rest t'' remaining (woken ++ [w.pid])
      | none =>
          match t.find? w.pid with
          | some p =>
              match p.signals.nextDeliverable? with
              | some signo =>
                  let action := p.sigactionFor signo
                  let realHandler := action.handler != sigDfl && action.handler != sigIgn
                  if action.handler == sigIgn ||
                      (realHandler && (action.flags &&& saRestart) != 0) then
                    wait4WakeLoop rest t (remaining ++ [w]) woken
                  else
                    let t' := t.setProcessReg w.pid (x 0) (errnoValue eintr)
                    wait4WakeLoop rest t' remaining (woken ++ [w.pid])
              | none => wait4WakeLoop rest t (remaining ++ [w]) woken
          | none => wait4WakeLoop rest t remaining woken

/-- Complete or interrupt blocked wait4 waiters after a child exit or signal. -/
def ProcessTable.wakeWait4Waiters (t : ProcessTable) : ProcessTable × List UInt64 :=
  wait4WakeLoop t.wait4Waiters t [] []

/-- Reap an exited child and encode its wait status into the parent's memory.
    `options` supports WNOHANG; blocking wait4 enqueues a waiter and returns 0
    until woken by child exit or an unblocked signal (EINTR). -/
def ProcessTable.wait4 (t : ProcessTable) (parentPid filterPid statusAddr options rusage : UInt64) :
    ProcessTable × UInt64 :=
  let callerPgid := t.callerPgidOf parentPid
  match t.findExitedChildFor? parentPid callerPgid filterPid with
  | some (childPid, child) =>
      (t.reapChild parentPid childPid child statusAddr rusage, childPid)
  | none =>
      if t.hasMatchingChild parentPid filterPid then
        if (options &&& waitNohang) != 0 then (t, 0)
        else
          match t.find? parentPid with
          | none => (t, errnoValue esrch)
          | some p =>
              match p.signals.nextDeliverable? with
              | some signo =>
                  let action := p.sigactionFor signo
                  if action.handler != sigDfl && action.handler != sigIgn &&
                      (action.flags &&& saRestart) != 0 then
                    let waiter : Wait4Waiter :=
                      { pid := parentPid, callerPgid := callerPgid, filterPid := filterPid,
                        statusAddr := statusAddr, options := options, rusage := rusage }
                    let waiters :=
                      (t.wait4Waiters.filter (fun w => w.pid != parentPid)) ++ [waiter]
                    ({ t with wait4Waiters := waiters }, 0)
                  else if action.handler == sigIgn then
                    let waiter : Wait4Waiter :=
                      { pid := parentPid, callerPgid := callerPgid, filterPid := filterPid,
                        statusAddr := statusAddr, options := options, rusage := rusage }
                    let waiters :=
                      (t.wait4Waiters.filter (fun w => w.pid != parentPid)) ++ [waiter]
                    ({ t with wait4Waiters := waiters }, 0)
                  else (t, errnoValue eintr)
              | none =>
                  let waiter : Wait4Waiter :=
                    { pid := parentPid, callerPgid := callerPgid, filterPid := filterPid,
                      statusAddr := statusAddr, options := options, rusage := rusage }
                  let waiters :=
                    (t.wait4Waiters.filter (fun w => w.pid != parentPid)) ++ [waiter]
                  ({ t with wait4Waiters := waiters }, 0)
      else (t, errnoValue echild)

/-- Find an exited child selected by waitid's idtype/id pair. -/
def ProcessTable.findExitedWaitidChildFor? (t : ProcessTable) (parentPid idtype selectId : UInt64) :
    Option (UInt64 × Process) :=
  t.entries.find? (fun e =>
    e.2.parentPid == parentPid &&
    waitidMatches idtype selectId e.1 e.2.pgid &&
    match e.2.exitCode with | some _ => true | none => false)

def ProcessTable.hasMatchingWaitidChild (t : ProcessTable) (parentPid idtype selectId : UInt64) : Bool :=
  t.entries.any (fun e =>
    e.2.parentPid == parentPid && waitidMatches idtype selectId e.1 e.2.pgid)

/-- Complete waitid for one exited child: write its siginfo/rusage and reap it
    unless WNOWAIT was requested. -/
def ProcessTable.completeWaitidFor (t : ProcessTable) (parentPid childPid : UInt64)
    (child : Process) (infop options rusage : UInt64) : ProcessTable :=
  let code := match child.exitCode with | some c => c | none => 0
  let entries' := t.entries.map (fun e =>
    if e.1 == parentPid then
      let p := e.2
      let mem := writeChildExitSiginfo p.machine.cpu.mem infop childPid code
      let mem := if rusage != 0 then zeroRusageWords mem rusage 18 else mem
      (e.1, { p with machine := { p.machine with
        cpu := { p.machine.cpu with mem := mem } } })
    else e)
  let entries'' :=
    if (options &&& waitNowait) != 0 then entries'
    else entries'.filter (fun e => e.1 != childPid)
  { t with entries := entries'' }

private def waitidWakeLoop (ws : List WaitidWaiter) (t : ProcessTable)
    (remaining : List WaitidWaiter) (woken : List UInt64) : ProcessTable × List UInt64 :=
  match ws with
  | [] => ({ t with waitidWaiters := remaining }, woken)
  | w :: rest =>
      match t.findExitedWaitidChildFor? w.pid w.idtype w.selectId with
      | some (childPid, child) =>
          let t' := t.completeWaitidFor w.pid childPid child w.infop w.options w.rusage
          let t'' := t'.setProcessReg w.pid (x 0) 0
          waitidWakeLoop rest t'' remaining (woken ++ [w.pid])
      | none =>
          match t.find? w.pid with
          | some p =>
              match p.signals.nextDeliverable? with
              | some signo =>
                  let action := p.sigactionFor signo
                  let realHandler := action.handler != sigDfl && action.handler != sigIgn
                  if action.handler == sigIgn ||
                      (realHandler && (action.flags &&& saRestart) != 0) then
                    waitidWakeLoop rest t (remaining ++ [w]) woken
                  else
                    let t' := t.setProcessReg w.pid (x 0) (errnoValue eintr)
                    waitidWakeLoop rest t' remaining (woken ++ [w.pid])
              | none => waitidWakeLoop rest t (remaining ++ [w]) woken
          | none => waitidWakeLoop rest t remaining woken

/-- Complete or interrupt blocked waitid waiters after a child exit or signal. -/
def ProcessTable.wakeWaitidWaiters (t : ProcessTable) : ProcessTable × List UInt64 :=
  waitidWakeLoop t.waitidWaiters t [] []

/-- Linux waitid: select an exited child via P_ALL/P_PID/P_PGID, write its
    siginfo (and zero rusage), optionally leave it waitable with WNOWAIT,
    or block until an event or signal. Returns 0 on event/no-event. -/
def ProcessTable.waitid (t : ProcessTable) (parentPid idtype selectId infop options rusage : UInt64) :
    ProcessTable × UInt64 :=
  match waitidArgError? idtype selectId infop options with
  | some err => (t, errnoValue err)
  | none =>
      match t.findExitedWaitidChildFor? parentPid idtype selectId with
      | some (childPid, child) =>
          (t.completeWaitidFor parentPid childPid child infop options rusage, 0)
      | none =>
          if t.hasMatchingWaitidChild parentPid idtype selectId then
            if (options &&& waitNohang) != 0 then
              match t.find? parentPid with
              | none => (t, errnoValue esrch)
              | some p =>
                  let mem := clearSiginfo p.machine.cpu.mem infop
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem } } }
                  let entries' := t.entries.map (fun e =>
                    if e.1 == parentPid then (e.1, p') else e)
                  ({ t with entries := entries' }, 0)
            else
              match t.find? parentPid with
              | none => (t, errnoValue esrch)
              | some p =>
                  let waiter : WaitidWaiter :=
                    { pid := parentPid, idtype := idtype, selectId := selectId,
                      infop := infop, options := options, rusage := rusage }
                  let waiters :=
                    (t.waitidWaiters.filter (fun w => w.pid != parentPid)) ++ [waiter]
                  match p.signals.nextDeliverable? with
                  | some signo =>
                      let action := p.sigactionFor signo
                      if action.handler != sigDfl && action.handler != sigIgn &&
                          (action.flags &&& saRestart) != 0 then
                        ({ t with waitidWaiters := waiters }, 0)
                      else if action.handler == sigIgn then
                        ({ t with waitidWaiters := waiters }, 0)
                      else (t, errnoValue eintr)
                  | none => ({ t with waitidWaiters := waiters }, 0)
          else (t, errnoValue echild)

def ProcessTable.setPgid (t : ProcessTable) (callerPid pidArg pgidArg : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then callerPid else pidArg
  match t.find? callerPid, t.find? targetPid with
  | none, _ => (t, errnoValue esrch)
  | _, none => (t, errnoValue esrch)
  | some caller, some target =>
      if target.pid == target.sid then (t, errnoValue eperm)
      else if target.pid != callerPid && target.parentPid != callerPid then
        (t, errnoValue eperm)
      else if target.sid != caller.sid then (t, errnoValue eperm)
      else
        let newPgid := if pgidArg == 0 then target.pid else pgidArg
        let groupExists := newPgid == target.pid ||
          t.entries.any (fun e => e.2.sid == target.sid && e.2.pgid == newPgid)
        if !groupExists then (t, errnoValue einval)
        else
          let entries' := t.entries.map (fun e =>
            if e.1 == targetPid then (e.1, { e.2 with pgid := newPgid }) else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.getPgid (t : ProcessTable) (callerPid pidArg : UInt64) : UInt64 :=
  let targetPid := if pidArg == 0 then callerPid else pidArg
  match t.find? targetPid with
  | some target => target.pgid
  | none => errnoValue esrch

def ProcessTable.getSid (t : ProcessTable) (callerPid pidArg : UInt64) : UInt64 :=
  let targetPid := if pidArg == 0 then callerPid else pidArg
  match t.find? targetPid with
  | some target => target.sid
  | none => errnoValue esrch

def ProcessTable.setSid (t : ProcessTable) (callerPid : UInt64) : ProcessTable × UInt64 :=
  match t.find? callerPid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.pgid == p.pid then (t, errnoValue eperm)
      else
        let entries' := t.entries.map (fun e =>
          if e.1 == callerPid then
            (e.1, { e.2 with pgid := p.pid, sid := p.pid })
          else e)
        ({ t with entries := entries' }, p.pid)

/-- Resolve Linux kill(2) target processes: positive pid targets one process,
    zero targets the caller's process group, -1 targets all other processes,
    and other negative values broadcast to process group `-pid`. -/
def ProcessTable.killTargets (t : ProcessTable) (callerPid targetPid : UInt64) : List UInt64 :=
  let callerPgid := t.callerPgidOf callerPid
  if targetPid == 0 then
    (t.entries.filter (fun e => e.2.pgid == callerPgid)).map (·.1)
  else if targetPid == 0xFFFFFFFFFFFFFFFF then
    (t.entries.filter (fun e => e.1 != 1 && e.1 != callerPid)).map (·.1)
  else if isError targetPid then
    let group := 0 - targetPid
    (t.entries.filter (fun e => e.2.pgid == group)).map (·.1)
  else
    match t.find? targetPid with
    | some _ => [targetPid]
    | none => []

def ProcessTable.killSignal (t : ProcessTable) (callerPid targetPid signo : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else
    let targets := t.killTargets callerPid targetPid
    if targets.isEmpty then (t, errnoValue esrch)
    else if signo == 0 then (t, 0)
    else
      let signoNat := signo.toNat
      let entries' := t.entries.map (fun e =>
        if targets.contains e.1 then
          (e.1, { e.2 with signals := e.2.signals.raise signoNat })
        else e)
      ({ t with entries := entries' }, 0)

def Process.permAllows (p : Process) (perms : UInt32) (want : UInt32) : Bool :=
  dacPermAllows 0 0 perms p.fsuid p.fsgid p.groups want

def ProcessTable.modeOf (t : ProcessTable) (path : String) (isDir : Bool) : UInt32 :=
  match t.modes.find? (fun e => e.1 == path) with
  | some e => e.2 &&& statPermMask
  | none => if isDir then defaultDirPerm else defaultFilePerm

def ProcessTable.ownerOf (t : ProcessTable) (path : String) : UInt64 × UInt64 :=
  match t.owners.find? (fun e => e.1 == path) with
  | some e => (e.2.1, e.2.2)
  | none => (0, 0)

def ProcessTable.setOwner (t : ProcessTable) (path : String) (uid gid : UInt64) :
    ProcessTable :=
  { t with owners := (t.owners.filter (fun e => e.1 != path)) ++ [(path, uid, gid)] }

def ProcessTable.permAllowsMode (t : ProcessTable) (p : Process) (ownerPath : String)
    (perms : UInt32) (want : UInt32) : Bool :=
  let (ou, og) := t.ownerOf ownerPath
  dacPermAllows ou og perms p.fsuid p.fsgid p.groups want

def ProcessTable.permAllowsAt (t : ProcessTable) (p : Process) (path : String)
    (isDir : Bool) (want : UInt32) : Bool :=
  t.permAllowsMode p path (t.modeOf path isDir) want

def ProcessTable.setMode (t : ProcessTable) (path : String) (perms : UInt32) :
    ProcessTable :=
  let m := perms &&& statPermMask
  { t with modes := (t.modes.filter (fun e => e.1 != path)) ++ [(path, m)] }

def ProcessTable.fsFind? (t : ProcessTable) (path : String) : Option (List UInt8) :=
  (t.filesystem.find? (fun e => e.1 == path)).map (·.2)

def ProcessTable.fsSet (t : ProcessTable) (path : String) (content : List UInt8) : ProcessTable :=
  { t with filesystem := (t.filesystem.filter (fun e => e.1 != path)) ++ [(path, content)] }

private def loadExecFromTable (t : ProcessTable) (path : String) (argv : List String) :
    Nat → Except UInt64 (Arm64User.Elf.Image × List String)
  | 0 => .error eloop
  | fuel + 1 =>
      let resolved := resolveSymlinkPath t.symlinks path
      match t.fsFind? resolved with
      | none => .error enoent
      | some bytes =>
          let data := ByteArray.mk bytes.toArray
          match parseShebangBytes data with
          | some (interp, optArg) =>
              let argv' := shebangArgv interp optArg path argv
              loadExecFromTable t interp argv' fuel
          | none =>
              match Arm64User.Elf.load data with
              | .ok img => .ok (img, argv)
              | .error _ => .error enoexec

/-- Execute a modeled file path, handling ELF images and recursive shebang
    scripts with Linux argv rewriting. Returns the Linux errno on failure. -/
def ProcessTable.execvePathResolved (t : ProcessTable) (pid : UInt64) (resolved : String)
    (argv envp : List String) : Except UInt64 ProcessTable :=
  match t.find? pid with
  | none => .error esrch
  | some p =>
      match loadExecFromTable t resolved argv (shebangRecursionLimit + 1) with
      | .error err => .error err
      | .ok (image, finalArgv) =>
          let entries' := t.entries.map (fun e =>
            if e.1 == pid then (e.1, p.execve image finalArgv envp) else e)
          .ok { t with entries := entries' }

def ProcessTable.execvePath (t : ProcessTable) (pid : UInt64) (path : String)
    (argv envp : List String) : Except UInt64 ProcessTable :=
  match t.find? pid with
  | none => .error esrch
  | some p => t.execvePathResolved pid (resolvePathWithCwd p.cwd path) argv envp

def ProcessTable.execveSyscall (t : ProcessTable) (pid pathPtr argvPtr envpPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if pathPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let argv := readStringVectorAt p.machine.cpu.mem argvPtr
            let envp := readStringVectorAt p.machine.cpu.mem envpPtr
            match t.execvePath pid raw argv envp with
            | .ok t' => (t', 0)
            | .error e => (t, errnoValue e)

def ProcessTable.isDirPath (t : ProcessTable) (path : String) : Bool :=
  let p := stripTrailingSlash path
  p == "." || p == "/" || t.directories.contains p

def ProcessTable.pathExists (t : ProcessTable) (path : String) : Bool :=
  (t.fsFind? path).isSome || t.isDirPath path ||
    (t.symlinks.find? (fun e => e.1 == path)).isSome

def ProcessTable.parentDirExists (t : ProcessTable) (path : String) : Bool :=
  let parent := pathParent path
  parent == "" || t.isDirPath parent

def ProcessTable.isSymlinkPath (t : ProcessTable) (path : String) : Bool :=
  (t.symlinks.find? (fun e => e.1 == path)).isSome

inductive PathKind where
  | file
  | dir
  | symlink
deriving DecidableEq, Repr, Inhabited

def ProcessTable.pathKind? (t : ProcessTable) (path : String) : Option PathKind :=
  if t.isDirPath path then some .dir
  else if t.isSymlinkPath path then some .symlink
  else if (t.fsFind? path).isSome then some .file
  else none

private def dropPathPrefix (path pfx : String) : String :=
  let bytes := path.toUTF8.toList.drop (pfx.toUTF8.toList.length)
  String.fromUTF8! (ByteArray.mk bytes.toArray)

private def renameRemapPath (oldPath newPath path : String) : String :=
  if path == oldPath then newPath
  else if path.startsWith (oldPath ++ "/") then
    newPath ++ "/" ++ dropPathPrefix path (oldPath ++ "/")
  else path

private def renameExchangeRemapPath (a b path : String) : String :=
  if path == a then b
  else if path.startsWith (a ++ "/") then
    b ++ "/" ++ dropPathPrefix path (a ++ "/")
  else if path == b then a
  else if path.startsWith (b ++ "/") then
    a ++ "/" ++ dropPathPrefix path (b ++ "/")
  else path

private def ProcessTable.dirPathNonEmpty (t : ProcessTable) (path : String) : Bool :=
  let pfx := path ++ "/"
  t.filesystem.any (fun e => e.1.startsWith pfx) ||
  t.directories.any (fun d => d != path && d.startsWith pfx) ||
  t.symlinks.any (fun e => e.1.startsWith pfx)

private def ProcessTable.applyPathRemap (t : ProcessTable) (f : String → String) :
    ProcessTable :=
  let entries' := t.entries.map (fun e =>
    let p := e.2
    let mappings := p.fileMappings.map (fun m => { m with filePath := f m.filePath })
    (e.1, { p with fileMappings := mappings }))
  let openFiles' := t.openFiles.map (fun e =>
    (e.1, { e.2 with path := f e.2.path }))
  let inotifies' := t.inotifies.map (fun e =>
    (e.1, { e.2 with watches := e.2.watches.map (fun w => { w with path := f w.path }) }))
  { t with
      filesystem := t.filesystem.map (fun e => (f e.1, e.2)),
      directories := t.directories.map f,
      symlinks := t.symlinks.map (fun e => (f e.1, e.2)),
      modes := t.modes.map (fun e => (f e.1, e.2)),
      xattrs := t.xattrs.map (fun e => (f e.1, e.2)),
      owners := t.owners.map (fun e => (f e.1, e.2.1, e.2.2)),
      inotifies := inotifies',
      openFiles := openFiles',
      entries := entries' }

private def ProcessTable.removePathExact (t : ProcessTable) (path : String) : ProcessTable :=
  { t with
      filesystem := t.filesystem.filter (fun e => e.1 != path),
      directories := t.directories.filter (fun d => d != path),
      symlinks := t.symlinks.filter (fun e => e.1 != path),
      modes := t.modes.filter (fun e => e.1 != path),
      xattrs := t.xattrs.filter (fun e => e.1 != path),
      owners := t.owners.filter (fun e => e.1 != path) }

private def xattrAttrsOf (t : ProcessTable) (path : String) : List (String × List UInt8) :=
  match t.xattrs.find? (fun e => e.1 == path) with
  | some e => e.2
  | none => []

private def xattrGetValue? (t : ProcessTable) (path name : String) : Option (List UInt8) :=
  (xattrAttrsOf t path).find? (fun e => e.1 == name) |>.map (·.2)

private def xattrSetCore (t : ProcessTable) (path name : String) (value : List UInt8)
    (flags : UInt64) : ProcessTable × UInt64 :=
  let attrs := xattrAttrsOf t path
  let present := (attrs.find? (fun e => e.1 == name)).isSome
  if (flags &&& ~~~xattrSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if flags == xattrCreate && present then (t, errnoValue eexist)
  else if flags == xattrReplace && !present then (t, errnoValue enodata)
  else
    let attrs' := (attrs.filter (fun e => e.1 != name)) ++ [(name, value)]
    let xs' := (t.xattrs.filter (fun e => e.1 != path)) ++ [(path, attrs')]
    ({ t with xattrs := xs' }, 0)

private def xattrRemoveCore (t : ProcessTable) (path name : String) : ProcessTable × UInt64 :=
  let attrs := xattrAttrsOf t path
  if (attrs.find? (fun e => e.1 == name)).isNone then (t, errnoValue enodata)
  else
    let attrs' := attrs.filter (fun e => e.1 != name)
    let xs' :=
      if attrs'.isEmpty then t.xattrs.filter (fun e => e.1 != path)
      else (t.xattrs.filter (fun e => e.1 != path)) ++ [(path, attrs')]
    ({ t with xattrs := xs' }, 0)

private def xattrGetCore (t : ProcessTable) (p : Process) (path name : String)
    (valuePtr size : UInt64) : ProcessTable × UInt64 :=
  match xattrGetValue? t path name with
  | none => (t, errnoValue enodata)
  | some bytes =>
      if size == 0 then (t, UInt64.ofNat bytes.length)
      else if valuePtr == 0 then (t, errnoValue efault)
      else if size.toNat < bytes.length then (t, errnoValue erange)
      else
        let mem := fdWriteBytesAt p.machine.cpu.mem valuePtr bytes
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == p.pid then (e.1, p') else e)
        ({ t with entries := entries' }, UInt64.ofNat bytes.length)

private def xattrListCore (t : ProcessTable) (p : Process) (path : String)
    (listPtr size : UInt64) : ProcessTable × UInt64 :=
  let names := (xattrAttrsOf t path).map (·.1)
  let bytes := names.foldl (fun acc n => acc ++ n.toUTF8.toList ++ [0]) []
  if size == 0 then (t, UInt64.ofNat bytes.length)
  else if listPtr == 0 then (t, errnoValue efault)
  else if size.toNat < bytes.length then (t, errnoValue erange)
  else
    let mem := fdWriteBytesAt p.machine.cpu.mem listPtr bytes
    let p' := { p with machine := { p.machine with
      cpu := { p.machine.cpu with mem := mem } } }
    let entries' := t.entries.map (fun e => if e.1 == p.pid then (e.1, p') else e)
    ({ t with entries := entries' }, UInt64.ofNat bytes.length)

private def xattrResolvePath (t : ProcessTable) (p : Process) (raw : String) (follow : Bool) :
    String :=
  if follow then resolvePathFollow p.cwd t.symlinks raw
  else stripTrailingSlash (resolvePathWithCwd p.cwd raw)

private def xattrReadValue (mem : Memory) (valuePtr size : UInt64) : List UInt8 :=
  if size == 0 then [] else
    (List.range size.toNat).map (fun i => mem.read8 (valuePtr + UInt64.ofNat i))

private def xattrNameValid (name : String) : Bool :=
  name != "" && name.toUTF8.toList.length <= xattrNameMaxLen

private def ProcessTable.setxattrPathCore (t : ProcessTable) (p : Process)
    (pathPtr namePtr valuePtr size flags : UInt64) (follow : Bool) : ProcessTable × UInt64 :=
  let mem := p.machine.cpu.mem
  if pathPtr == 0 || namePtr == 0 then (t, errnoValue efault)
  else if size > UInt64.ofNat xattrValueMaxLen then (t, errnoValue e2big)
  else if valuePtr == 0 && size != 0 then (t, errnoValue efault)
  else
    match readCStringAt mem pathPtr, readCStringAt mem namePtr with
    | none, _ | _, none => (t, errnoValue efault)
    | some raw, some name =>
        if !xattrNameValid name then (t, errnoValue erange)
        else
          let path := xattrResolvePath t p raw follow
          if !t.pathExists path then (t, errnoValue enoent)
          else
            let value := xattrReadValue mem valuePtr size
            xattrSetCore t path name value flags

private def ProcessTable.getxattrPathCore (t : ProcessTable) (p : Process)
    (pathPtr namePtr valuePtr size : UInt64) (follow : Bool) : ProcessTable × UInt64 :=
  let mem := p.machine.cpu.mem
  if pathPtr == 0 || namePtr == 0 then (t, errnoValue efault)
  else
    match readCStringAt mem pathPtr, readCStringAt mem namePtr with
    | none, _ | _, none => (t, errnoValue efault)
    | some raw, some name =>
        if !xattrNameValid name then (t, errnoValue erange)
        else
          let path := xattrResolvePath t p raw follow
          if !t.pathExists path then (t, errnoValue enoent)
          else xattrGetCore t p path name valuePtr size

private def ProcessTable.listxattrPathCore (t : ProcessTable) (p : Process)
    (pathPtr listPtr size : UInt64) (follow : Bool) : ProcessTable × UInt64 :=
  let mem := p.machine.cpu.mem
  if pathPtr == 0 then (t, errnoValue efault)
  else
    match readCStringAt mem pathPtr with
    | none => (t, errnoValue efault)
    | some raw =>
        let path := xattrResolvePath t p raw follow
        if !t.pathExists path then (t, errnoValue enoent)
        else xattrListCore t p path listPtr size

private def ProcessTable.removexattrPathCore (t : ProcessTable) (p : Process)
    (pathPtr namePtr : UInt64) (follow : Bool) : ProcessTable × UInt64 :=
  let mem := p.machine.cpu.mem
  if pathPtr == 0 || namePtr == 0 then (t, errnoValue efault)
  else
    match readCStringAt mem pathPtr, readCStringAt mem namePtr with
    | none, _ | _, none => (t, errnoValue efault)
    | some raw, some name =>
        if !xattrNameValid name then (t, errnoValue erange)
        else
          let path := xattrResolvePath t p raw follow
          if !t.pathExists path then (t, errnoValue enoent)
          else xattrRemoveCore t path name

def ProcessTable.setxattrSyscall (t : ProcessTable) (pid pathPtr namePtr valuePtr size flags : UInt64)
    (follow : Bool) : ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.setxattrPathCore p pathPtr namePtr valuePtr size flags follow

def ProcessTable.getxattrSyscall (t : ProcessTable) (pid pathPtr namePtr valuePtr size : UInt64)
    (follow : Bool) : ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.getxattrPathCore p pathPtr namePtr valuePtr size follow

def ProcessTable.listxattrSyscall (t : ProcessTable) (pid pathPtr listPtr size : UInt64)
    (follow : Bool) : ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.listxattrPathCore p pathPtr listPtr size follow

def ProcessTable.removexattrSyscall (t : ProcessTable) (pid pathPtr namePtr : UInt64)
    (follow : Bool) : ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.removexattrPathCore p pathPtr namePtr follow

def ProcessTable.fsetxattrSyscall (t : ProcessTable) (pid fd namePtr valuePtr size flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  let mem := p.machine.cpu.mem
                  if namePtr == 0 then (t, errnoValue efault)
                  else if size > UInt64.ofNat xattrValueMaxLen then (t, errnoValue e2big)
                  else if valuePtr == 0 && size != 0 then (t, errnoValue efault)
                  else
                    match readCStringAt mem namePtr with
                    | none => (t, errnoValue efault)
                    | some name =>
                        if !xattrNameValid name then (t, errnoValue erange)
                        else
                          let value := xattrReadValue mem valuePtr size
                          xattrSetCore t desc.path name value flags
          | _ => (t, errnoValue ebadf)

def ProcessTable.fgetxattrSyscall (t : ProcessTable) (pid fd namePtr valuePtr size : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  let mem := p.machine.cpu.mem
                  if namePtr == 0 then (t, errnoValue efault)
                  else
                    match readCStringAt mem namePtr with
                    | none => (t, errnoValue efault)
                    | some name =>
                        if !xattrNameValid name then (t, errnoValue erange)
                        else xattrGetCore t p desc.path name valuePtr size
          | _ => (t, errnoValue ebadf)

def ProcessTable.flistxattrSyscall (t : ProcessTable) (pid fd listPtr size : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc => xattrListCore t p desc.path listPtr size
          | _ => (t, errnoValue ebadf)

def ProcessTable.fremovexattrSyscall (t : ProcessTable) (pid fd namePtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  let mem := p.machine.cpu.mem
                  if namePtr == 0 then (t, errnoValue efault)
                  else
                    match readCStringAt mem namePtr with
                    | none => (t, errnoValue efault)
                    | some name =>
                        if !xattrNameValid name then (t, errnoValue erange)
                        else xattrRemoveCore t desc.path name
          | _ => (t, errnoValue ebadf)

def ProcessTable.renameatSyscall (t : ProcessTable) (pid olddirfd oldPathPtr
    newdirfd newPathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := olddirfd
  let _ := newdirfd
  if (flags &&& ~~~renameSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if (flags &&& renameNoreplace) != 0 && (flags &&& renameExchange) != 0 then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if oldPathPtr == 0 || newPathPtr == 0 then (t, errnoValue efault)
        else
        match readCStringAt p.machine.cpu.mem oldPathPtr,
              readCStringAt p.machine.cpu.mem newPathPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some oldRaw, some newRaw =>
            let oldPath := stripTrailingSlash (resolvePathWithCwd p.cwd oldRaw)
            let newPath := stripTrailingSlash (resolvePathWithCwd p.cwd newRaw)
            if oldPath == "" || newPath == "" then (t, errnoValue enoent)
            else if oldPath == "/" || newPath == "/" ||
                oldPath == "." || newPath == "." then (t, errnoValue ebusy)
            else
              match t.pathKind? oldPath with
              | none => (t, errnoValue enoent)
              | some oldKind =>
                  if oldPath == newPath then
                    if (flags &&& renameNoreplace) != 0 then (t, errnoValue eexist)
                    else (t, 0)
                  else if oldKind == .dir && newPath.startsWith (oldPath ++ "/") then
                    (t, errnoValue einval)
                  else if !t.parentDirExists newPath then (t, errnoValue enoent)
                  else
                    match t.pathKind? newPath with
                    | some newKind =>
                        if (flags &&& renameNoreplace) != 0 then (t, errnoValue eexist)
                        else if (flags &&& renameExchange) != 0 then
                          if newPath.startsWith (oldPath ++ "/") ||
                              oldPath.startsWith (newPath ++ "/") then
                            (t, errnoValue einval)
                          else
                            let remap := renameExchangeRemapPath oldPath newPath
                            let tE := t.renameNotify oldPath newPath (oldKind == .dir)
                            (tE.applyPathRemap remap, 0)
                        else if oldKind == .dir && newKind != .dir then
                          (t, errnoValue enotdir)
                        else if oldKind != .dir && newKind == .dir then
                          (t, errnoValue eisdir)
                        else if newKind == .dir && t.dirPathNonEmpty newPath then
                          (t, errnoValue enotempty)
                        else
                          let t1 := t.removePathExact newPath
                          let t1 := t1.renameNotify oldPath newPath (oldKind == .dir)
                          (t1.applyPathRemap (renameRemapPath oldPath newPath), 0)
                    | none =>
                        if (flags &&& renameExchange) != 0 then (t, errnoValue enoent)
                        else
                          let t1 := t.renameNotify oldPath newPath (oldKind == .dir)
                          (t1.applyPathRemap (renameRemapPath oldPath newPath), 0)

def ProcessTable.dirEntries (t : ProcessTable) (dirPath : String) : List (String × UInt8) :=
  let p := stripTrailingSlash dirPath
  let norm := if p == "." || p == "/" then "" else p
  let files := t.filesystem.filter (fun e => pathParent e.1 == norm)
    |>.map (fun e => (pathBaseName e.1, dtReg))
  let dirs := t.directories.filter (fun d => pathParent d == norm)
    |>.map (fun d => (pathBaseName d, dtDir))
  let links := t.symlinks.filter (fun e => pathParent e.1 == norm)
    |>.map (fun e => (pathBaseName e.1, dtLnk))
  [(".", dtDir), ("..", dtDir)] ++ files ++ dirs ++ links

private def packDirEntries (mem : Memory) (base : UInt64) (count : Nat)
    (entries : List (String × UInt8)) (startIdx : Nat) (idx : Nat) (written : Nat) :
    Memory × Nat × Nat :=
  match entries with
  | [] => (mem, written, idx)
  | (name, dtype) :: rest =>
      let reclen := direntReclen name
      if written + reclen > count then (mem, written, idx)
      else
        let ino := if name == "." then 1 else if name == ".." then 2 else 100 + idx
        let mem := writeDirent64 mem (base + UInt64.ofNat written)
          (UInt64.ofNat ino) (UInt64.ofNat (startIdx + idx + 1)) reclen dtype name
        packDirEntries mem base count rest startIdx (idx + 1) (written + reclen)

def ProcessTable.mkdiratSyscall (t : ProcessTable) (pid dirfd pathPtr mode : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
          if path == "" then (t, errnoValue enoent)
          else if t.pathExists path then (t, errnoValue eexist)
          else if !t.parentDirExists path then (t, errnoValue enoent)
          else
            let parent := pathParent path
            if !t.permAllowsAt p parent true (permWrite ||| permExec) then
              (t, errnoValue eacces)
            else
              let perms := (mode.toUInt32 &&& statPermMask) &&&
                ~~~((p.umask.toUInt32) &&& statPermMask)
              let t1 := t.setMode path perms
              let t1 := t1.inotifyNotifyChild path (inCreate ||| inIsdir) 0
              ({ t1 with directories := t1.directories ++ [path] }, 0)

def ProcessTable.unlinkatSyscall (t : ProcessTable) (pid dirfd pathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  if flags != 0 && flags != atRemoveDir then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if t.directories.contains path then
              if flags != atRemoveDir then (t, errnoValue eisdir)
              else
                let dirPrefix := path ++ "/"
                let nonempty :=
                  t.filesystem.any (fun e => e.1.startsWith dirPrefix) ||
                  t.directories.any (fun d => d != path && d.startsWith dirPrefix) ||
                  t.symlinks.any (fun e => e.1.startsWith dirPrefix)
                if nonempty then (t, errnoValue enotempty)
                else
                  let t1 := t.inotifyNotifyDelete path true
                  ({ t1 with
                    directories := t1.directories.filter (fun d => d != path),
                    modes := t1.modes.filter (fun e => e.1 != path) }, 0)
            else if t.isSymlinkPath path then
              if flags == atRemoveDir then (t, errnoValue enotdir)
              else
                let t1 := t.inotifyNotifyDelete path false
                ({ t1 with symlinks := t1.symlinks.filter (fun e => e.1 != path),
                           modes := t1.modes.filter (fun e => e.1 != path) }, 0)
            else if (t.fsFind? path).isSome then
              if flags == atRemoveDir then (t, errnoValue enotdir)
              else
                let t1 := t.inotifyNotifyDelete path false
                ({ t1 with filesystem := t1.filesystem.filter (fun e => e.1 != path),
                           modes := t1.modes.filter (fun e => e.1 != path) }, 0)
            else (t, errnoValue enoent)

def ProcessTable.symlinkatSyscall (t : ProcessTable) (pid targetPtr newdirfd linkPtr : UInt64) :
    ProcessTable × UInt64 :=
  let _ := newdirfd
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem targetPtr,
            readCStringAt p.machine.cpu.mem linkPtr with
      | none, _ => (t, errnoValue efault)
      | _, none => (t, errnoValue efault)
      | some target, some raw =>
          let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
          if target == "" then (t, errnoValue enoent)
          else if path == "" then (t, errnoValue enoent)
          else if t.pathExists path then (t, errnoValue eexist)
          else if !t.parentDirExists path then (t, errnoValue enoent)
          else ({ t with symlinks := t.symlinks ++ [(path, target)] }, 0)

def ProcessTable.readlinkatSyscall (t : ProcessTable) (pid dirfd pathPtr buf bufsiz : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
          match t.symlinks.find? (fun e => e.1 == path) with
          | some (_, target) =>
              if bufsiz > 0 && buf == 0 then (t, errnoValue efault)
              else
                let bytes := target.toUTF8.toList
                let n := min bufsiz.toNat bytes.length
                let data := bytes.take n
                let mem := fdWriteBytesAt p.machine.cpu.mem buf data
                let p' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, UInt64.ofNat n)
          | none =>
              if t.pathExists path then (t, errnoValue einval)
              else (t, errnoValue enoent)

def ProcessTable.getdents64Syscall (t : ProcessTable) (pid fd dirp count : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !desc.isDir then (t, errnoValue enotdir)
                  else
                    let countNat := min count.toNat 16_777_216
                    let all := t.dirEntries desc.path
                    let remaining := all.drop desc.offset
                    match remaining with
                    | [] => (t, 0)
                    | (firstName, _) :: _ =>
                        if countNat < direntReclen firstName then (t, errnoValue einval)
                        else
                          let (mem, written, newIdx) :=
                            packDirEntries p.machine.cpu.mem dirp countNat remaining desc.offset 0 0
                          let desc' := { desc with offset := desc.offset + newIdx }
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := t.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          ({ t with entries := entries', openFiles := t.openFiles.setEntry fileId desc' }, UInt64.ofNat written)
          | _ => (t, errnoValue enotdir)

private def writeMappingBack (mem : Memory) (fs : List (String × List UInt8))
    (m : FileMapping) (uStart uEnd : UInt64) : List (String × List UInt8) :=
  if !m.shared then fs else
    let rStart := m.start
    let rEnd := rStart + UInt64.ofNat m.size
    let oStart := if rStart > uStart then rStart else uStart
    let oEnd := if rEnd < uEnd then rEnd else uEnd
    if oStart >= oEnd then fs else
      let delta := (oStart - rStart).toNat
      let fileAvail := if delta >= m.fileLen then 0 else m.fileLen - delta
      let overlapAvail := (oEnd - oStart).toNat
      let avail := if overlapAvail > fileAvail then fileAvail else overlapAvail
      if avail == 0 then fs else
        let bytes := fdReadBytesAt mem oStart avail
        let startInFile := m.fileOffset + delta
        match fs.find? (fun e => e.1 == m.filePath) with
        | some (_, content) =>
            (fs.filter (fun e => e.1 != m.filePath)) ++
              [(m.filePath, writeListAt content startInFile bytes)]
        | none => fs

private def flushAllSharedMappings (p : Process) (fs : List (String × List UInt8)) :
    List (String × List UInt8) :=
  p.fileMappings.foldl (fun fs (m : FileMapping) =>
    writeMappingBack p.machine.cpu.mem fs m m.start (m.start + UInt64.ofNat m.size)) fs

private def flushSharedMappingsPath (p : Process) (path : String)
    (fs : List (String × List UInt8)) : List (String × List UInt8) :=
  p.fileMappings.foldl (fun fs (m : FileMapping) =>
    if m.filePath == path then
      writeMappingBack p.machine.cpu.mem fs m m.start (m.start + UInt64.ofNat m.size)
    else fs) fs

def ProcessTable.mincoreSyscall (t : ProcessTable) (pid addr len vec : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (addr &&& 0xFFF) != 0 then (t, errnoValue einval)
      else if len == 0 then (t, 0)
      else if vec == 0 then (t, errnoValue efault)
      else if len > mincoreMaxLen then (t, errnoValue enomem)
      else
        let pages := ((len + (mincorePageSize - 1)) / mincorePageSize).toNat
        let mem := fdWriteBytesAt p.machine.cpu.mem vec (List.replicate pages 1)
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e =>
          if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def zeroMemRange (mem : Memory) (addr : UInt64) (count : Nat) : Memory :=
  (List.range count).foldl (fun m i =>
    m.write8 (addr + UInt64.ofNat i) 0) mem

def copyMemRange (src dst : Memory) (srcAddr dstAddr : UInt64) (count : Nat) : Memory :=
  (List.range count).foldl (fun m i =>
    m.write8 (dstAddr + UInt64.ofNat i)
      (src.read8 (srcAddr + UInt64.ofNat i))) dst

def ProcessTable.mremapSyscall (t : ProcessTable) (pid oldAddr oldSize newSize flags newAddr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (oldAddr &&& 0xFFF) != 0 || oldSize == 0 || newSize == 0 then
        (t, errnoValue einval)
      else if (flags &&& ~~~mremapSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else if (flags &&& mremapFixed) != 0 && (flags &&& mremapMaymove) == 0 then
        (t, errnoValue einval)
      else if (flags &&& mremapFixed) != 0 &&
          (newAddr == 0 || (newAddr &&& 0xFFF) != 0) then
        (t, errnoValue einval)
      else if (flags &&& mremapDontunmap) != 0 &&
          ((flags &&& mremapMaymove) == 0 || oldSize != newSize) then
        (t, errnoValue einval)
      else
        let oldA := pageAlignUp oldSize
        let newA := pageAlignUp newSize
        if oldA > mremapMaxSize || newA > mremapMaxSize then
          (t, errnoValue enomem)
        else if (flags &&& mremapMaymove) == 0 then
          if newA > oldA then (t, errnoValue enomem)
          else
            let mem :=
              if newA < oldA then
                zeroMemRange p.machine.cpu.mem (oldAddr + newA) (oldA - newA).toNat
              else p.machine.cpu.mem
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries' }, oldAddr)
        else
          let base0 :=
            if (flags &&& mremapFixed) != 0 then newAddr else p.mmapNext
          let newBase :=
            if (flags &&& mremapFixed) == 0 &&
                oldAddr < base0 + newA && base0 < oldAddr + oldA then
              pageAlignUp (oldAddr + oldA)
            else base0
          if (flags &&& mremapFixed) != 0 &&
              oldAddr < newBase + newA && newBase < oldAddr + oldA then
            (t, errnoValue einval)
          else
            let copyN := (min oldA newA).toNat
            let mem0 := zeroMemRange p.machine.cpu.mem newBase newA.toNat
            let mem1 := copyMemRange p.machine.cpu.mem mem0 oldAddr newBase copyN
            let mem2 := zeroMemRange mem1 oldAddr oldA.toNat
            let next :=
              if newBase >= p.mmapNext then newBase + newA else p.mmapNext
            let machine' := { p.machine with cpu := { p.machine.cpu with mem := mem2 } }
            let p' := { p with mmapNext := next, machine := machine' }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries' }, newBase)

def ProcessTable.munmapSyscall (t : ProcessTable) (pid addr len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (addr &&& 0xFFF) != 0 || len == 0 then (t, errnoValue einval)
      else
        let size := pageAlignUp len
        let uStart := addr
        let uEnd := addr + size
        let fs := p.fileMappings.foldl (fun fs (m : FileMapping) =>
          writeMappingBack p.machine.cpu.mem fs m uStart uEnd) t.filesystem
        let mappings := p.fileMappings.flatMap (fun (m : FileMapping) =>
          let rStart := m.start
          let rEnd := rStart + UInt64.ofNat m.size
          if uEnd <= rStart || uStart >= rEnd then [m]
          else
            (if rStart < uStart then
              [{ m with size := (uStart - rStart).toNat }]
             else []) ++
            (if uEnd < rEnd then
              [{ m with start := uEnd, size := (rEnd - uEnd).toNat, fileOffset := m.fileOffset + (uEnd - rStart).toNat }]
             else []))
        let p' := { p with fileMappings := mappings }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries', filesystem := fs }, 0)

def ProcessTable.msyncSyscall (t : ProcessTable) (pid addr len flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (addr &&& 0xFFF) != 0 ||
          (flags &&& ~~~msyncSupportedFlagsMask) != 0 ||
          ((flags &&& msAsync) != 0 && (flags &&& msSync) != 0) then
        (t, errnoValue einval)
      else
        let size := pageAlignUp len
        let uStart := addr
        let uEnd := addr + size
        let fs := p.fileMappings.foldl (fun fs m =>
          writeMappingBack p.machine.cpu.mem fs m uStart uEnd) t.filesystem
        ({ t with filesystem := fs }, 0)

def applyMadviseIovecs (iovMem : Memory) (iovAddr : UInt64) (idx left : Nat)
    (targetMem : Memory) (doZero : Bool) : Memory :=
  match left with
  | 0 => targetMem
  | n + 1 =>
      let base := iovMem.read64 (iovAddr + UInt64.ofNat (idx * iovSizeBytes))
      let len := (iovMem.read64 (iovAddr + UInt64.ofNat (idx * iovSizeBytes + 8))).toNat
      let targetMem' := if doZero then zeroMemRange targetMem base len else targetMem
      applyMadviseIovecs iovMem iovAddr (idx + 1) n targetMem' doZero

def ProcessTable.processMadviseSyscall (t : ProcessTable) (pid pidfd iov iovcnt
    advice flags : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if !processMadviseAdviceValid advice then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup pidfd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .pidfd targetPid =>
                match t.find? targetPid with
                | none => (t, errnoValue esrch)
                | some target =>
                    match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
                    | none => (t, errnoValue einval)
                    | some totalU =>
                        if totalU > madviseMaxLen then (t, errnoValue enomem)
                        else
                          let doZero := advice == madvDontneed
                          let mem' := applyMadviseIovecs p.machine.cpu.mem iov 0
                            iovcnt.toNat target.machine.cpu.mem doZero
                          let target' := { target with machine := { target.machine with
                            cpu := { target.machine.cpu with mem := mem' } } }
                          let entries' := t.entries.map (fun e =>
                            if e.1 == targetPid then (e.1, target') else e)
                          ({ t with entries := entries' }, totalU)
            | _ => (t, errnoValue ebadf)

def ProcessTable.madviseSyscall (t : ProcessTable) (pid addr len advice : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (addr &&& 0xFFF) != 0 || !madviseAdviceValid advice then
        (t, errnoValue einval)
      else if len > 16_777_216 then (t, errnoValue enomem)
      else if advice == madvDontneed || advice == madvDontneedLocked then
        let size := pageAlignUp len
        let n := size.toNat
        let mem :=
          if n == 0 then p.machine.cpu.mem
          else (List.range n).foldl (fun m i =>
            m.write8 (addr + UInt64.ofNat i) 0) p.machine.cpu.mem
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e =>
          if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)
      else (t, 0)

def ProcessTable.mlockSyscall (t : ProcessTable) (pid _addr _len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ => (t, 0)

def ProcessTable.munlockSyscall (t : ProcessTable) (pid _addr _len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ => (t, 0)

def ProcessTable.mlockallSyscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~mclSupportedFlagsMask) != 0 ||
      (flags &&& (mclCurrent ||| mclFuture)) == 0 then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some _ => (t, 0)

def ProcessTable.munlockallSyscall (t : ProcessTable) (pid : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ => (t, 0)

def ProcessTable.mlock2Syscall (t : ProcessTable) (pid _addr _len flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~mlockOnfault) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some _ => (t, 0)

def ProcessTable.flockSyscall (t : ProcessTable) (pid fd operation : UInt64) :
    ProcessTable × UInt64 :=
  let mode := operation &&& flockModeMask
  if (operation &&& ~~~flockSupportedMask) != 0 then (t, errnoValue einval)
  else if !(mode == lockSh || mode == lockEx || mode == lockUn) then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    let path := desc.path
                    if mode == lockUn then
                      ({ t with flocks := t.flocks.filter (fun e =>
                          !(e.1 == path && e.2.1 == fileId)) }, 0)
                    else
                      let conflict := t.flocks.any (fun e =>
                        e.1 == path && e.2.1 != fileId &&
                          (mode == lockEx || e.2.2 == lockEx.toNat))
                      if conflict then (t, errnoValue eagain)
                      else
                        let locks' :=
                          (t.flocks.filter (fun e =>
                            !(e.1 == path && e.2.1 == fileId))) ++
                          [(path, (fileId, mode.toNat))]
                        ({ t with flocks := locks' }, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.memfdSecretSyscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.alloc p.fdLimit (.file t.nextFileId) false with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let path : String := "secret:" ++ toString t.nextFileId
            let desc : FileDesc :=
              { path := path, offset := 0, readable := true,
                writable := true, isDir := false, statusFlags := oRdwr }
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, p') else e)
            let filesystem' := t.filesystem ++ [(path, [])]
            let openFiles' := t.openFiles.setEntry t.nextFileId desc
            ({ t with entries := entries', filesystem := filesystem', openFiles := openFiles', nextFileId := t.nextFileId + 1 }, fd)

def ProcessTable.memfdCreateSyscall (t : ProcessTable) (pid namePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let flags32 := flags &&& 0xFFFFFFFF
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if namePtr == 0 then (t, errnoValue efault)
      else if (flags32 &&& ~~~memfdSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else
        match readCStringAt p.machine.cpu.mem namePtr with
        | none => (t, errnoValue efault)
        | some name =>
            if name.toUTF8.toList.length > memfdNameMaxLen then
              (t, errnoValue einval)
            else
              let cloexec := (flags32 &&& mfdCloexec) != 0
              match p.fds.alloc p.fdLimit (.file t.nextFileId) cloexec with
              | none => (t, errnoValue emfile)
              | some (fd, fds') =>
                  let path : String := "memfd:" ++ toString t.nextFileId ++ ":" ++ name
                  let allowSealing := (flags32 &&& mfdAllowSealing) != 0
                  let desc : FileDesc :=
                    { path := path, offset := 0, readable := true,
                      writable := true, isDir := false,
                      statusFlags := oRdwr, memfd := true,
                      allowSealing := allowSealing,
                      seals := if allowSealing then 0 else fSealSeal }
                  let p' := { p with fds := fds' }
                  let entries' := t.entries.map (fun e =>
                    if e.1 == pid then (e.1, p') else e)
                  ({ t with entries := entries', filesystem := t.filesystem ++ [(path, [])], openFiles := t.openFiles.setEntry t.nextFileId desc, nextFileId := t.nextFileId + 1 }, fd)

def ProcessTable.dirfdBase (t : ProcessTable) (p : Process) (dirfd : UInt64) :
    Except UInt64 String :=
  match p.fds.lookup dirfd with
  | none => .error ebadf
  | some entry =>
      match entry.kind with
      | .file fileId =>
          match t.openFiles.lookup fileId with
          | none => .error ebadf
          | some desc => if desc.isDir then .ok desc.path else .error enotdir
      | _ => .error enotdir

def ProcessTable.execveatSyscall (t : ProcessTable) (pid dirfd pathPtr argvPtr envpPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~execveatSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if pathPtr == 0 then (t, errnoValue efault)
        else
          match readCStringAt p.machine.cpu.mem pathPtr with
          | none => (t, errnoValue efault)
          | some raw =>
              let argv := readStringVectorAt p.machine.cpu.mem argvPtr
              let envp := readStringVectorAt p.machine.cpu.mem envpPtr
              if raw == "" then
                if (flags &&& atEmptyPath) == 0 then (t, errnoValue enoent)
                else if dirfd == atFdcwd then (t, errnoValue eacces)
                else
                  match p.fds.lookup dirfd with
                  | none => (t, errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .file fileId =>
                          match t.openFiles.lookup fileId with
                          | none => (t, errnoValue ebadf)
                          | some desc =>
                              if desc.isDir then (t, errnoValue eacces)
                              else
                                match t.execvePathResolved pid desc.path argv envp with
                                | .ok t' => (t', 0)
                                | .error e => (t, errnoValue e)
                      | _ => (t, errnoValue eacces)
              else
                let baseRes : Except UInt64 String :=
                  if raw.startsWith "/" || dirfd == atFdcwd then .ok p.cwd
                  else t.dirfdBase p dirfd
                match baseRes with
                | .error e => (t, errnoValue e)
                | .ok base =>
                    if (flags &&& atSymlinkNofollow) != 0 &&
                        t.isSymlinkPath (stripTrailingSlash (resolvePathWithCwd base raw)) then
                      (t, errnoValue eloop)
                    else
                      let resolved := resolvePathFollow base t.symlinks raw
                      match t.execvePathResolved pid resolved argv envp with
                      | .ok t' => (t', 0)
                      | .error e => (t, errnoValue e)

def ProcessTable.openResolvedSyscall (t : ProcessTable) (pid : UInt64)
    (p : Process) (resolved : String) (flags mode : UInt64) :
    ProcessTable × UInt64 :=
  let access := flags &&& oAccmode
  let readable := access == oRdonly || access == oRdwr
  let writable := access == oWronly || access == oRdwr
  let required : UInt32 :=
    if access == oRdonly then permRead
    else if access == oWronly then permWrite
    else if access == oRdwr then permRead ||| permWrite
    else 0
  let cloexec := (flags &&& oCloexec) != 0
  if t.isDirPath resolved then
    if access != oRdonly then (t, errnoValue eisdir)
    else if !t.permAllowsAt p resolved true permRead then
      (t, errnoValue eacces)
    else
      match p.fds.alloc p.fdLimit (.file t.nextFileId) cloexec with
      | none => (t, errnoValue emfile)
      | some (fd, fds') =>
          let desc : FileDesc :=
            { path := resolved, offset := 0, readable := true, writable := false, isDir := true, statusFlags := oRdonly ||| oDirectory }
          let t1 := t.inotifyNotifyObject resolved inOpen
          let p' := { p with fds := fds' }
          let entries' := t1.entries.map (fun e =>
            if e.1 == pid then (e.1, p') else e)
          ({ t1 with entries := entries', openFiles := t1.openFiles ++ [(t1.nextFileId, desc)], nextFileId := t1.nextFileId + 1 }, fd)
  else if (flags &&& oDirectory) != 0 then
    if t.pathExists resolved then (t, errnoValue enotdir)
    else (t, errnoValue enoent)
  else
    match t.fsFind? resolved with
    | none =>
        if (flags &&& oCreat) == 0 then (t, errnoValue enoent)
        else
          let parent := pathParent resolved
          if !t.permAllowsAt p parent true (permWrite ||| permExec) then
            (t, errnoValue eacces)
          else
            let newPerm := (mode.toUInt32 &&& statPermMask) &&&
              ~~~((p.umask.toUInt32) &&& statPermMask)
            let t1 := t.setMode resolved newPerm
            let t1 := t1.inotifyNotifyChild resolved inCreate 0
            let t1 := t1.inotifyNotifyObject resolved inOpen
            match p.fds.alloc p.fdLimit (.file t.nextFileId) cloexec with
            | none => (t, errnoValue emfile)
            | some (fd, fds') =>
                let desc : FileDesc :=
                  { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) }
                let p' := { p with fds := fds' }
                let entries' := t1.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t1 with entries := entries', filesystem := t1.filesystem ++ [(resolved, [])], openFiles := t1.openFiles ++ [(t1.nextFileId, desc)], nextFileId := t1.nextFileId + 1 }, fd)
    | some _ =>
        if !t.permAllowsAt p resolved false required then
          (t, errnoValue eacces)
        else if (flags &&& oTrunc) != 0 && !writable then (t, errnoValue eacces)
        else
          match p.fds.alloc p.fdLimit (.file t.nextFileId) cloexec with
          | none => (t, errnoValue emfile)
          | some (fd, fds') =>
              let desc : FileDesc :=
                { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) }
              let tOpen := t.inotifyNotifyObject resolved inOpen
              let tOpen := if (flags &&& oTrunc) != 0 then
                tOpen.inotifyNotifyObject resolved inModify else tOpen
              let p' := { p with fds := fds' }
              let entries' := tOpen.entries.map (fun e =>
                if e.1 == pid then (e.1, p') else e)
              let fs' := if (flags &&& oTrunc) != 0 then
                (tOpen.filesystem.filter (fun e => e.1 != resolved)) ++ [(resolved, [])]
                else tOpen.filesystem
              ({ tOpen with entries := entries', filesystem := fs', openFiles := tOpen.openFiles ++ [(tOpen.nextFileId, desc)], nextFileId := tOpen.nextFileId + 1 }, fd)

def ProcessTable.openatSyscall (t : ProcessTable) (pid dirfd pathPtr flags mode : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !openatFlagsValid flags then (t, errnoValue einval)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some path =>
            t.openResolvedSyscall pid p (resolvePathFollow p.cwd t.symlinks path) flags mode

def ProcessTable.openat2Syscall (t : ProcessTable) (pid dirfd pathPtr howPtr size : UInt64) :
    ProcessTable × UInt64 :=
  if howPtr == 0 then (t, errnoValue efault)
  else if size < 24 then (t, errnoValue einval)
  else if size > 24 then (t, errnoValue e2big)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let flags := mem.read64 howPtr
        let mode := mem.read64 (howPtr + 8)
        let resolve := mem.read64 (howPtr + 16)
        if !openatFlagsValid flags then (t, errnoValue einval)
        else if mode != 0 && (flags &&& oCreat) == 0 then (t, errnoValue einval)
        else if (resolve &&& ~~~resolveSupportedFlagsMask) != 0 then
          (t, errnoValue einval)
        else if (resolve &&& resolveBeneath) != 0 &&
            (resolve &&& resolveInRoot) != 0 then
          (t, errnoValue einval)
        else if pathPtr == 0 then (t, errnoValue efault)
        else
          match readCStringAt mem pathPtr with
          | none => (t, errnoValue efault)
          | some raw =>
              if (resolve &&& resolveBeneath) != 0 && raw.startsWith "/" then
                (t, errnoValue exdev)
              else
                let rawAbsInRoot :=
                  (resolve &&& resolveInRoot) != 0 && raw.startsWith "/"
                let baseRes : Except UInt64 String :=
                  if !rawAbsInRoot && (raw.startsWith "/" || dirfd == atFdcwd) then
                    .ok p.cwd
                  else if dirfd == atFdcwd then .ok p.cwd
                  else t.dirfdBase p dirfd
                match baseRes with
                | .error e => (t, errnoValue e)
                | .ok base =>
                    let raw' :=
                      if (resolve &&& resolveInRoot) != 0 && raw.startsWith "/" then
                        normalizePath raw
                      else raw
                    let noFollow := stripTrailingSlash (resolvePathWithCwd base raw')
                    let resolved := resolvePathFollow base t.symlinks raw'
                    if (resolve &&& resolveBeneath) != 0 &&
                        !(base == "" || noFollow == base ||
                          noFollow.startsWith (base ++ "/")) then
                      (t, errnoValue exdev)
                    else if (resolve &&& resolveNoSymlinks) != 0 &&
                        resolved != noFollow then
                      (t, errnoValue eloop)
                    else
                      t.openResolvedSyscall pid p resolved flags mode

def ProcessTable.fstatatSyscall (t : ProcessTable) (pid dirfd pathPtr statbuf flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  let _ := flags
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
          let follow := (flags &&& atSymlinkNofollow) == 0
          if statbuf == 0 then (t, errnoValue efault)
          else if !follow && t.isSymlinkPath path then
            match t.symlinks.find? (fun e => e.1 == path) with
            | none => (t, errnoValue enoent)
            | some (_, target) =>
                let (ou, og) := t.ownerOf path
                let mem := writeLnkStatStruct p.machine.cpu.mem statbuf
                  target.toUTF8.toList.length ou.toUInt32 og.toUInt32
                let p' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, 0)
          else
            let resolved := resolvePathFollow p.cwd t.symlinks path
            if t.isDirPath resolved then
              let (ou, og) := t.ownerOf resolved
              let mem := writeDirStatStruct p.machine.cpu.mem statbuf
                (t.modeOf resolved true) ou.toUInt32 og.toUInt32
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
              let entries' := t.entries.map (fun e =>
                if e.1 == pid then (e.1, p') else e)
              ({ t with entries := entries' }, 0)
            else
              match t.fsFind? resolved with
              | none => (t, errnoValue enoent)
              | some content =>
                  let (ou, og) := t.ownerOf resolved
                  let mem := writeFileStatStruct p.machine.cpu.mem statbuf content.length
                    (t.modeOf resolved false) ou.toUInt32 og.toUInt32
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem } } }
                  let entries' := t.entries.map (fun e =>
                    if e.1 == pid then (e.1, p') else e)
                  ({ t with entries := entries' }, 0)

def ProcessTable.statfsSyscall (t : ProcessTable) (pid pathPtr buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if pathPtr == 0 || buf == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            if raw == "" then (t, errnoValue enoent)
            else
              let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
              let resolved := resolvePathFollow p.cwd t.symlinks path
              if t.isDirPath resolved || t.pathExists resolved then
                let mem := writeStatfsStruct p.machine.cpu.mem buf
                let p' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, 0)
              else (t, errnoValue enoent)

def ProcessTable.fstatfsSyscall (t : ProcessTable) (pid fd buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some _ =>
          if buf == 0 then (t, errnoValue efault)
          else
            let mem := writeStatfsStruct p.machine.cpu.mem buf
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries' }, 0)

def ProcessTable.lseekSyscall (t : ProcessTable) (pid fd offset whence : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if whence > seekEnd then (t, errnoValue einval)
                  else
                    let size := match t.fsFind? desc.path with
                      | some content => content.length
                      | none => 0
                    let base : Int :=
                      if whence == seekSet then 0
                      else if whence == seekCur then Int.ofNat desc.offset
                      else Int.ofNat size
                    let newOffset := base + signedUInt64ToInt offset
                    if newOffset < 0 then (t, errnoValue einval)
                    else
                      let newNat := newOffset.toNat
                      let desc' := { desc with offset := newNat }
                      ({ t with openFiles := t.openFiles.setEntry fileId desc' },
                        UInt64.ofNat newNat)
          | _ => (t, errnoValue espipe)

def ProcessTable.pread64Syscall (t : ProcessTable) (pid fd buf count offset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          let countNat := min count.toNat 16_777_216
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !desc.readable then (t, errnoValue ebadf)
                  else if isError offset then (t, errnoValue einval)
                  else
                    let tSynced :=
                      { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                    match tSynced.fsFind? desc.path with
                    | none => (t, errnoValue ebadf)
                    | some content =>
                        let off := offset.toNat
                        if countNat == 0 then (tSynced, 0)
                        else if off >= content.length then (tSynced, 0)
                        else
                          let n := min countNat (content.length - off)
                          let data := (content.drop off).take n
                          let mem := fdWriteBytesAt p.machine.cpu.mem buf data
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := tSynced.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          ({ tSynced with entries := entries' }, UInt64.ofNat n)
          | _ => (t, errnoValue espipe)

def ProcessTable.pwrite64Syscall (t : ProcessTable) (pid fd buf count offset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          let countNat := min count.toNat 16_777_216
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !desc.writable then (t, errnoValue ebadf)
                  else if isError offset then (t, errnoValue einval)
                  else
                    match t.fsFind? desc.path with
                    | none => (t, errnoValue ebadf)
                    | some content =>
                        if countNat == 0 then (t, 0)
                        else
                          let data := fdReadBytesAt p.machine.cpu.mem buf countNat
                          let writeOffset :=
                            if (desc.statusFlags &&& oAppend) != 0 then content.length
                            else offset.toNat
                          if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                            (t, errnoValue eperm)
                          else if writeOffset + data.length > content.length &&
                              (desc.seals &&& fSealGrow) != 0 then
                            (t, errnoValue eperm)
                          else
                            let content' := writeListAt content writeOffset data
                            let t1 := (t.fsSet desc.path content').inotifyNotifyObject desc.path inModify
                            ({ t1 with openFiles := t1.openFiles.setEntry fileId desc },
                              UInt64.ofNat countNat)
          | _ => (t, errnoValue espipe)

def ProcessTable.preadvSyscall (t : ProcessTable) (pid fd iov iovcnt offset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
      | none => (t, errnoValue einval)
      | some totalU =>
          if totalU > 16_777_216 then (t, errnoValue einval)
          else
            let total := totalU.toNat
            match p.fds.lookup fd with
            | none => (t, errnoValue ebadf)
            | some entry =>
                match entry.kind with
                | .file fileId =>
                    match t.openFiles.lookup fileId with
                    | none => (t, errnoValue ebadf)
                    | some desc =>
                        if !desc.readable then (t, errnoValue ebadf)
                        else if isError offset then (t, errnoValue einval)
                        else
                          let tSynced :=
                            { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                          match tSynced.fsFind? desc.path with
                          | none => (t, errnoValue ebadf)
                          | some content =>
                              let off := offset.toNat
                              if total == 0 then (tSynced, 0)
                              else if off >= content.length then (tSynced, 0)
                              else
                                let n := min total (content.length - off)
                                let data := (content.drop off).take n
                                match scatterIovecBytesAt p.machine.cpu.mem iov iovcnt.toNat data with
                                | none => (t, errnoValue einval)
                                | some (mem', got) =>
                                    let p' := { p with machine := { p.machine with
                                      cpu := { p.machine.cpu with mem := mem' } } }
                                    let entries' := tSynced.entries.map (fun e =>
                                      if e.1 == pid then (e.1, p') else e)
                                    ({ tSynced with entries := entries' }, UInt64.ofNat got)
                | _ => (t, errnoValue espipe)

def ProcessTable.pwritevSyscall (t : ProcessTable) (pid fd iov iovcnt offset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match gatherIovecBytesAt p.machine.cpu.mem iov iovcnt.toNat with
      | none => (t, errnoValue einval)
      | some data =>
          match p.fds.lookup fd with
          | none => (t, errnoValue ebadf)
          | some entry =>
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      if !desc.writable then (t, errnoValue ebadf)
                      else if isError offset then (t, errnoValue einval)
                      else
                        match t.fsFind? desc.path with
                        | none => (t, errnoValue ebadf)
                        | some content =>
                            if data.isEmpty then (t, 0)
                            else
                              let writeOffset :=
                                if (desc.statusFlags &&& oAppend) != 0 then content.length
                                else offset.toNat
                              if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                (t, errnoValue eperm)
                              else if writeOffset + data.length > content.length &&
                                  (desc.seals &&& fSealGrow) != 0 then
                                (t, errnoValue eperm)
                              else
                                let content' := writeListAt content writeOffset data
                                let t1 := (t.fsSet desc.path content').inotifyNotifyObject desc.path inModify
                                ({ t1 with openFiles := t1.openFiles.setEntry fileId desc },
                                  UInt64.ofNat data.length)
              | _ => (t, errnoValue espipe)

def ProcessTable.preadv2Syscall (t : ProcessTable) (pid fd iov iovcnt offset flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~rwfSupportedMask) != 0 then (t, errnoValue eopnotsupp)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
        | none => (t, errnoValue einval)
        | some totalU =>
            if totalU > 16_777_216 then (t, errnoValue einval)
            else
              let useCurrent := offset == 0xFFFFFFFFFFFFFFFF
              if !useCurrent && isError offset then (t, errnoValue einval)
              else
                let total := totalU.toNat
                match p.fds.lookup fd with
                | none => (t, errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match t.openFiles.lookup fileId with
                        | none => (t, errnoValue ebadf)
                        | some desc =>
                            if !desc.readable then (t, errnoValue ebadf)
                            else
                              let tSynced :=
                                { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                              match tSynced.fsFind? desc.path with
                              | none => (t, errnoValue ebadf)
                              | some content =>
                                  let off := if useCurrent then desc.offset else offset.toNat
                                  if total == 0 then (tSynced, 0)
                                  else if off >= content.length then (tSynced, 0)
                                  else
                                    let n := min total (content.length - off)
                                    let data := (content.drop off).take n
                                    match scatterIovecBytesAt p.machine.cpu.mem
                                        iov iovcnt.toNat data with
                                    | none => (t, errnoValue einval)
                                    | some (mem', got) =>
                                        let p' := { p with machine := { p.machine with
                                          cpu := { p.machine.cpu with mem := mem' } } }
                                        let entries' := tSynced.entries.map (fun e =>
                                          if e.1 == pid then (e.1, p') else e)
                                        let t1 := { tSynced with entries := entries' }
                                        let t2 :=
                                          if useCurrent then
                                            match t1.openFiles.lookup fileId with
                                            | some d =>
                                                let ofs := t1.openFiles.setEntry fileId
                                                  { d with offset := d.offset + got }
                                                { t1 with openFiles := ofs }
                                            | none => t1
                                          else t1
                                        (t2, UInt64.ofNat got)
                    | _ => (t, errnoValue espipe)

def ProcessTable.pwritev2Syscall (t : ProcessTable) (pid fd iov iovcnt offset flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~rwfSupportedMask) != 0 then (t, errnoValue eopnotsupp)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let useCurrent := offset == 0xFFFFFFFFFFFFFFFF
        if !useCurrent && isError offset then (t, errnoValue einval)
        else
          match gatherIovecBytesAt p.machine.cpu.mem iov iovcnt.toNat with
          | none => (t, errnoValue einval)
          | some data =>
              match p.fds.lookup fd with
              | none => (t, errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match t.openFiles.lookup fileId with
                      | none => (t, errnoValue ebadf)
                      | some desc =>
                          if !desc.writable then (t, errnoValue ebadf)
                          else
                            match t.fsFind? desc.path with
                            | none => (t, errnoValue ebadf)
                            | some content =>
                                if data.isEmpty then (t, 0)
                                else
                                  let writeOffset :=
                                    if (flags &&& rwfAppend) != 0 then content.length
                                    else if (desc.statusFlags &&& oAppend) != 0 then content.length
                                    else if useCurrent then desc.offset
                                    else offset.toNat
                                  if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                    (t, errnoValue eperm)
                                  else if writeOffset + data.length > content.length &&
                                      (desc.seals &&& fSealGrow) != 0 then
                                    (t, errnoValue eperm)
                                  else
                                    let content' := writeListAt content writeOffset data
                                    let t1 := (t.fsSet desc.path content').inotifyNotifyObject
                                      desc.path inModify
                                    let desc' :=
                                      if useCurrent then
                                        { desc with offset := writeOffset + data.length }
                                      else desc
                                    ({ t1 with openFiles := t1.openFiles.setEntry fileId desc' },
                                      UInt64.ofNat data.length)
                  | _ => (t, errnoValue espipe)

def ProcessTable.readaheadSyscall (t : ProcessTable) (pid fd _offset count : UInt64) :
    ProcessTable × UInt64 :=
  let _ := count
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc => if desc.readable then (t, 0) else (t, errnoValue ebadf)
          | _ => (t, errnoValue einval)

def ProcessTable.fadvise64Syscall (t : ProcessTable) (pid fd _offset len advice : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          if advice > fadvNoreuse then (t, errnoValue einval)
          else if isError len then (t, errnoValue einval)
          else
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some _ => (t, 0)
            | _ => (t, errnoValue espipe)

def ProcessTable.syncFileRangeSyscall (t : ProcessTable) (pid fd offset nbytes flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          if (flags &&& ~~~syncFileRangeSupportedFlagsMask) != 0 then
            (t, errnoValue einval)
          else if isError offset || isError nbytes then (t, errnoValue einval)
          else
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some _ => (t, 0)
            | _ => (t, errnoValue espipe)

def ProcessTable.syncfsSyscall (t : ProcessTable) (pid fd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (p.fds.lookup fd).isSome then (t, 0) else (t, errnoValue ebadf)

def ProcessTable.mmapSyscall (t : ProcessTable) (pid addr len prot flags fd offset : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (flags &&& mapAnonymous) != 0 then
        let (p', res) := p.applyMmap addr len prot flags fd offset
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, res)
      else if (offset &&& 0xFFF) != 0 then (t, errnoValue einval)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if (!desc.readable && (prot &&& protRead) != 0) ||
                        ((flags &&& mapShared) != 0 && (prot &&& protWrite) != 0 &&
                          !desc.writable) then
                      (t, errnoValue eacces)
                    else
                      let tSynced :=
                        { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                      match tSynced.fsFind? desc.path with
                      | none => (t, errnoValue enoent)
                      | some content =>
                          let requested := if len == 0 then 1 else len
                          let size := pageAlignUp requested
                          let base := if addr != 0 then addr else p.mmapNext
                          let next := pageAlignUp (base + size)
                          let start := offset.toNat
                          let lenNat := requested.toNat
                          let sizeNat := size.toNat
                          let mem := (List.range sizeNat).foldl (fun m i =>
                            let b := if i < lenNat then content.getD (start + i) 0 else 0
                            m.write8 (base + UInt64.ofNat i) b) p.machine.cpu.mem
                          let mapping : FileMapping := { start := base, size := size.toNat, filePath := desc.path, fileOffset := start, fileLen := lenNat, shared := (flags &&& mapShared) != 0 }
                          let p' := { p with mmapNext := next, fileMappings := p.fileMappings ++ [mapping], machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := tSynced.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          ({ tSynced with entries := entries' }, base)
            | _ => (t, errnoValue ebadf)

def ProcessTable.pipeFind? (t : ProcessTable) (pipeId : UInt64) : Option PipeState :=
  (t.pipes.find? (fun e => e.1 == pipeId)).map (·.2)

def ProcessTable.pipeSet (t : ProcessTable) (pipeId : UInt64) (state : PipeState) : ProcessTable :=
  { t with pipes := t.pipes.map (fun e => if e.1 == pipeId then (e.1, state) else e) }

def ProcessTable.pipeHasReadRef (t : ProcessTable) (pipeId : UInt64) : Bool :=
  t.entries.any (fun e => e.2.fds.any (fun fd =>
    match fd.2.kind with
    | .pipeRead id => id == pipeId
    | _ => false))

def ProcessTable.pipeHasWriteRef (t : ProcessTable) (pipeId : UInt64) : Bool :=
  t.entries.any (fun e => e.2.fds.any (fun fd =>
    match fd.2.kind with
    | .pipeWrite id => id == pipeId
    | _ => false))

def ProcessTable.timerfdFind? (t : ProcessTable) (timerId : UInt64) : Option TimerFdState :=
  (t.timerfds.find? (fun e => e.1 == timerId)).map (·.2)

def ProcessTable.timerfdSet (t : ProcessTable) (timerId : UInt64)
    (state : TimerFdState) : ProcessTable :=
  { t with timerfds := t.timerfds.map (fun e =>
      if e.1 == timerId then (e.1, state) else e) }

private def timespecToNs (sec nsec : UInt64) : Option UInt64 :=
  if nsec >= nanosPerSec then none
  else if sec > (0xFFFFFFFFFFFFFFFF - nsec) / nanosPerSec then none
  else some (sec * nanosPerSec + nsec)

private def writeItimerspec (mem : Memory) (addr intervalNs valueNs : UInt64) : Memory :=
  let m := mem.write64 addr (intervalNs / nanosPerSec)
  let m := m.write64 (addr + 8) (intervalNs % nanosPerSec)
  let m := m.write64 (addr + 16) (valueNs / nanosPerSec)
  m.write64 (addr + 24) (valueNs % nanosPerSec)

private def timerfdRemaining (st : TimerFdState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

private def tickTimerfd (st : TimerFdState) (now : UInt64) : TimerFdState :=
  match st.nextExpiry with
  | none => st
  | some d =>
      if now < d then st
      else if st.intervalNs == 0 then
        { st with expirations := st.expirations + 1, nextExpiry := none }
      else
        let elapsed := now - d
        let count := elapsed / st.intervalNs + 1
        let prod := count * st.intervalNs
        let next? :=
          if count != 0 && prod / count != st.intervalNs then none
          else
            let nd := d + prod
            if nd < d then none else some nd
        { st with expirations := st.expirations + count, nextExpiry := next? }

def ProcessTable.timerfdCreateSyscall (t : ProcessTable) (pid clockid flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockid then
        (t, errnoValue einval)
      else if (flags &&& ~~~tfdFlagsMask) != 0 then (t, errnoValue einval)
      else
        let cloexec := (flags &&& tfdCloexec) != 0
        match p.fds.alloc p.fdLimit (.timerfd t.nextTimerFdId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let stT : TimerFdState :=
              { clockId := clockid, nonblock := (flags &&& tfdNonblock) != 0 }
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries', timerfds := t.timerfds ++ [(t.nextTimerFdId, stT)], nextTimerFdId := t.nextTimerFdId + 1 }, fd)

def ProcessTable.timerfdSettimeSyscall (t : ProcessTable) (pid fd flags newPtr oldPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .timerfd timerId =>
              match t.timerfdFind? timerId with
              | none => (t, errnoValue ebadf)
              | some stT =>
                  if (flags &&& ~~~timerAbstime) != 0 then (t, errnoValue einval)
                  else if newPtr == 0 then (t, errnoValue efault)
                  else
                    let mem := p.machine.cpu.mem
                    let intSec := mem.read64 newPtr
                    let intNsec := mem.read64 (newPtr + 8)
                    let valSec := mem.read64 (newPtr + 16)
                    let valNsec := mem.read64 (newPtr + 24)
                    match timespecToNs intSec intNsec, timespecToNs valSec valNsec with
                    | some intervalNs, some valueNs =>
                        let nowClock := clockNowNsWith t.realtimeBaseNs stT.clockId t.virtualNs
                        let oldRem := timerfdRemaining stT nowClock
                        let mem2 := if oldPtr != 0 then writeItimerspec mem oldPtr stT.intervalNs oldRem else mem
                        let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem2 } } }
                        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                        let t1 := { t with entries := entries' }
                        let stT' :=
                          if valueNs == 0 then
                            { stT with intervalNs := intervalNs, nextExpiry := none, expirations := 0 }
                          else
                            let deadline :=
                              if (flags &&& timerAbstime) != 0 then valueNs
                              else
                                let d := nowClock + valueNs
                                if d < nowClock then 0xFFFFFFFFFFFFFFFF else d
                            { stT with intervalNs := intervalNs, nextExpiry := some deadline, expirations := 0 }
                        (t1.timerfdSet timerId stT', 0)
                    | _, _ => (t, errnoValue einval)
          | _ => (t, errnoValue ebadf)

def ProcessTable.timerfdGettimeSyscall (t : ProcessTable) (pid fd currPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .timerfd timerId =>
              match t.timerfdFind? timerId with
              | none => (t, errnoValue ebadf)
              | some stT =>
                  if currPtr == 0 then (t, errnoValue efault)
                  else
                    let mem := writeItimerspec p.machine.cpu.mem currPtr stT.intervalNs
                      (timerfdRemaining stT (clockNowNsWith t.realtimeBaseNs stT.clockId t.virtualNs))
                    let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                    let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                    ({ t with entries := entries' }, 0)
          | _ => (t, errnoValue ebadf)

private def posixTimerRemaining (st : PosixTimerState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

def ProcessTable.timerCreateSyscall (t : ProcessTable) (pid clockid sevp timeridPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockid then (t, errnoValue einval)
      else if timeridPtr == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        let (notify, signo, value) :=
          if sevp == 0 then (sigevSignal, sigAlrm, (0 : UInt64))
          else
            let v := mem.read64 (sevp + UInt64.ofNat sigeventValueOffset)
            let sg := mem.read32 (sevp + UInt64.ofNat sigeventSignoOffset)
            let nt := mem.read32 (sevp + UInt64.ofNat sigeventNotifyOffset)
            (nt.toUInt64, sg.toNat, v)
        let notifyOk := notify == sigevSignal || notify == sigevNone ||
          notify == sigevThreadId
        if !notifyOk then (t, errnoValue einval)
        else if notify != sigevNone && (signo == 0 || signo >= 64) then
          (t, errnoValue einval)
        else
          let timerId := p.nextPosixTimerId
          let st : PosixTimerState :=
            { clockId := clockid, notify := notify, signo := signo, value := value }
          let mem' := mem.write32 timeridPtr timerId.toUInt32
          let p' := { p with
            posixTimers := p.posixTimers ++ [(timerId, st)],
            nextPosixTimerId := timerId + 1,
            machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }
          let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.timerSettimeSyscall (t : ProcessTable) (pid timerid flags newPtr oldPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.posixTimers.find? (fun e => e.1 == timerid) with
      | none => (t, errnoValue einval)
      | some (_, st) =>
          if (flags &&& ~~~timerAbstime) != 0 then (t, errnoValue einval)
          else if newPtr == 0 then (t, errnoValue efault)
          else
            let mem := p.machine.cpu.mem
            let intSec := mem.read64 newPtr
            let intNsec := mem.read64 (newPtr + 8)
            let valSec := mem.read64 (newPtr + 16)
            let valNsec := mem.read64 (newPtr + 24)
            match timespecToNs intSec intNsec, timespecToNs valSec valNsec with
            | some intervalNs, some valueNs =>
                let nowClock := clockNowNsWith t.realtimeBaseNs st.clockId t.virtualNs
                let oldRem := posixTimerRemaining st nowClock
                let mem2 := if oldPtr != 0 then
                    writeItimerspec mem oldPtr st.intervalNs oldRem
                  else mem
                let next? : Option UInt64 :=
                  if valueNs == 0 then none
                  else if (flags &&& timerAbstime) != 0 then some valueNs
                  else
                    let d := nowClock + valueNs
                    some (if d < nowClock then 0xFFFFFFFFFFFFFFFF else d)
                let st' := { st with intervalNs := intervalNs, nextExpiry := next?, overrun := 0 }
                let pts' := p.posixTimers.map (fun e =>
                  if e.1 == timerid then (e.1, st') else e)
                let p' := { p with posixTimers := pts', machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem2 } } }
                let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, 0)
            | _, _ => (t, errnoValue einval)

def ProcessTable.timerGettimeSyscall (t : ProcessTable) (pid timerid currPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.posixTimers.find? (fun e => e.1 == timerid) with
      | none => (t, errnoValue einval)
      | some (_, st) =>
          if currPtr == 0 then (t, errnoValue efault)
          else
            let nowClock := clockNowNsWith t.realtimeBaseNs st.clockId t.virtualNs
            let rem := posixTimerRemaining st nowClock
            let mem := writeItimerspec p.machine.cpu.mem currPtr st.intervalNs rem
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries' }, 0)

def ProcessTable.timerGetoverrunSyscall (t : ProcessTable) (pid timerid : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.posixTimers.find? (fun e => e.1 == timerid) with
      | none => (t, errnoValue einval)
      | some (_, st) => (t, st.overrun)

def ProcessTable.timerDeleteSyscall (t : ProcessTable) (pid timerid : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (p.posixTimers.find? (fun e => e.1 == timerid)).isNone then
        (t, errnoValue einval)
      else
        let p' := { p with posixTimers := p.posixTimers.filter (fun e => e.1 != timerid) }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.clockSettimeSyscall (t : ProcessTable) (pid clockid ts : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if clockid != clockRealtime then (t, errnoValue einval)
      else if ts == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        match timespecToNs (mem.read64 ts) (mem.read64 (ts + 8)) with
        | none => (t, errnoValue einval)
        | some newNs =>
            let base := if newNs >= t.virtualNs then newNs - t.virtualNs else 0
            ({ t with realtimeBaseNs := base }, 0)

def ProcessTable.settimeofdaySyscall (t : ProcessTable) (pid tv tz : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else
        let mem := p.machine.cpu.mem
        let tvResult : Option (ProcessTable × UInt64) :=
          if tv == 0 then none
          else
            match timevalToNs (mem.read64 tv) (mem.read64 (tv + 8)) with
            | none => some (t, errnoValue einval)
            | some newNs =>
                let base := if newNs >= t.virtualNs then newNs - t.virtualNs else 0
                some ({ t with realtimeBaseNs := base }, 0)
        match tvResult with
        | some (t1, res) =>
            if res != 0 then (t, res)
            else if tz != 0 then
              let mem' := p.machine.cpu.mem.write64 tz 0
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem' } } }
              let entries' := t1.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
              ({ t1 with entries := entries' }, 0)
            else (t1, 0)
        | none =>
            if tz != 0 then
              let mem' := p.machine.cpu.mem.write64 tz 0
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem' } } }
              let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
              ({ t with entries := entries' }, 0)
            else (t, 0)

def ProcessTable.gettimeofdaySyscall (t : ProcessTable) (pid tv tz : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let now := clockNowNsWith t.realtimeBaseNs clockRealtime t.virtualNs
      let sec := now / nanosPerSec
      let usec := (now % nanosPerSec) / 1000
      let mem := p.machine.cpu.mem
      let mem := if tv != 0 then (mem.write64 tv sec).write64 (tv + 8) usec else mem
      let mem := if tz != 0 then mem.write64 tz 0 else mem
      let p' := { p with machine := { p.machine with
        cpu := { p.machine.cpu with mem := mem } } }
      let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
      ({ t with entries := entries' }, 0)

def ProcessTable.nanosleepSyscall (t : ProcessTable) (pid req rem : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if req == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        match timespecToNs (mem.read64 req) (mem.read64 (req + 8)) with
        | none => (t, errnoValue einval)
        | some valueNs =>
            let mem' := if rem != 0 then (mem.write64 rem 0).write64 (rem + 8) 0 else mem
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            let t1 := { t with entries := entries' }
            let target :=
              if t.virtualNs > 0xFFFFFFFFFFFFFFFF - valueNs then 0xFFFFFFFFFFFFFFFF
              else t.virtualNs + valueNs
            (t1.advanceVirtualTime target, 0)

def ProcessTable.getitimerSyscall (t : ProcessTable) (pid which curr : UInt64) :
    ProcessTable × UInt64 :=
  if !itimerWhichSupported which then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if curr == 0 then (t, errnoValue efault)
        else
          let st := p.itimer? which
          let rem := itimerRemaining st t.virtualNs
          let mem := writeItimerval p.machine.cpu.mem curr st.intervalNs rem
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem } } }
          let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.setitimerSyscall (t : ProcessTable) (pid which newPtr oldPtr : UInt64) :
    ProcessTable × UInt64 :=
  if !itimerWhichSupported which then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if newPtr == 0 then (t, errnoValue efault)
        else
          let mem := p.machine.cpu.mem
          let intSec := mem.read64 newPtr
          let intUsec := mem.read64 (newPtr + 8)
          let valSec := mem.read64 (newPtr + 16)
          let valUsec := mem.read64 (newPtr + 24)
          match timevalToNs intSec intUsec, timevalToNs valSec valUsec with
          | some intervalNs, some valueNs =>
              let oldSt := p.itimer? which
              let oldRem := itimerRemaining oldSt t.virtualNs
              let mem2 :=
                if oldPtr != 0 then
                  writeItimerval mem oldPtr oldSt.intervalNs oldRem
                else mem
              let nextExpiry : Option UInt64 :=
                if valueNs == 0 then none
                else
                  let d := t.virtualNs + valueNs
                  some (if d < t.virtualNs then 0xFFFFFFFFFFFFFFFF else d)
              let p' := { p with
                itimers := p.setItimer which { intervalNs := intervalNs, nextExpiry := nextExpiry } |>.itimers,
                machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem2 } } }
              let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
              ({ t with entries := entries' }, 0)
          | _, _ => (t, errnoValue einval)

private def writeSigtimedwaitInfo (mem : Memory) (addr : UInt64)
    (entry : QueuedSignal) : Memory :=
  let m := clearSiginfo mem addr
  let m := if entry.payload.length == siginfoSize then
      (List.range siginfoSize).foldl (fun m i =>
        m.write8 (addr + UInt64.ofNat i) (entry.payload.getD i 0)) m
    else
      m.write32 (addr + UInt64.ofNat siginfoCodeOffset) entry.code.toUInt32
  m.write32 (addr + UInt64.ofNat siginfoSignoOffset) (UInt32.ofNat entry.signo)

private def ProcessTable.consumeSigtimedwait (t : ProcessTable) (pid setMask infoPtr : UInt64) :
    Option (ProcessTable × UInt64) :=
  match t.find? pid with
  | none => none
  | some p =>
      let due := p.signals.pending &&& setMask
      if due == 0 then none
      else
        let probe : SignalState := { pending := due, blocked := 0 }
        match probe.nextDeliverable? with
        | none => none
        | some signo =>
            let (entry?, sigs') := p.signals.takeQueued signo
            let entry := match entry? with
              | some e => e
              | none => { signo := signo }
            let mem :=
              if infoPtr != 0 then
                writeSigtimedwaitInfo p.machine.cpu.mem infoPtr entry
              else p.machine.cpu.mem
            let p' := { p with
              signals := sigs',
              machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            some ({ t with entries := entries' }, signo.toUInt64)

private def earliestItimerDeadline (p : Process) (now : UInt64) : Option UInt64 :=
  let rec go (best : Option UInt64) : List (UInt64 × ItimerState) → Option UInt64
    | [] => best
    | (_, st) :: rest =>
        match st.nextExpiry with
        | some d =>
            if d > now then
              let best' := match best with
                | none => some d
                | some b => if d < b then some d else some b
              go best' rest
            else go best rest
        | none => go best rest
  go none p.itimers

private def zeroProcessWords (mem : Memory) (addr : UInt64) (words : Nat) : Memory :=
  (List.range words).foldl (fun m i => m.write64 (addr + UInt64.ofNat (i * 8)) 0) mem

private def writeProcessTimeval (mem : Memory) (addr : UInt64) (ns : UInt64) : Memory :=
  let m := mem.write64 addr (ns / nanosPerSec)
  m.write64 (addr + 8) ((ns % nanosPerSec) / 1000)

private def ProcessTable.replaceProcess (t : ProcessTable) (pid : UInt64) (p : Process) :
    ProcessTable :=
  { t with entries := t.entries.map (fun e => if e.1 == pid then (e.1, p) else e) }

private def ProcessTable.credentialResult (t : ProcessTable) (pid : UInt64)
    (res : Option Process) : ProcessTable × UInt64 :=
  match res with
  | some p' => (t.replaceProcess pid p', 0)
  | none => (t, errnoValue eperm)

def ProcessTable.setResuidSyscall (t : ProcessTable) (pid r e s : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setResuid r e s)

def ProcessTable.setResgidSyscall (t : ProcessTable) (pid r e s : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setResgid r e s)

def ProcessTable.setReuidSyscall (t : ProcessTable) (pid r e : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setReuid r e)

def ProcessTable.setRegidSyscall (t : ProcessTable) (pid r e : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setRegid r e)

def ProcessTable.setUidSyscall (t : ProcessTable) (pid v : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setUid v)

def ProcessTable.setGidSyscall (t : ProcessTable) (pid v : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => t.credentialResult pid (p.setGid v)

def ProcessTable.getresuidSyscall (t : ProcessTable) (pid rp ep sp : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if rp == 0 || ep == 0 || sp == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem.write32 rp p.uid.toUInt32
        let mem := mem.write32 ep p.euid.toUInt32
        let mem := mem.write32 sp p.suid.toUInt32
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        (t.replaceProcess pid p', 0)

def ProcessTable.getresgidSyscall (t : ProcessTable) (pid rp ep sp : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if rp == 0 || ep == 0 || sp == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem.write32 rp p.gid.toUInt32
        let mem := mem.write32 ep p.egid.toUInt32
        let mem := mem.write32 sp p.sgid.toUInt32
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        (t.replaceProcess pid p', 0)

def ProcessTable.setfsuidSyscall (t : ProcessTable) (pid v : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let old := p.fsuid
      (t.replaceProcess pid (p.setFsuid v), old)

def ProcessTable.setfsgidSyscall (t : ProcessTable) (pid v : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let old := p.fsgid
      (t.replaceProcess pid (p.setFsgid v), old)

def ProcessTable.getgroupsSyscall (t : ProcessTable) (pid size listPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if size > maxGroups.toUInt64 then (t, errnoValue einval)
      else if size == 0 then (t, UInt64.ofNat p.groups.length)
      else if listPtr == 0 then (t, errnoValue efault)
      else if size.toNat < p.groups.length then (t, errnoValue einval)
      else
        let mem := (List.range p.groups.length).foldl (fun m i =>
          let gid := p.groups.getD i 0
          m.write32 (listPtr + UInt64.ofNat (i * 4)) gid.toUInt32) p.machine.cpu.mem
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        (t.replaceProcess pid p', UInt64.ofNat p.groups.length)

def ProcessTable.setgroupsSyscall (t : ProcessTable) (pid size listPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if size.toNat > maxGroups then (t, errnoValue einval)
      else if size != 0 && listPtr == 0 then (t, errnoValue efault)
      else
        let groups := (List.range size.toNat).map (fun i =>
          (p.machine.cpu.mem.read32 (listPtr + UInt64.ofNat (i * 4))).toUInt64)
        (t.replaceProcess pid { p with groups := groups }, 0)

def ProcessTable.schedSetaffinitySyscall (t : ProcessTable) (pid pidArg len maskPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some _ =>
          if len < UInt64.ofNat affinityMaskBytes then (t, errnoValue einval)
          else if maskPtr == 0 then (t, errnoValue efault)
          else
            let mask := caller.machine.cpu.mem.read64 maskPtr
            if (mask &&& affinityActiveMask) == 0 then (t, errnoValue einval)
            else
              let entries' := t.entries.map (fun e =>
                if e.1 == targetPid then (e.1, { e.2 with cpuAffinity := mask }) else e)
              ({ t with entries := entries' }, 0)

def ProcessTable.schedGetaffinitySyscall (t : ProcessTable) (pid pidArg len maskPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if len < UInt64.ofNat affinityMaskBytes || len % UInt64.ofNat 8 != 0 then
            (t, errnoValue einval)
          else if maskPtr == 0 then (t, errnoValue efault)
          else
            let mask := target.cpuAffinity &&& affinityActiveMask
            let mem := caller.machine.cpu.mem.write64 maskPtr mask
            let caller' := { caller with machine := { caller.machine with
              cpu := { caller.machine.cpu with mem := mem } } }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, caller') else e)
            ({ t with entries := entries' }, UInt64.ofNat affinityMaskBytes)

def ProcessTable.schedGetparamSyscall (t : ProcessTable) (pid pidArg paramPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if paramPtr == 0 then (t, errnoValue einval)
          else
            let mem := caller.machine.cpu.mem.write32 paramPtr target.schedPriority.toUInt32
            let caller' := { caller with machine := { caller.machine with
              cpu := { caller.machine.cpu with mem := mem } } }
            (t.replaceProcess pid caller', 0)

def ProcessTable.schedSetparamSyscall (t : ProcessTable) (pid pidArg paramPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if paramPtr == 0 then (t, errnoValue einval)
          else
            let prio := (caller.machine.cpu.mem.read32 paramPtr).toUInt64
            if !schedPolicyPriorityValid target.schedPolicy prio then
              (t, errnoValue einval)
            else if caller.euid != 0 &&
                (schedPolicyRt target.schedPolicy ||
                  (targetPid != pid && target.uid != caller.uid &&
                    target.euid != caller.euid)) then
              (t, errnoValue eperm)
            else
              (t.replaceProcess targetPid { target with schedPriority := prio }, 0)

def ProcessTable.schedGetschedulerSyscall (t : ProcessTable) (pid pidArg : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? targetPid with
  | none => (t, errnoValue esrch)
  | some target => (t, target.schedPolicy)

def ProcessTable.schedSetschedulerSyscall (t : ProcessTable) (pid pidArg policy paramPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if !schedPolicyValid policy then (t, errnoValue einval)
          else if paramPtr == 0 then (t, errnoValue einval)
          else
            let prio := (caller.machine.cpu.mem.read32 paramPtr).toUInt64
            if !schedPolicyPriorityValid policy prio then (t, errnoValue einval)
            else if caller.euid != 0 &&
                (schedPolicyRt policy ||
                  (targetPid != pid && target.uid != caller.uid &&
                    target.euid != caller.euid)) then
              (t, errnoValue eperm)
            else
              (t.replaceProcess targetPid
                { target with schedPolicy := policy, schedPriority := prio }, 0)

def ProcessTable.schedSetattrSyscall (t : ProcessTable) (pid pidArg attrPtr flagsArg : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if attrPtr == 0 then (t, errnoValue einval)
          else
            let mem := caller.machine.cpu.mem
            let size := caller.machine.cpu.mem.read32 attrPtr
            if size < 48 then (t, errnoValue e2big)
            else
              let flags := mem.read64 (attrPtr + UInt64.ofNat schedAttrFlagsOffset)
              let policy := (mem.read32
                (attrPtr + UInt64.ofNat schedAttrPolicyOffset)).toUInt64
              let nice := int32OfUInt64
                ((mem.read32 (attrPtr + UInt64.ofNat schedAttrNiceOffset)).toUInt64)
              let prio := (mem.read32
                (attrPtr + UInt64.ofNat schedAttrPriorityOffset)).toUInt64
              if flagsArg != 0 || flags != 0 || !schedPolicyValid policy ||
                  !schedPolicyPriorityValid policy prio then
                (t, errnoValue einval)
              else if caller.euid != 0 &&
                  (schedPolicyRt policy ||
                    (targetPid != pid && target.uid != caller.uid &&
                      target.euid != caller.euid)) then
                (t, errnoValue eperm)
              else
                (t.replaceProcess targetPid { target with schedPolicy := policy, schedPriority := prio, nice := clampNiceValue nice }, 0)

def ProcessTable.schedGetattrSyscall (t : ProcessTable) (pid pidArg attrPtr sizeArg flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := flags
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if attrPtr == 0 || sizeArg < 48 then (t, errnoValue einval)
          else
            let attrSizeU : UInt64 := UInt64.ofNat schedAttrSize
            let actualSize : UInt64 := if sizeArg > attrSizeU then attrSizeU else sizeArg
            let mem0 := caller.machine.cpu.mem
            let mem0 := (List.range 6).foldl (fun m i =>
              m.write64 (attrPtr + UInt64.ofNat (i * 8)) 0) mem0
            let mem0 := if sizeArg >= attrSizeU then
                mem0.write64 (attrPtr + UInt64.ofNat 48) 0
              else mem0
            let mem := mem0.write32 attrPtr actualSize.toUInt32
            let mem := mem.write32
              (attrPtr + UInt64.ofNat schedAttrPolicyOffset) target.schedPolicy.toUInt32
            let mem := mem.write32
              (attrPtr + UInt64.ofNat schedAttrNiceOffset) (int32Bits target.nice)
            let mem := mem.write32
              (attrPtr + UInt64.ofNat schedAttrPriorityOffset)
              target.schedPriority.toUInt32
            let caller' := { caller with machine := { caller.machine with
              cpu := { caller.machine.cpu with mem := mem } } }
            (t.replaceProcess pid caller', 0)

def ProcessTable.schedRrGetIntervalSyscall (t : ProcessTable) (pid pidArg intervalPtr : UInt64) :
    ProcessTable × UInt64 :=
  let targetPid := if pidArg == 0 then pid else pidArg
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      match t.find? targetPid with
      | none => (t, errnoValue esrch)
      | some target =>
          if intervalPtr == 0 then (t, errnoValue efault)
          else
            let nsec : UInt64 := if target.schedPolicy == schedRr then schedRrIntervalNs else 0
            let mem := (caller.machine.cpu.mem.write64 intervalPtr 0)
            let mem := mem.write64 (intervalPtr + 8) nsec
            let caller' := { caller with machine := { caller.machine with
              cpu := { caller.machine.cpu with mem := mem } } }
            (t.replaceProcess pid caller', 0)

def ProcessTable.getprioritySyscall (t : ProcessTable) (pid which who : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      if which == prioProcess then
        let targetPid := if who == 0 then pid else who
        match t.find? targetPid with
        | none => (t, errnoValue esrch)
        | some target => (t, niceRawValue target.nice)
      else if which == prioPgrp then
        let pgid := if who == 0 then caller.pgid else who
        let ps := t.entries.filter (fun e => e.2.pgid == pgid)
        match ps with
        | [] => (t, errnoValue esrch)
        | p0 :: rest =>
            let minNice := rest.foldl (fun acc e =>
              if e.2.nice < acc then e.2.nice else acc) p0.2.nice
            (t, niceRawValue minNice)
      else if which == prioUser then
        let uid := if who == 0 then caller.uid else who
        let ps := t.entries.filter (fun e => e.2.uid == uid)
        match ps with
        | [] => (t, errnoValue esrch)
        | p0 :: rest =>
            let minNice := rest.foldl (fun acc e =>
              if e.2.nice < acc then e.2.nice else acc) p0.2.nice
            (t, niceRawValue minNice)
      else (t, errnoValue einval)

def ProcessTable.setprioritySyscall (t : ProcessTable) (pid which who prio : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      if which != prioProcess && which != prioPgrp && which != prioUser then
        (t, errnoValue einval)
      else
        let newNice := clampNiceValue (int32OfUInt64 prio)
        let targetPid := if who == 0 then pid else who
        let targetPgid := if who == 0 then caller.pgid else who
        let targetUid := if who == 0 then caller.uid else who
        let targetMatch : Process → Bool :=
          if which == prioProcess then fun p => p.pid == targetPid
          else if which == prioPgrp then fun p => p.pgid == targetPgid
          else fun p => p.uid == targetUid
        let anyMatch := t.entries.any (fun e => targetMatch e.2)
        if !anyMatch then (t, errnoValue esrch)
        else
          let allowed := t.entries.all (fun e =>
            if targetMatch e.2 then
              caller.euid == 0 ||
                (newNice >= e.2.nice &&
                  (e.2.uid == caller.uid || e.2.euid == caller.euid))
            else true)
          if !allowed then (t, errnoValue eacces)
          else
            let entries' := t.entries.map (fun e =>
              if targetMatch e.2 then (e.1, { e.2 with nice := newNice }) else e)
            ({ t with entries := entries' }, 0)

def ProcessTable.umaskSyscall (t : ProcessTable) (pid mask : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let old := p.umask
      let p' := { p with umask := mask &&& umaskMask }
      let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
      ({ t with entries := entries' }, old)

def ProcessTable.getcwdSyscall (t : ProcessTable) (pid buf size : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let path := if p.cwd == "" || p.cwd == "." then "/" else "/" ++ p.cwd
      let bytes := path.toUTF8.toList ++ [0]
      if buf == 0 then (t, errnoValue efault)
      else if size == 0 then (t, errnoValue einval)
      else if size.toNat < bytes.length then (t, errnoValue erange)
      else
        let mem := fdWriteBytesAt p.machine.cpu.mem buf bytes
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        (t.replaceProcess pid p', UInt64.ofNat bytes.length)

def ProcessTable.chdirSyscall (t : ProcessTable) (pid pathPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          if raw == "" then (t, errnoValue enoent)
          else
            let resolved := resolvePathFollow p.cwd t.symlinks raw
            if t.isDirPath resolved then
              if t.permAllowsAt p resolved true permExec then
                (t.replaceProcess pid { p with cwd := resolved }, 0)
              else (t, errnoValue eacces)
            else if t.pathExists resolved then (t, errnoValue enotdir)
            else (t, errnoValue enoent)

def ProcessTable.faccessatSyscall (t : ProcessTable) (pid dirfd pathPtr mode : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  if (mode &&& ~~~faccessModeMask) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let want := mode.toUInt32 &&& 7
            let resolved := resolvePathFollow p.cwd t.symlinks raw
            if t.isDirPath resolved then
              if t.permAllowsAt p resolved true want then (t, 0)
              else (t, errnoValue eacces)
            else
              match t.fsFind? resolved with
              | some _ =>
                  if t.permAllowsAt p resolved false want then (t, 0)
                  else (t, errnoValue eacces)
              | none => (t, errnoValue enoent)

def ProcessTable.fchdirSyscall (t : ProcessTable) (pid fd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if desc.isDir then
                    if t.permAllowsAt p desc.path true permExec then
                      (t.replaceProcess pid { p with cwd := desc.path }, 0)
                    else (t, errnoValue eacces)
                  else (t, errnoValue enotdir)
          | _ => (t, errnoValue ebadf)

def ProcessTable.fchmodSyscall (t : ProcessTable) (pid fd mode : UInt64) :
    ProcessTable × UInt64 :=
  if (mode &&& ~~~(statPermMask.toUInt64)) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if p.fsuid != 0 then (t, errnoValue eperm)
                    else ((t.setMode desc.path mode.toUInt32).inotifyNotifyObject desc.path inAttrib, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.fchmodatSyscall (t : ProcessTable) (pid dirfd pathPtr mode : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  if (mode &&& ~~~(statPermMask.toUInt64)) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let resolved := resolvePathFollow p.cwd t.symlinks raw
            if !(t.isDirPath resolved || t.pathExists resolved) then
              (t, errnoValue enoent)
            else if p.fsuid != 0 then (t, errnoValue eperm)
            else ((t.setMode resolved mode.toUInt32).inotifyNotifyObject resolved inAttrib, 0)

def ProcessTable.fchmodat2Syscall (t : ProcessTable) (pid dirfd pathPtr mode flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~fchmodat2SupportedFlagsMask) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if pathPtr == 0 then (t, errnoValue efault)
        else
          match readCStringAt p.machine.cpu.mem pathPtr with
          | none => (t, errnoValue efault)
          | some raw =>
              if raw == "" then
                if (flags &&& atEmptyPath) == 0 then (t, errnoValue enoent)
                else
                  match p.fds.lookup dirfd with
                  | none => (t, errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .file fileId =>
                          match t.openFiles.lookup fileId with
                          | none => (t, errnoValue ebadf)
                          | some desc =>
                              if !(t.isDirPath desc.path || t.pathExists desc.path) then
                                (t, errnoValue enoent)
                              else if p.fsuid != 0 then (t, errnoValue eperm)
                              else ((t.setMode desc.path mode.toUInt32).inotifyNotifyObject desc.path inAttrib, 0)
                      | _ => (t, errnoValue ebadf)
              else
                let baseRes : Except UInt64 String :=
                  if raw.startsWith "/" || dirfd == atFdcwd then .ok p.cwd
                  else t.dirfdBase p dirfd
                match baseRes with
                | .error e => (t, errnoValue e)
                | .ok base =>
                    if (flags &&& atSymlinkNofollow) != 0 then
                      let path := stripTrailingSlash (resolvePathWithCwd base raw)
                      if t.isSymlinkPath path then (t, errnoValue eopnotsupp)
                      else if !(t.isDirPath path || t.pathExists path) then
                        (t, errnoValue enoent)
                      else if p.fsuid != 0 then (t, errnoValue eperm)
                      else ((t.setMode path mode.toUInt32).inotifyNotifyObject path inAttrib, 0)
                    else
                      let resolved := resolvePathFollow base t.symlinks raw
                      if !(t.isDirPath resolved || t.pathExists resolved) then
                        (t, errnoValue enoent)
                      else if p.fsuid != 0 then (t, errnoValue eperm)
                      else ((t.setMode resolved mode.toUInt32).inotifyNotifyObject resolved inAttrib, 0)

private def chownUidValue (oldId v : UInt64) : UInt64 :=
  if v.toUInt32 == 0xFFFFFFFF then oldId else v.toUInt32.toUInt64

private def chownGidValue (oldId v : UInt64) : UInt64 :=
  if v.toUInt32 == 0xFFFFFFFF then oldId else v.toUInt32.toUInt64

private def ProcessTable.applyChownPath (t : ProcessTable) (p : Process) (path : String)
    (uid gid : UInt64) : ProcessTable × UInt64 :=
  let (oldUid, oldGid) := t.ownerOf path
  let newUid := chownUidValue oldUid uid
  let newGid := chownGidValue oldGid gid
  if p.fsuid != 0 then
    if p.fsuid != oldUid then (t, errnoValue eperm)
    else if newUid != oldUid then (t, errnoValue eperm)
    else if newGid != oldGid &&
        !(p.fsgid == newGid || p.groups.contains newGid) then
      (t, errnoValue eperm)
    else ((t.setOwner path newUid newGid).inotifyNotifyObject path inAttrib, 0)
  else ((t.setOwner path newUid newGid).inotifyNotifyObject path inAttrib, 0)

def ProcessTable.fchownSyscall (t : ProcessTable) (pid fd owner group : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !(t.isDirPath desc.path || t.pathExists desc.path) then
                    (t, errnoValue enoent)
                  else t.applyChownPath p desc.path owner group
          | _ => (t, errnoValue ebadf)

def ProcessTable.fchownatSyscall (t : ProcessTable) (pid dirfd pathPtr owner group flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~(atSymlinkNofollow ||| atEmptyPath)) != 0 then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if pathPtr == 0 then (t, errnoValue efault)
        else
          match readCStringAt p.machine.cpu.mem pathPtr with
          | none => (t, errnoValue efault)
          | some raw =>
              if raw == "" then
                if (flags &&& atEmptyPath) == 0 then (t, errnoValue enoent)
                else
                  match p.fds.lookup dirfd with
                  | none => (t, errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .file fileId =>
                          match t.openFiles.lookup fileId with
                          | none => (t, errnoValue ebadf)
                          | some desc =>
                              if !(t.isDirPath desc.path || t.pathExists desc.path) then
                                (t, errnoValue enoent)
                              else t.applyChownPath p desc.path owner group
                      | _ => (t, errnoValue ebadf)
              else
                let baseRes : Except UInt64 String :=
                  if raw.startsWith "/" || dirfd == atFdcwd then .ok p.cwd
                  else t.dirfdBase p dirfd
                match baseRes with
                | .error e => (t, errnoValue e)
                | .ok base =>
                    if (flags &&& atSymlinkNofollow) != 0 then
                      let path := stripTrailingSlash (resolvePathWithCwd base raw)
                      if t.isSymlinkPath path then
                        t.applyChownPath p path owner group
                      else if !(t.isDirPath path || t.pathExists path) then
                        (t, errnoValue enoent)
                      else t.applyChownPath p path owner group
                    else
                      let resolved := resolvePathFollow base t.symlinks raw
                      if !(t.isDirPath resolved || t.pathExists resolved) then
                        (t, errnoValue enoent)
                      else t.applyChownPath p resolved owner group

def ProcessTable.fstatSyscall (t : ProcessTable) (pid fd statbuf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if statbuf == 0 then (t, errnoValue efault)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if desc.isDir then
                      let (ou, og) := t.ownerOf desc.path
                      let mem := writeDirStatStruct p.machine.cpu.mem statbuf
                        (t.modeOf desc.path true) ou.toUInt32 og.toUInt32
                      let p' := { p with machine := { p.machine with
                        cpu := { p.machine.cpu with mem := mem } } }
                      (t.replaceProcess pid p', 0)
                    else
                      match t.fsFind? desc.path with
                      | none => (t, errnoValue enoent)
                      | some content =>
                          let (ou, og) := t.ownerOf desc.path
                          let mem := writeFileStatStruct p.machine.cpu.mem statbuf
                            content.length (t.modeOf desc.path false) ou.toUInt32 og.toUInt32
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          (t.replaceProcess pid p', 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.faccessat2Syscall (t : ProcessTable) (pid dirfd pathPtr mode flags : UInt64) :
    ProcessTable × UInt64 :=
  if (mode &&& ~~~faccessModeMask) != 0 ||
      (flags &&& ~~~faccessat2SupportedFlagsMask) != 0 then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let want := mode.toUInt32 &&& 7
            if raw == "" then
              if (flags &&& atEmptyPath) == 0 then (t, errnoValue enoent)
              else
                match p.fds.lookup dirfd with
                | none => (t, errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match t.openFiles.lookup fileId with
                        | none => (t, errnoValue ebadf)
                        | some desc =>
                            if t.permAllowsAt p desc.path desc.isDir want then
                              (t, 0)
                            else (t, errnoValue eacces)
                    | _ => (t, 0)
            else if (flags &&& atSymlinkNofollow) != 0 then
              let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
              if t.isSymlinkPath path then
                if t.permAllowsMode p path 0x1FF want then (t, 0) else (t, errnoValue eacces)
              else if t.isDirPath path then
                if t.permAllowsAt p path true want then (t, 0)
                else (t, errnoValue eacces)
              else
                match t.fsFind? path with
                | some _ =>
                    if t.permAllowsAt p path false want then (t, 0)
                    else (t, errnoValue eacces)
                | none => (t, errnoValue enoent)
            else
              let resolved := resolvePathFollow p.cwd t.symlinks raw
              if t.isDirPath resolved then
                if t.permAllowsAt p resolved true want then (t, 0)
                else (t, errnoValue eacces)
              else
                match t.fsFind? resolved with
                | some _ =>
                    if t.permAllowsAt p resolved false want then (t, 0)
                    else (t, errnoValue eacces)
                | none => (t, errnoValue enoent)

def ProcessTable.timesSyscall (t : ProcessTable) (pid buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let ticks := nsToTicks t.virtualNs
      let mem :=
        if buf != 0 then
          let m := p.machine.cpu.mem.write64 buf ticks
          let m := m.write64 (buf + 8) 0
          let m := m.write64 (buf + 16) 0
          let m := m.write64 (buf + 24) 0
          m
        else p.machine.cpu.mem
      let p' := { p with machine := { p.machine with
        cpu := { p.machine.cpu with mem := mem } } }
      let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
      ({ t with entries := entries' }, ticks)

def ProcessTable.getrusageSyscall (t : ProcessTable) (pid who usagePtr : UInt64) :
    ProcessTable × UInt64 :=
  if who != rusageSelf && who != rusageChildren && who != rusageThread then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        if usagePtr == 0 then (t, errnoValue efault)
        else
          let mem0 := zeroProcessWords p.machine.cpu.mem usagePtr (rusageStructSize / 8)
          let active := who == rusageSelf || who == rusageThread
          let mem :=
            if active then writeProcessTimeval mem0 usagePtr t.virtualNs
            else mem0
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem } } }
          let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.sysinfoSyscall (t : ProcessTable) (pid infoPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if infoPtr == 0 then (t, errnoValue efault)
      else
        let mem0 := zeroProcessWords p.machine.cpu.mem infoPtr (sysinfoStructSize / 8)
        let mem := mem0.write64 (infoPtr + UInt64.ofNat sysinfoUptimeOffset)
          (t.virtualNs / nanosPerSec)
        let mem := mem.write64 (infoPtr + UInt64.ofNat sysinfoTotalramOffset)
          sysinfoTotalRam
        let mem := mem.write64 (infoPtr + UInt64.ofNat sysinfoFreeramOffset)
          sysinfoFreeRam
        let procs := UInt64.ofNat (t.entries.filter (fun e => e.2.exitCode.isNone)).length
        let mem := mem.write64 (infoPtr + UInt64.ofNat sysinfoProcsOffset) procs
        let mem := mem.write32 (infoPtr + UInt64.ofNat sysinfoMemUnitOffset)
          sysinfoMemUnit.toUInt32
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.unameSyscall (t : ProcessTable) (pid buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if buf == 0 then (t, errnoValue efault)
      else
        let mem := writeNewUtsnameWith p.machine.cpu.mem buf t.nodename t.domainname
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.setHostnameSyscall (t : ProcessTable) (pid ptr len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if len > UInt64.ofNat utsHostnameMaxLen then (t, errnoValue einval)
      else if len != 0 && ptr == 0 then (t, errnoValue efault)
      else
        let bytes := (List.range len.toNat).map (fun i =>
          p.machine.cpu.mem.read8 (ptr + UInt64.ofNat i))
        let name := String.fromUTF8! (ByteArray.mk bytes.toArray)
        ({ t with nodename := name }, 0)

def ProcessTable.setDomainnameSyscall (t : ProcessTable) (pid ptr len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if len > UInt64.ofNat utsHostnameMaxLen then (t, errnoValue einval)
      else if len != 0 && ptr == 0 then (t, errnoValue efault)
      else
        let bytes := (List.range len.toNat).map (fun i =>
          p.machine.cpu.mem.read8 (ptr + UInt64.ofNat i))
        let name := String.fromUTF8! (ByteArray.mk bytes.toArray)
        ({ t with domainname := name }, 0)

def ProcessTable.rtSigqueueinfoSyscall (t : ProcessTable) (pid pidArg signo uinfo : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else if signo == 0 then (t, 0)
  else if uinfo == 0 then (t, errnoValue efault)
  else
    let targetPid := if pidArg == 0 then pid else pidArg
    match t.find? pid, t.find? targetPid with
    | none, _ => (t, errnoValue esrch)
    | _, none => (t, errnoValue esrch)
    | some caller, some target =>
        let payload := readSiginfoBytes caller.machine.cpu.mem uinfo
        (t.replaceProcess targetPid
          { target with signals := target.signals.raiseQueued signo.toNat payload }, 0)

def ProcessTable.rtTgsigqueueinfoSyscall (t : ProcessTable) (pid tgid tid signo uinfo : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else if signo == 0 then (t, 0)
  else if uinfo == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some caller =>
        match t.findThread? tid with
        | none => (t, errnoValue esrch)
        | some (ownerPid, _) =>
            if tgid != 0 && tgid != ownerPid then (t, errnoValue esrch)
            else
              match t.find? ownerPid with
              | none => (t, errnoValue esrch)
              | some target =>
                  let payload := readSiginfoBytes caller.machine.cpu.mem uinfo
                  (t.replaceProcess ownerPid
                    { target with signals := target.signals.raiseQueued signo.toNat payload }, 0)

/-- Raise a thread-directed signal (tkill/tgkill) with SI_TKILL metadata. -/
def ProcessTable.raiseThreadSignal (t : ProcessTable) (tid signo : UInt64) :
    ProcessTable × UInt64 :=
  match t.findThread? tid with
  | none => (t, errnoValue esrch)
  | some (ownerPid, _) =>
      match t.find? ownerPid with
      | none => (t, errnoValue esrch)
      | some p =>
          if p.tid == tid then
            (t.replaceProcess ownerPid
              { p with signals := p.signals.raiseInfo signo.toNat siTkillCode }, 0)
          else
            let threads' := p.threads.map (fun th =>
              if th.tid == tid then
                { th with signals := th.signals.raiseInfo signo.toNat siTkillCode }
              else th)
            (t.replaceProcess ownerPid { p with threads := threads' }, 0)

def ProcessTable.tkillSyscall (t : ProcessTable) (tid signo : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else if signo == 0 then (t, 0)
  else t.raiseThreadSignal tid signo

def ProcessTable.tgkillSyscall (t : ProcessTable) (tgid tid signo : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else if signo == 0 then (t, 0)
  else
    match t.findThread? tid with
    | none => (t, errnoValue esrch)
    | some (ownerPid, _) =>
        if tgid != 0 && tgid != ownerPid then (t, errnoValue esrch)
        else t.raiseThreadSignal tid signo

def ProcessTable.rtSigsuspendSyscall (t : ProcessTable) (pid maskPtr sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if sigsetsize != 8 then (t, errnoValue einval)
      else if maskPtr == 0 then (t, errnoValue efault)
      else
        let oldMask := p.signals.blocked
        let newMask := (p.machine.cpu.mem.read64 maskPtr) &&&
          ~~~(sigBit sigKill ||| sigBit sigStop)
        let pSwitched := { p with signals := { p.signals with blocked := newMask } }
        match pSwitched.deliverSignalToHandlerWithSavedMask oldMask with
        | some (_, pDelivered) =>
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, pDelivered) else e)
            ({ t with entries := entries' }, errnoValue eintr)
        | none => (t, errnoValue eintr)

def ProcessTable.rtSigpendingSyscall (t : ProcessTable) (pid setPtr sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if sigsetsize != 8 then (t, errnoValue einval)
      else if setPtr == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem.write64 setPtr (p.signals.pending &&& p.signals.blocked)
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.rtSigtimedwaitSyscall (t : ProcessTable) (pid setPtr infoPtr timeoutPtr
    sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if sigsetsize != 8 then (t, errnoValue einval)
      else if setPtr == 0 then (t, errnoValue efault)
      else
        let setMask := p.machine.cpu.mem.read64 setPtr
        let timeoutNsOpt : Option UInt64 :=
          if timeoutPtr == 0 then none
          else timespecToNs (p.machine.cpu.mem.read64 timeoutPtr)
            (p.machine.cpu.mem.read64 (timeoutPtr + 8))
        if timeoutPtr != 0 && timeoutNsOpt.isNone then (t, errnoValue einval)
        else
          match t.consumeSigtimedwait pid setMask infoPtr with
          | some res => res
          | none =>
              if timeoutPtr != 0 && timeoutNsOpt == some 0 then
                (t, errnoValue eagain)
              else
                let target :=
                  match timeoutNsOpt with
                  | some ns =>
                      if t.virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                      else t.virtualNs + ns
                  | none =>
                      match earliestItimerDeadline p t.virtualNs with
                      | some d => d
                      | none => t.virtualNs
                let tAdv := t.advanceVirtualTime target
                match tAdv.consumeSigtimedwait pid setMask infoPtr with
                | some res => res
                | none => (tAdv, errnoValue eagain)

def ProcessTable.clockGettimeSyscall (t : ProcessTable) (pid clockid ts : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockid then (t, errnoValue einval)
      else if ts == 0 then (t, errnoValue efault)
      else
        let now := clockNowNsWith t.realtimeBaseNs clockid t.virtualNs
        let mem := p.machine.cpu.mem.write64 ts (now / nanosPerSec)
        let mem := mem.write64 (ts + 8) (now % nanosPerSec)
        let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.clockGetresSyscall (t : ProcessTable) (pid clockid res : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockid then (t, errnoValue einval)
      else
        let mem := p.machine.cpu.mem
        let mem := if res != 0 then (mem.write64 res 0).write64 (res + 8) clockResolutionNs else mem
        let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.clockNanosleepSyscall (t : ProcessTable) (pid clockid flags req rem : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockid then (t, errnoValue einval)
      else if (flags &&& ~~~timerAbstime) != 0 then (t, errnoValue einval)
      else if req == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        let sec := mem.read64 req
        let nsec := mem.read64 (req + 8)
        match timespecToNs sec nsec with
        | none => (t, errnoValue einval)
        | some valueNs =>
            let nowV := t.virtualNs
            let nowClock := clockNowNsWith t.realtimeBaseNs clockid nowV
            let delta :=
              if (flags &&& timerAbstime) != 0 then
                if valueNs > nowClock then valueNs - nowClock else 0
              else valueNs
            let target :=
              if nowV > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
              else nowV + delta
            let mem' := if rem != 0 then (mem.write64 rem 0).write64 (rem + 8) 0 else mem
            let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem' } } }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            let t1 := { t with entries := entries' }
            (t1.advanceVirtualTime target, 0)

def ProcessTable.signalfdFind? (t : ProcessTable) (signalFdId : UInt64) : Option SignalFdState :=
  (t.signalfds.find? (fun e => e.1 == signalFdId)).map (·.2)

def ProcessTable.signalfdSet (t : ProcessTable) (signalFdId : UInt64)
    (state : SignalFdState) : ProcessTable :=
  { t with signalfds := t.signalfds.map (fun e =>
      if e.1 == signalFdId then (e.1, state) else e) }

def ProcessTable.signalfd4Syscall (t : ProcessTable) (pid fd maskPtr sizemask flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if sizemask != 8 then (t, errnoValue einval)
      else if (flags &&& ~~~signalfdFlagsMask) != 0 then (t, errnoValue einval)
      else if maskPtr == 0 then (t, errnoValue efault)
      else if fd != 0xFFFFFFFFFFFFFFFF then
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .signalfd signalFdId =>
                let mask := p.machine.cpu.mem.read64 maskPtr
                if (mask &&& (sigBit sigKill ||| sigBit sigStop)) != 0 then
                  (t, errnoValue einval)
                else
                  match t.signalfdFind? signalFdId with
                  | none => (t, errnoValue ebadf)
                  | some sf => (t.signalfdSet signalFdId { sf with mask := mask }, fd)
            | _ => (t, errnoValue einval)
      else
        let mask := p.machine.cpu.mem.read64 maskPtr
        if (mask &&& (sigBit sigKill ||| sigBit sigStop)) != 0 then (t, errnoValue einval)
        else
          let cloexec := (flags &&& sfdCloexec) != 0
          match p.fds.alloc p.fdLimit (.signalfd t.nextSignalFdId) cloexec with
          | none => (t, errnoValue emfile)
          | some (newfd, fds') =>
              let sf : SignalFdState :=
                { mask := mask, nonblock := (flags &&& sfdNonblock) != 0 }
              let p' := { p with fds := fds' }
              let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
              ({ t with entries := entries', signalfds := t.signalfds ++ [(t.nextSignalFdId, sf)], nextSignalFdId := t.nextSignalFdId + 1 }, newfd)

def ProcessTable.socketFind? (t : ProcessTable) (socketId : UInt64) : Option SocketState :=
  (t.sockets.find? (fun e => e.1 == socketId)).map (·.2)

def ProcessTable.socketSet (t : ProcessTable) (socketId : UInt64) (state : SocketState) : ProcessTable :=
  { t with sockets := t.sockets.map (fun e => if e.1 == socketId then (e.1, state) else e) }

def ProcessTable.socketRefExists (t : ProcessTable) (socketId : UInt64) : Bool :=
  t.entries.any (fun e => e.2.fds.any (fun fd =>
    match fd.2.kind with
    | .socket id => id == socketId
    | _ => false))

def parseSockaddrIn (mem : Memory) (addr : UInt64) (addrlen : UInt64) : Option UInt32 :=
  if addr == 0 || addrlen < 8 then none
  else
    let fam := (mem.read8 addr).toNat ||| ((mem.read8 (addr + 1)).toNat <<< 8)
    if fam != 2 then none
    else
      let hi := (mem.read8 (addr + 2)).toUInt32
      let lo := (mem.read8 (addr + 3)).toUInt32
      let port := (hi <<< 8) ||| lo
      let ip := mem.read32 (addr + 4)
      if ip != loopbackAddr && ip != 0 then none else some port

def writeSockaddrIn (mem : Memory) (addr : UInt64) (port : UInt32) : Memory :=
  let m := mem.write32 addr 2
  let m := m.write8 (addr + 2) (UInt8.ofNat (((port >>> 8) &&& 0xFF).toNat))
  let m := m.write8 (addr + 3) (UInt8.ofNat ((port &&& 0xFF).toNat))
  let m := m.write32 (addr + 4) loopbackAddr
  fdZeroBytesAt m (addr + 8) 8

def ProcessTable.sendtoSyscall (t : ProcessTable) (pid fd buf len flags addr addrlen : UInt64) :
    ProcessTable × UInt64 :=
  let _ := flags
  let _ := addr
  let _ := addrlen
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let countNat := min len.toNat 16_777_216
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if st.writeShutdown then (t, errnoValue epipe)
                  else
                    match st.peerId with
                    | none => (t, errnoValue enotconn)
                    | some peerId =>
                        if !t.socketRefExists peerId then (t, errnoValue epipe)
                        else
                          match t.socketFind? peerId with
                          | none => (t, errnoValue epipe)
                          | some peerSt =>
                              let data := fdReadBytesAt p.machine.cpu.mem buf countNat
                              let peerSt' := { peerSt with recvQueue := peerSt.recvQueue ++ data }
                              (t.socketSet peerId peerSt', UInt64.ofNat countNat)
          | _ => (t, errnoValue ebadf)

def ProcessTable.recvfromSyscall (t : ProcessTable) (pid fd buf len flags srcAddr srcAddrlen : UInt64) :
    ProcessTable × UInt64 :=
  let _ := flags
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let countNat := min len.toNat 16_777_216
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if srcAddr != 0 && srcAddrlen == 0 then (t, errnoValue efault)
                  else if st.readShutdown then (t, 0)
                  else
                    match st.peerId with
                    | none => (t, errnoValue enotconn)
                    | some peerId =>
                        if !t.socketRefExists peerId then (t, 0)
                        else if st.recvQueue.isEmpty then (t, errnoValue eagain)
                        else if countNat == 0 then (t, 0)
                        else
                          let n := min countNat st.recvQueue.length
                          let data := st.recvQueue.take n
                          let rest := st.recvQueue.drop n
                          let mem0 := fdWriteBytesAt p.machine.cpu.mem buf data
                          let peerPort := match t.socketFind? peerId with
                            | some ps => ps.localPort
                            | none => 0
                          let mem1 :=
                            if srcAddr != 0 && st.domain == afInet then
                              writeSockaddrIn mem0 srcAddr peerPort
                            else mem0
                          let mem2 :=
                            if srcAddr != 0 && srcAddrlen != 0 then
                              mem1.write32 srcAddrlen
                                (if st.domain == afInet then 16 else 0)
                            else mem1
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem2 } } }
                          let entries' := t.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          let t1 := { t with entries := entries' }
                          (t1.socketSet socketId { st with recvQueue := rest },
                            UInt64.ofNat n)
          | _ => (t, errnoValue ebadf)

def ProcessTable.sendmsgSyscall (t : ProcessTable) (pid fd msgPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := flags
  if msgPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let iov := mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
        let iovlen := (mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
        match gatherIovecBytesAt mem iov iovlen with
        | none => (t, errnoValue einval)
        | some data =>
            match p.fds.lookup fd with
            | none => (t, errnoValue ebadf)
            | some entry =>
                match entry.kind with
                | .socket socketId =>
                    match t.socketFind? socketId with
                    | none => (t, errnoValue ebadf)
                    | some st =>
                        if st.writeShutdown then (t, errnoValue epipe)
                        else
                          match st.peerId with
                          | none => (t, errnoValue enotconn)
                          | some peerId =>
                              if !t.socketRefExists peerId then (t, errnoValue epipe)
                              else
                                match t.socketFind? peerId with
                                | none => (t, errnoValue epipe)
                                | some peerSt =>
                                    let peerSt' := { peerSt with
                                      recvQueue := peerSt.recvQueue ++ data }
                                    (t.socketSet peerId peerSt',
                                      UInt64.ofNat data.length)
                | _ => (t, errnoValue ebadf)

def ProcessTable.recvmsgSyscall (t : ProcessTable) (pid fd msgPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := flags
  if msgPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let destName := mem.read64 (msgPtr + UInt64.ofNat msghdrNameOffset)
        let nameCap := mem.read32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
        let iov := mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
        let iovlen := (mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
        match iovecTotalBytes mem iov iovlen with
        | none => (t, errnoValue einval)
        | some totalU64 =>
            if totalU64 > 16_777_216 then (t, errnoValue einval)
            else
              match p.fds.lookup fd with
              | none => (t, errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match t.socketFind? socketId with
                      | none => (t, errnoValue ebadf)
                      | some st =>
                          if st.readShutdown then (t, 0)
                          else
                            match st.peerId with
                            | none => (t, errnoValue enotconn)
                            | some peerId =>
                                if !t.socketRefExists peerId then (t, 0)
                                else if st.recvQueue.isEmpty then (t, errnoValue eagain)
                                else if totalU64.toNat == 0 then (t, 0)
                                else
                                  let n := min totalU64.toNat st.recvQueue.length
                                  let chunk := st.recvQueue.take n
                                  match scatterIovecBytesAt mem iov iovlen chunk with
                                  | none => (t, errnoValue einval)
                                  | some (mem1, got) =>
                                      let peerPort := match t.socketFind? peerId with
                                        | some ps => ps.localPort
                                        | none => 0
                                      let mem2 :=
                                        if destName != 0 && st.domain == afInet &&
                                            nameCap >= 16 then
                                          writeSockaddrIn mem1 destName peerPort
                                        else mem1
                                      let mem3 :=
                                        if destName != 0 then
                                          (mem2.write32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
                                            (if st.domain == afInet then (16 : UInt32) else 0)).write32
                                            (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                                        else mem2.write32
                                          (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                                      let mem4 := mem3.write64
                                        (msgPtr + UInt64.ofNat msghdrControllenOffset) 0
                                      let p' := { p with machine := { p.machine with
                                        cpu := { p.machine.cpu with mem := mem4 } } }
                                      let entries' := t.entries.map (fun e =>
                                        if e.1 == pid then (e.1, p') else e)
                                      let t1 := { t with entries := entries' }
                                      (t1.socketSet socketId { st with
                                        recvQueue := st.recvQueue.drop n },
                                        UInt64.ofNat got)
                  | _ => (t, errnoValue ebadf)

private def ProcessTable.setProcessMemory (t : ProcessTable) (pid : UInt64)
    (mem : Memory) : ProcessTable :=
  match t.find? pid with
  | none => t
  | some p =>
      let p' := { p with machine := { p.machine with
        cpu := { p.machine.cpu with mem := mem } } }
      { t with entries := t.entries.map (fun e =>
          if e.1 == pid then (e.1, p') else e) }

def ProcessTable.sendmmsgSyscall (t : ProcessTable) (pid fd msgvec vlen flags : UInt64) :
    ProcessTable × UInt64 :=
  let count := min vlen.toNat iovMaxCount.toNat
  let rec go (i doneCount : Nat) (t1 : ProcessTable) : ProcessTable × UInt64 :=
    if i >= count then (t1, UInt64.ofNat doneCount)
    else
      let msgPtr := msgvec + UInt64.ofNat (i * mmsghdrSize)
      let (t2, res) := t1.sendmsgSyscall pid fd msgPtr flags
      if isError res then
        if doneCount == 0 then (t2, res) else (t2, UInt64.ofNat doneCount)
      else
        let mem := match t2.find? pid with
          | some p => p.machine.cpu.mem.write32
              (msgPtr + UInt64.ofNat mmsghdrMsgLenOffset) res.toUInt32
          | none => Memory.zero
        go (i + 1) (doneCount + 1) (t2.setProcessMemory pid mem)
  if count == 0 then (t, 0) else go 0 0 t

def ProcessTable.recvmmsgSyscall (t : ProcessTable) (pid fd msgvec vlen flags timeoutPtr : UInt64) :
    ProcessTable × UInt64 :=
  let count := min vlen.toNat iovMaxCount.toNat
  let timeoutBad := timeoutPtr != 0 &&
    (match t.find? pid with
     | some p => p.machine.cpu.mem.read64 (timeoutPtr + 8) >= nanosPerSec
     | none => false)
  let rec go (i doneCount : Nat) (t1 : ProcessTable) : ProcessTable × UInt64 :=
    if i >= count then (t1, UInt64.ofNat doneCount)
    else
      let msgPtr := msgvec + UInt64.ofNat (i * mmsghdrSize)
      let (t2, res) := t1.recvmsgSyscall pid fd msgPtr flags
      if isError res then
        if doneCount == 0 then (t2, res) else (t2, UInt64.ofNat doneCount)
      else
        let mem := match t2.find? pid with
          | some p => p.machine.cpu.mem.write32
              (msgPtr + UInt64.ofNat mmsghdrMsgLenOffset) res.toUInt32
          | none => Memory.zero
        go (i + 1) (doneCount + 1) (t2.setProcessMemory pid mem)
  if timeoutBad then (t, errnoValue einval)
  else if count == 0 then (t, 0) else go 0 0 t

def ProcessTable.socketSyscall (t : ProcessTable) (pid domain typeArg protocol : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let baseType := typeArg &&& sockTypeMask
      if domain != afUnix && domain != afInet then (t, errnoValue eafnosupport)
      else if baseType != sockStream then (t, errnoValue esocktnosupport)
      else if protocol != 0 then (t, errnoValue eprotonosupport)
      else if (typeArg &&& ~~~(sockTypeMask ||| sockFlagsMask)) != 0 then (t, errnoValue einval)
      else
        let cloexec := (typeArg &&& sockCloexec) != 0
        match p.fds.alloc p.fdLimit (.socket t.nextSocketId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let st : SocketState := { domain := domain, nonblock := (typeArg &&& sockNonblock) != 0 }
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries', sockets := t.sockets ++ [(t.nextSocketId, st)], nextSocketId := t.nextSocketId + 1 }, fd)

def ProcessTable.socketpairSyscall (t : ProcessTable) (pid domain typeArg protocol svPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let baseType := typeArg &&& sockTypeMask
      if domain != afUnix then (t, errnoValue eafnosupport)
      else if baseType != sockStream then (t, errnoValue esocktnosupport)
      else if protocol != 0 then (t, errnoValue eprotonosupport)
      else if (typeArg &&& ~~~(sockTypeMask ||| sockFlagsMask)) != 0 then (t, errnoValue einval)
      else
        let cloexec := (typeArg &&& sockCloexec) != 0
        let nonblock := (typeArg &&& sockNonblock) != 0
        match p.fds.alloc p.fdLimit (.socket t.nextSocketId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd0, fds1) =>
            match fds1.alloc p.fdLimit (.socket (t.nextSocketId + 1)) cloexec with
            | none => (t, errnoValue emfile)
            | some (fd1, fds2) =>
                let mem := (p.machine.cpu.mem.write32 svPtr fd0.toUInt32).write32 (svPtr + 4) fd1.toUInt32
                let st0 : SocketState := { domain := domain, nonblock := nonblock, peerId := some (t.nextSocketId + 1) }
                let st1 : SocketState := { domain := domain, nonblock := nonblock, peerId := some t.nextSocketId }
                let p' := { p with fds := fds2, machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries', sockets := t.sockets ++ [(t.nextSocketId, st0), (t.nextSocketId + 1, st1)], nextSocketId := t.nextSocketId + 2 }, 0)

def ProcessTable.bindSyscall (t : ProcessTable) (pid fd addr addrlen : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if st.domain != afInet then (t, errnoValue eafnosupport)
                  else if st.bound then (t, errnoValue einval)
                  else if addr == 0 then (t, errnoValue efault)
                  else
                    match parseSockaddrIn p.machine.cpu.mem addr addrlen with
                    | none => (t, errnoValue einval)
                    | some parsedPort =>
                        let port := if parsedPort == 0 then t.nextEphemeralPort else parsedPort
                        let inUse := t.sockets.any (fun e =>
                          e.1 != socketId && e.2.bound && e.2.localPort == port)
                        if inUse then (t, errnoValue eaddrinuse)
                        else
                          let st' := { st with bound := true, localIp := loopbackAddr, localPort := port }
                          let t1 := t.socketSet socketId st'
                          if parsedPort == 0 then
                            ({ t1 with nextEphemeralPort := t.nextEphemeralPort + 1 }, 0)
                          else (t1, 0)
          | _ => (t, errnoValue ebadf)

def ProcessTable.listenSyscall (t : ProcessTable) (pid fd backlog : UInt64) :
    ProcessTable × UInt64 :=
  let _ := backlog
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if !st.bound then (t, errnoValue einval)
                  else (t.socketSet socketId { st with listening := true }, 0)
          | _ => (t, errnoValue ebadf)

def ProcessTable.connectSyscall (t : ProcessTable) (pid fd addr addrlen : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if st.peerId.isSome then (t, errnoValue eisconn)
                  else if addr == 0 then (t, errnoValue efault)
                  else
                    match parseSockaddrIn p.machine.cpu.mem addr addrlen with
                    | none => (t, errnoValue einval)
                    | some port =>
                        match t.sockets.find? (fun e =>
                          e.2.domain == afInet && e.2.listening && e.2.localPort == port) with
                        | none => (t, errnoValue econnrefused)
                        | some (listenerId, listener) =>
                            let serverId := t.nextSocketId
                            let clientState := { st with bound := true, localIp := loopbackAddr, localPort := t.nextEphemeralPort, peerId := some serverId }
                            let serverState : SocketState := { domain := afInet, localIp := listener.localIp, localPort := listener.localPort, bound := true, peerId := some socketId }
                            let sockets' := t.sockets.map (fun e =>
                              if e.1 == socketId then (e.1, clientState)
                              else if e.1 == listenerId then
                                (e.1, { listener with backlog := listener.backlog ++ [serverId] })
                              else e) ++ [(serverId, serverState)]
                            ({ t with sockets := sockets', nextSocketId := t.nextSocketId + 1, nextEphemeralPort := t.nextEphemeralPort + 1 }, 0)
          | _ => (t, errnoValue ebadf)

def ProcessTable.accept4Syscall (t : ProcessTable) (pid fd addrPtr addrlenPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if !st.listening then (t, errnoValue einval)
                  else if (flags &&& ~~~(sockCloexec ||| sockNonblock)) != 0 then
                    (t, errnoValue einval)
                  else
                    match st.backlog with
                    | [] => (t, errnoValue eagain)
                    | serverId :: rest =>
                        let cloexec := (flags &&& sockCloexec) != 0
                        let nonblock := (flags &&& sockNonblock) != 0
                        match p.fds.alloc p.fdLimit (.socket serverId) cloexec with
                        | none => (t, errnoValue emfile)
                        | some (newfd, fds') =>
                            let t1 := t.socketSet socketId { st with backlog := rest }
                            let t2 := match t1.socketFind? serverId with
                              | some ss => t1.socketSet serverId
                                  { ss with nonblock := ss.nonblock || nonblock }
                              | none => t1
                            let peerPort := match t2.socketFind? serverId with
                              | some ss => match ss.peerId with
                                  | some cid => match t2.socketFind? cid with
                                      | some cs => cs.localPort
                                      | none => 0
                                  | none => 0
                              | none => 0
                            let mem := if addrPtr != 0 then
                                writeSockaddrIn p.machine.cpu.mem addrPtr peerPort
                              else p.machine.cpu.mem
                            let mem := if addrlenPtr != 0 then mem.write32 addrlenPtr 16 else mem
                            let p' := { p with fds := fds', machine := { p.machine with
                              cpu := { p.machine.cpu with mem := mem } } }
                            let entries' := t2.entries.map (fun e =>
                              if e.1 == pid then (e.1, p') else e)
                            ({ t2 with entries := entries' }, newfd)
          | _ => (t, errnoValue ebadf)

def ProcessTable.socknameSyscall (t : ProcessTable) (pid fd addrPtr addrlenPtr : UInt64) (peer : Bool) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if addrPtr == 0 || addrlenPtr == 0 then (t, errnoValue efault)
                  else
                    let target? := if peer then
                        match st.peerId with
                        | some pid2 => t.socketFind? pid2
                        | none => none
                      else some st
                    match target? with
                    | none => (t, errnoValue enotconn)
                    | some target =>
                        let mem := writeSockaddrIn p.machine.cpu.mem addrPtr target.localPort
                        let mem := mem.write32 addrlenPtr 16
                        let p' := { p with machine := { p.machine with
                          cpu := { p.machine.cpu with mem := mem } } }
                        let entries' := t.entries.map (fun e =>
                          if e.1 == pid then (e.1, p') else e)
                        ({ t with entries := entries' }, 0)
          | _ => (t, errnoValue ebadf)

def ProcessTable.setsockoptSyscall (t : ProcessTable) (pid fd level optname optval optlen : UInt64) :
    ProcessTable × UInt64 :=
  let _ := optname
  let _ := optval
  let _ := optlen
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if level != solSocket then (t, errnoValue eopnotsupp)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .socket _ => (t, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.getsockoptSyscall (t : ProcessTable) (pid fd level optname optval optlen : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if level != solSocket then (t, errnoValue eopnotsupp)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .socket _ =>
                if optval == 0 || optlen == 0 then (t, errnoValue efault)
                else
                  let len := p.machine.cpu.mem.read32 optlen
                  if len < 4 then (t, errnoValue einval)
                  else
                    let val := if optname == soReuseAddr then 1 else 0
                    let mem := p.machine.cpu.mem.write32 optval val
                    let mem := mem.write32 optlen 4
                    let p' := { p with machine := { p.machine with
                      cpu := { p.machine.cpu with mem := mem } } }
                    let entries' := t.entries.map (fun e =>
                      if e.1 == pid then (e.1, p') else e)
                    ({ t with entries := entries' }, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.shutdownSyscall (t : ProcessTable) (pid fd how : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if how > shutRdwr then (t, errnoValue einval)
                  else
                    let readOff := how == shutRd || how == shutRdwr
                    let writeOff := how == shutWr || how == shutRdwr
                    let st' := { st with readShutdown := st.readShutdown || readOff, writeShutdown := st.writeShutdown || writeOff }
                    (t.socketSet socketId st', 0)
          | _ => (t, errnoValue ebadf)

def ProcessTable.processVmReadvSyscall (t : ProcessTable) (pid targetPid localIov liovcnt
    remoteIov riovcnt flags : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid, t.find? targetPid with
    | none, _ => (t, errnoValue esrch)
    | _, none => (t, errnoValue esrch)
    | some localProc, some remoteProc =>
        match iovecTotalBytes remoteProc.machine.cpu.mem remoteIov riovcnt.toNat with
        | none => (t, errnoValue einval)
        | some totalU =>
          match gatherIovecBytesAt remoteProc.machine.cpu.mem remoteIov riovcnt.toNat with
          | none => (t, errnoValue einval)
          | some dataAll =>
            let data := dataAll.take (min totalU.toNat 16_777_216)
            match scatterIovecBytesAt localProc.machine.cpu.mem localIov liovcnt.toNat data with
            | none => (t, errnoValue einval)
            | some (mem', written) =>
              let local' := { localProc with machine := { localProc.machine with
                cpu := { localProc.machine.cpu with mem := mem' } } }
              let entries' := t.entries.map (fun e =>
                if e.1 == pid then (e.1, local') else e)
              ({ t with entries := entries' }, UInt64.ofNat written)

def ProcessTable.processVmWritevSyscall (t : ProcessTable) (pid targetPid localIov liovcnt
    remoteIov riovcnt flags : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid, t.find? targetPid with
    | none, _ => (t, errnoValue esrch)
    | _, none => (t, errnoValue esrch)
    | some localProc, some remoteProc =>
        match iovecTotalBytes localProc.machine.cpu.mem localIov liovcnt.toNat with
        | none => (t, errnoValue einval)
        | some totalU =>
          match gatherIovecBytesAt localProc.machine.cpu.mem localIov liovcnt.toNat with
          | none => (t, errnoValue einval)
          | some dataAll =>
            let data := dataAll.take (min totalU.toNat 16_777_216)
            match scatterIovecBytesAt remoteProc.machine.cpu.mem remoteIov riovcnt.toNat data with
            | none => (t, errnoValue einval)
            | some (mem', written) =>
              let remote' := { remoteProc with machine := { remoteProc.machine with
                cpu := { remoteProc.machine.cpu with mem := mem' } } }
              let entries' := t.entries.map (fun e =>
                if e.1 == targetPid then (e.1, remote') else e)
              ({ t with entries := entries' }, UInt64.ofNat written)

def ProcessTable.copyFileRangeSyscall (t : ProcessTable) (pid fdIn offIn fdOut offOut len flags : UInt64) :
    ProcessTable × UInt64 :=
  let lenNat := min len.toNat 16_777_216
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if flags != 0 then (t, errnoValue einval)
      else
        match p.fds.lookup fdIn, p.fds.lookup fdOut with
        | none, _ => (t, errnoValue ebadf)
        | _, none => (t, errnoValue ebadf)
        | some inEntry, some outEntry =>
            match inEntry.kind, outEntry.kind with
            | .file inFileId, .file outFileId =>
                match t.openFiles.lookup inFileId, t.openFiles.lookup outFileId with
                | none, _ => (t, errnoValue ebadf)
                | _, none => (t, errnoValue ebadf)
                | some inDesc, some outDesc =>
                    if !inDesc.readable || !outDesc.writable then (t, errnoValue ebadf)
                    else
                      let explicitIn := offIn != 0
                      let explicitOut := offOut != 0
                      let inOffsetVal :=
                        if explicitIn then p.machine.cpu.mem.read64 offIn
                        else UInt64.ofNat inDesc.offset
                      let outOffsetVal :=
                        if explicitOut then p.machine.cpu.mem.read64 offOut
                        else UInt64.ofNat outDesc.offset
                      if (explicitIn && isError inOffsetVal) ||
                          (explicitOut && isError outOffsetVal) then
                        (t, errnoValue einval)
                      else
                        let inOff := inOffsetVal.toNat
                        let outOff := outOffsetVal.toNat
                        let tSynced := { t with filesystem :=
                          flushSharedMappingsPath p inDesc.path t.filesystem }
                        match tSynced.fsFind? inDesc.path with
                        | none => (tSynced, errnoValue ebadf)
                        | some inContent =>
                            match tSynced.fsFind? outDesc.path with
                            | none => (tSynced, errnoValue ebadf)
                            | some outContent =>
                                let n := if inOff >= inContent.length then 0
                                  else min lenNat (inContent.length - inOff)
                                let chunk := (inContent.drop inOff).take n
                                let outContent' := writeListAt outContent outOff chunk
                                let fs' := tSynced.fsSet outDesc.path outContent'
                                let newInOff := inOff + n
                                let newOutOff := outOff + n
                                let ofs1 :=
                                  if explicitIn then fs'.openFiles
                                  else fs'.openFiles.setEntry inFileId
                                    { inDesc with offset := newInOff }
                                let ofs2 :=
                                  if explicitOut then ofs1
                                  else ofs1.setEntry outFileId
                                    { outDesc with offset := newOutOff }
                                let mem1 :=
                                  if explicitIn then
                                    p.machine.cpu.mem.write64 offIn (UInt64.ofNat newInOff)
                                  else p.machine.cpu.mem
                                let mem :=
                                  if explicitOut then
                                    mem1.write64 offOut (UInt64.ofNat newOutOff)
                                  else mem1
                                let p' := { p with machine := { p.machine with
                                  cpu := { p.machine.cpu with mem := mem } } }
                                let entries' := fs'.entries.map (fun e =>
                                  if e.1 == pid then (e.1, p') else e)
                                ({ fs' with entries := entries', openFiles := ofs2 },
                                  UInt64.ofNat n)
            | _, _ => (t, errnoValue einval)

def ProcessTable.sendfileSyscall (t : ProcessTable) (pid outFd inFd offsetPtr count : UInt64) :
    ProcessTable × UInt64 :=
  let countNat := min count.toNat 16_777_216
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup outFd, p.fds.lookup inFd with
      | none, _ => (t, errnoValue ebadf)
      | _, none => (t, errnoValue ebadf)
      | some outEntry, some inEntry =>
          match inEntry.kind with
          | .file inFileId =>
              match t.openFiles.lookup inFileId with
              | none => (t, errnoValue ebadf)
              | some inDesc =>
                  if !inDesc.readable then (t, errnoValue ebadf)
                  else
                    let explicitOffset := offsetPtr != 0
                    let offsetVal :=
                      if explicitOffset then p.machine.cpu.mem.read64 offsetPtr
                      else UInt64.ofNat inDesc.offset
                    if explicitOffset && isError offsetVal then (t, errnoValue einval)
                    else
                      let inOff := offsetVal.toNat
                      let tSynced :=
                        { t with filesystem := flushSharedMappingsPath p inDesc.path t.filesystem }
                      match tSynced.fsFind? inDesc.path with
                      | none => (t, errnoValue ebadf)
                      | some content =>
                          let n := if inOff >= content.length then 0
                            else min countNat (content.length - inOff)
                          let chunk := (content.drop inOff).take n
                          let newInOff := inOff + n
                          match outEntry.kind with
                          | .file outFileId =>
                              match tSynced.openFiles.lookup outFileId with
                              | none => (tSynced, errnoValue ebadf)
                              | some outDesc =>
                                  if !outDesc.writable then (tSynced, errnoValue ebadf)
                                  else
                                    match tSynced.fsFind? outDesc.path with
                                    | none => (tSynced, errnoValue ebadf)
                                    | some outContent =>
                                        let writeOffset :=
                                          if (outDesc.statusFlags &&& oAppend) != 0 then outContent.length
                                          else outDesc.offset
                                        let outContent' := writeListAt outContent writeOffset chunk
                                        let fs' := tSynced.fsSet outDesc.path outContent'
                                        let ofs1 := fs'.openFiles.setEntry outFileId
                                          { outDesc with offset := writeOffset + n }
                                        let ofs2 :=
                                          if explicitOffset then ofs1
                                          else ofs1.setEntry inFileId { inDesc with offset := newInOff }
                                        let mem :=
                                          if explicitOffset then
                                            p.machine.cpu.mem.write64 offsetPtr (UInt64.ofNat newInOff)
                                          else p.machine.cpu.mem
                                        let p' := { p with machine := { p.machine with
                                          cpu := { p.machine.cpu with mem := mem } } }
                                        let entries' := fs'.entries.map (fun e =>
                                          if e.1 == pid then (e.1, p') else e)
                                        ({ fs' with entries := entries', openFiles := ofs2 },
                                          UInt64.ofNat n)
                          | .socket socketId =>
                              match tSynced.socketFind? socketId with
                              | none => (tSynced, errnoValue ebadf)
                              | some st =>
                                  if st.writeShutdown then (tSynced, errnoValue epipe)
                                  else
                                    match st.peerId with
                                    | none => (tSynced, errnoValue enotconn)
                                    | some peerId =>
                                        if !tSynced.socketRefExists peerId then
                                          (tSynced, errnoValue epipe)
                                        else
                                          match tSynced.socketFind? peerId with
                                          | none => (tSynced, errnoValue epipe)
                                          | some peerSt =>
                                              let t1 := tSynced.socketSet peerId
                                                { peerSt with recvQueue := peerSt.recvQueue ++ chunk }
                                              let ofs' :=
                                                if explicitOffset then t1.openFiles
                                                else t1.openFiles.setEntry inFileId
                                                  { inDesc with offset := newInOff }
                                              let mem :=
                                                if explicitOffset then
                                                  p.machine.cpu.mem.write64 offsetPtr
                                                    (UInt64.ofNat newInOff)
                                                else p.machine.cpu.mem
                                              let p' := { p with machine := { p.machine with
                                                cpu := { p.machine.cpu with mem := mem } } }
                                              let entries' := t1.entries.map (fun e =>
                                                if e.1 == pid then (e.1, p') else e)
                                              ({ t1 with entries := entries', openFiles := ofs' },
                                                UInt64.ofNat n)
                          | _ => (tSynced, errnoValue einval)
          | _ => (t, errnoValue einval)

def ProcessTable.eventfdFind? (t : ProcessTable) (eventId : UInt64) : Option EventFdState :=
  (t.eventfds.find? (fun e => e.1 == eventId)).map (·.2)

def ProcessTable.eventfdSet (t : ProcessTable) (eventId : UInt64) (state : EventFdState) : ProcessTable :=
  { t with eventfds := t.eventfds.map (fun e => if e.1 == eventId then (e.1, state) else e) }

def ProcessTable.eventfd2Syscall (t : ProcessTable) (pid initval flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (flags &&& ~~~eventfdValidFlagsMask) != 0 then (t, errnoValue einval)
      else
        let cloexec := (flags &&& efdCloexec) != 0
        match p.fds.alloc p.fdLimit (.eventfd t.nextEventFdId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let state : EventFdState :=
              { counter := initval &&& 0xFFFFFFFF,
                semaphore := (flags &&& efdSemaphore) != 0,
                nonblock := (flags &&& efdNonblock) != 0 }
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries', eventfds := t.eventfds ++ [(t.nextEventFdId, state)], nextEventFdId := t.nextEventFdId + 1 }, fd)

def ProcessTable.epollCreate1Syscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (flags &&& ~~~epollCloexec) != 0 then (t, errnoValue einval)
      else
        let cloexec := (flags &&& epollCloexec) != 0
        match p.fds.alloc p.fdLimit (.epoll t.nextEpollId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries', epolls := t.epolls ++ [(t.nextEpollId, {})], nextEpollId := t.nextEpollId + 1 }, fd)

def ProcessTable.epollCtlSyscall (t : ProcessTable) (pid epfd op fd eventPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup epfd with
      | none => (t, errnoValue ebadf)
      | some epEntry =>
          match epEntry.kind with
          | .epoll epollId =>
              match t.epolls.find? (fun e => e.1 == epollId) with
              | none => (t, errnoValue ebadf)
              | some (_, epState) =>
                  if op != epollCtlAdd && op != epollCtlDel && op != epollCtlMod then
                    (t, errnoValue einval)
                  else if fd == epfd then (t, errnoValue einval)
                  else
                    match p.fds.lookup fd with
                    | none => (t, errnoValue ebadf)
                    | some _ =>
                        let existing? := epState.interests.find? (fun i => i.targetFd == fd)
                        if op == epollCtlAdd then
                          match existing? with
                          | some _ => (t, errnoValue eexist)
                          | none =>
                              if eventPtr == 0 then (t, errnoValue efault)
                              else
                                let ev := p.machine.cpu.mem.read32 eventPtr
                                let data := p.machine.cpu.mem.read64 (eventPtr + 8)
                                let interest : EpollInterest :=
                                  { targetFd := fd, events := ev, data := data }
                                let state' := { epState with
                                  interests := epState.interests ++ [interest] }
                                ({ t with epolls := t.epolls.map (fun e =>
                                    if e.1 == epollId then (e.1, state') else e) }, 0)
                        else if op == epollCtlDel then
                          match existing? with
                          | none => (t, errnoValue enoent)
                          | some _ =>
                              let state' := { epState with
                                interests := epState.interests.filter (fun i => i.targetFd != fd) }
                              ({ t with epolls := t.epolls.map (fun e =>
                                  if e.1 == epollId then (e.1, state') else e) }, 0)
                        else
                          match existing? with
                          | none => (t, errnoValue enoent)
                          | some _ =>
                              if eventPtr == 0 then (t, errnoValue efault)
                              else
                                let ev := p.machine.cpu.mem.read32 eventPtr
                                let data := p.machine.cpu.mem.read64 (eventPtr + 8)
                                let state' := { epState with
                                  interests := epState.interests.map (fun i =>
                                    if i.targetFd == fd then
                                      { i with events := ev, data := data }
                                    else i) }
                                ({ t with epolls := t.epolls.map (fun e =>
                                    if e.1 == epollId then (e.1, state') else e) }, 0)
          | _ => (t, errnoValue einval)

private def epollReadyMask (t : ProcessTable) (p : Process) (entry : FdEntry) : UInt32 :=
  match entry.kind with
  | .eventfd eventId =>
      match t.eventfdFind? eventId with
      | none => 0
      | some st =>
          let inBit := if st.counter > 0 then epollIn else 0
          let outBit := if st.counter < 0xFFFFFFFFFFFFFFFE then epollOut else 0
          inBit ||| outBit
  | .pipeRead pipeId =>
      let ring := match t.pipeFind? pipeId with
        | some pipe => if pipe.buffer.isEmpty then 0 else epollIn
        | none => 0
      let hup := if t.pipeHasWriteRef pipeId then 0 else epollHup
      ring ||| hup
  | .pipeWrite pipeId =>
      if t.pipeHasReadRef pipeId then epollOut else epollErr
  | .stdin => epollIn
  | .stdout | .stderr => epollOut
  | .file fileId =>
      match t.openFiles.lookup fileId with
      | none => 0
      | some d =>
          (if d.readable then epollIn else 0) ||| (if d.writable then epollOut else 0)
  | .inotify inotifyId =>
      match t.inotifyFind? inotifyId with
      | some st => if st.events.isEmpty then 0 else epollIn
      | none => 0
  | .pidfd targetPid =>
      match t.find? targetPid with
      | some target => if target.exitCode.isSome then epollIn else 0
      | none => epollIn
  | .ruleset _ => 0
  | .ioUring _ => 0
  | .fsContext _ => 0
  | .mount _ => 0
  | .mqueue _ => 0
  | .fanotify _ => 0
  | .userfaultfd _ => 0
  | .bpf _ => 0
  | .perf _ => 0
  | .socket socketId =>

      match t.socketFind? socketId with
      | none => 0
      | some st =>
          let inBit := if !st.recvQueue.isEmpty || st.readShutdown then epollIn else 0
          let outBit := if !st.writeShutdown && st.peerId.isSome then epollOut else 0
          inBit ||| outBit
  | .signalfd signalFdId =>
      match t.signalfdFind? signalFdId with
      | none => 0
      | some sf => if (p.signals.pending &&& sf.mask) != 0 then epollIn else 0
  | .timerfd timerId =>
      match t.timerfdFind? timerId with
      | none => 0
      | some stT =>
          let ticked := tickTimerfd stT (clockNowNsWith t.realtimeBaseNs stT.clockId t.virtualNs)
          if ticked.expirations > 0 then epollIn else 0
  | .epoll _ => 0

private def writeEpollEvents (mem : Memory) (ptr : UInt64) (idx : Nat) :
    Nat → List (EpollInterest × UInt32) → Memory × Nat
  | 0, _ => (mem, idx)
  | _, [] => (mem, idx)
  | fuel + 1, (i, mask) :: rest =>
      let base := ptr + UInt64.ofNat (idx * epollEventSize)
      let mem := mem.write32 base mask
      let mem := mem.write64 (base + UInt64.ofNat epollEventDataOffset) i.data
      writeEpollEvents mem ptr (idx + 1) fuel rest

private def epollReadyList (t : ProcessTable) (p : Process) (epState : EpollState) :
    List (EpollInterest × UInt32) :=
  epState.interests.filterMap (fun i =>
    match p.fds.lookup i.targetFd with
    | none => none
    | some targetEntry =>
        let readyMask := epollReadyMask t p targetEntry
        let reported := (i.events &&& readyMask) ||| (readyMask &&& (epollErr ||| epollHup))
        if reported == 0 then none else some (i, reported))

private def completeEpollReady (t : ProcessTable) (pid : UInt64) (p : Process)
    (eventsPtr maxevents : UInt64) (ready : List (EpollInterest × UInt32)) :
    ProcessTable × UInt64 :=
  let maxN := min maxevents.toNat 4096
  let selected := ready.take maxN
  let (mem, count) := writeEpollEvents p.machine.cpu.mem eventsPtr 0 maxN selected
  let p' := { p with machine := { p.machine with
    cpu := { p.machine.cpu with mem := mem } } }
  let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
  ({ t with entries := entries' }, UInt64.ofNat count)

private def earliestTimerDeadlineFor (t : ProcessTable) (p : Process) (now : UInt64) :
    Option UInt64 :=
  let rec go (best : Option UInt64) : FdTable → Option UInt64
    | [] => best
    | fd :: rest =>
        match fd.2.kind with
        | .timerfd timerId =>
            match t.timerfdFind? timerId with
            | some stT =>
                match stT.nextExpiry with
                | some d =>
                    let nowClock := clockNowNsWith t.realtimeBaseNs stT.clockId now
                    if d > nowClock then
                      let delta := d - nowClock
                      let target :=
                        if now > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
                        else now + delta
                      let best' := match best with
                        | none => some target
                        | some b => if target < b then some target else some b
                      go best' rest
                    else go best rest
                | none => go best rest
            | none => go best rest
        | _ => go best rest
  go none p.fds

private def fdSetBitGet (mem : Memory) (addr : UInt64) (fd : Nat) : Bool :=
  let byte := mem.read8 (addr + UInt64.ofNat (fd / 8))
  ((byte.toNat >>> (fd % 8)) &&& 1) != 0

private def fdSetBitSet (mem : Memory) (addr : UInt64) (fd : Nat) : Memory :=
  let a := addr + UInt64.ofNat (fd / 8)
  let byte := mem.read8 a
  let bit := UInt8.ofNat (1 <<< (fd % 8))
  mem.write8 a (byte ||| bit)

private abbrev PollfdSnapshotEntry := Nat × UInt32 × UInt32
private abbrev PselectSnapshotEntry := Nat × Bool × Bool × Bool

private def ppollSnapshot (mem : Memory) (fdsPtr : UInt64) (nfds : Nat) :
    List PollfdSnapshotEntry :=
  (List.range nfds).map (fun i =>
    let base := fdsPtr + UInt64.ofNat (i * pollfdSize)
    let fdWord := mem.read32 base
    let evw := mem.read32 (base + UInt64.ofNat pollfdEventsOffset)
    (i, fdWord, evw &&& 0xFFFF))

private def ppollApplyGo (t : ProcessTable) (p : Process) (fdsPtr : UInt64)
    (m : Memory) (count : Nat) :
    List PollfdSnapshotEntry → Memory × Nat
  | [] => (m, count)
  | (i, fdWord, events) :: rest =>
      let base := fdsPtr + UInt64.ofNat (i * pollfdSize)
      let revents : UInt32 :=
        if fdWord >= 0x80000000 then 0
        else
          match p.fds.lookup fdWord.toUInt64 with
          | none => pollNval
          | some entry =>
              let ready := epollReadyMask t p entry
              (events &&& (ready &&& (pollIn ||| pollOut))) |||
                (ready &&& (pollErr ||| pollHup))
      let count' := if revents != 0 then count + 1 else count
      let evw := events ||| (revents <<< 16)
      let m' := m.write32 (base + UInt64.ofNat pollfdEventsOffset) evw
      ppollApplyGo t p fdsPtr m' count' rest

private def pselectSnapshot (mem : Memory) (readfds writefds exceptfds : UInt64)
    (nfds : Nat) : List PselectSnapshotEntry :=
  (List.range nfds).map (fun i =>
    let r := readfds != 0 && fdSetBitGet mem readfds i
    let w := writefds != 0 && fdSetBitGet mem writefds i
    let e := exceptfds != 0 && fdSetBitGet mem exceptfds i
    (i, r, w, e))

private def pselectComputeGo (t : ProcessTable) (p : Process)
    (readfds writefds exceptfds : UInt64) (m : Memory) (count : Nat) :
    List PselectSnapshotEntry → Option (Memory × Nat)
  | [] => some (m, count)
  | (i, r, w, e) :: rest =>
      if !r && !w && !e then
        pselectComputeGo t p readfds writefds exceptfds m count rest
      else
        let fd := UInt64.ofNat i
        match p.fds.lookup fd with
        | none => none
        | some entry =>
            let ready := epollReadyMask t p entry
            let rdyRead := r && ((ready &&& (epollIn ||| epollErr ||| epollHup)) != 0)
            let rdyWrite := w && ((ready &&& (epollOut ||| epollErr ||| epollHup)) != 0)
            let rdyExcept := e && ((ready &&& epollErr) != 0)
            let m := if rdyRead then fdSetBitSet m readfds i else m
            let m := if rdyWrite then fdSetBitSet m writefds i else m
            let m := if rdyExcept then fdSetBitSet m exceptfds i else m
            let count := count + (if rdyRead then 1 else 0) +
              (if rdyWrite then 1 else 0) + (if rdyExcept then 1 else 0)
            pselectComputeGo t p readfds writefds exceptfds m count rest

private def commitProcessMemory (t : ProcessTable) (pid : UInt64) (p : Process)
    (mem : Memory) (r : UInt64) : ProcessTable × UInt64 :=
  let p' := { p with machine := { p.machine with
    cpu := { p.machine.cpu with mem := mem } } }
  let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
  ({ t with entries := entries' }, r)

private def zeroFdSets (mem : Memory) (readfds writefds exceptfds : UInt64) : Memory :=
  let m := if readfds != 0 then fdZeroBytesAt mem readfds fdSetBytes else mem
  let m := if writefds != 0 then fdZeroBytesAt m writefds fdSetBytes else m
  if exceptfds != 0 then fdZeroBytesAt m exceptfds fdSetBytes else m

private def pselectApply (t : ProcessTable) (p : Process) (pid : UInt64)
    (readfds writefds exceptfds : UInt64) (snapshot : List PselectSnapshotEntry) :
    ProcessTable × UInt64 :=
  let mem0 := zeroFdSets p.machine.cpu.mem readfds writefds exceptfds
  match pselectComputeGo t p readfds writefds exceptfds mem0 0 snapshot with
  | none => (t, errnoValue ebadf)
  | some (mem, count) => commitProcessMemory t pid p mem (UInt64.ofNat count)

def ProcessTable.ppollSyscall (t : ProcessTable) (pid fdsPtr nfds timeout sigmask sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if nfds > fdSetMaxFds.toUInt64 then (t, errnoValue einval)
      else if fdsPtr == 0 && nfds != 0 then (t, errnoValue efault)
      else if sigmask != 0 && sigsetsize != 8 then (t, errnoValue einval)
      else
        let mem := p.machine.cpu.mem
        let timeoutNsOpt : Option UInt64 :=
          if timeout == 0 then none
          else timespecToNs (mem.read64 timeout) (mem.read64 (timeout + 8))
        if timeout != 0 && timeoutNsOpt.isNone then (t, errnoValue einval)
        else
          let snapshot := ppollSnapshot mem fdsPtr nfds.toNat
          let (mem1, count1) := ppollApplyGo t p fdsPtr mem 0 snapshot
          if count1 != 0 || timeoutNsOpt == some 0 then
            commitProcessMemory t pid p mem1 (UInt64.ofNat count1)
          else
            let target :=
              match timeoutNsOpt with
              | some ns =>
                  if t.virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                  else t.virtualNs + ns
              | none =>
                  match earliestTimerDeadlineFor t p t.virtualNs with
                  | some d => d
                  | none => t.virtualNs
            let tAdv := t.advanceVirtualTime target
            let pAdv := match tAdv.find? pid with | some pp => pp | none => p
            let (mem2, count2) := ppollApplyGo tAdv pAdv fdsPtr mem 0 snapshot
            commitProcessMemory tAdv pid pAdv mem2 (UInt64.ofNat count2)

def ProcessTable.pselect6Syscall (t : ProcessTable) (pid nfds readfds writefds
    exceptfds timeout sigmask : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if nfds > fdSetMaxFds.toUInt64 then (t, errnoValue einval)
      else if sigmask != 0 && p.machine.cpu.mem.read64 (sigmask + 8) != pselectSigsetSize then
        (t, errnoValue einval)
      else
        let mem := p.machine.cpu.mem
        let timeoutNsOpt : Option UInt64 :=
          if timeout == 0 then none
          else timespecToNs (mem.read64 timeout) (mem.read64 (timeout + 8))
        if timeout != 0 && timeoutNsOpt.isNone then (t, errnoValue einval)
        else
          let snapshot := pselectSnapshot mem readfds writefds exceptfds nfds.toNat
          let first := pselectApply t p pid readfds writefds exceptfds snapshot
          if isError first.2 || first.2 != 0 || timeoutNsOpt == some 0 then
            first
          else
            let target :=
              match timeoutNsOpt with
              | some ns =>
                  if t.virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                  else t.virtualNs + ns
              | none =>
                  match earliestTimerDeadlineFor t p t.virtualNs with
                  | some d => d
                  | none => t.virtualNs
            let tAdv := t.advanceVirtualTime target
            let pAdv := match tAdv.find? pid with | some pp => pp | none => p
            pselectApply tAdv pAdv pid readfds writefds exceptfds snapshot

def ProcessTable.epollPwaitSyscall (t : ProcessTable) (pid epfd eventsPtr maxevents
    timeout sigmask sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  let _ := sigmask
  let _ := sigsetsize
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup epfd with
      | none => (t, errnoValue ebadf)
      | some epEntry =>
          match epEntry.kind with
          | .epoll epollId =>
              match t.epolls.find? (fun e => e.1 == epollId) with
              | none => (t, errnoValue ebadf)
              | some (_, epState) =>
                  if maxevents == 0 then (t, errnoValue einval)
                  else if eventsPtr == 0 then (t, errnoValue efault)
                  else
                    let ready0 := epollReadyList t p epState
                    if !ready0.isEmpty then
                      completeEpollReady t pid p eventsPtr maxevents ready0
                    else if timeout == 0 then (t, 0)
                    else
                      let targetNow :=
                        if isError timeout then
                          match earliestTimerDeadlineFor t p t.virtualNs with
                          | some d => d
                          | none => t.virtualNs
                        else
                          let delta :=
                            if timeout > 0xFFFFFFFFFFFFFFFF / 1_000_000 then 0xFFFFFFFFFFFFFFFF
                            else timeout * 1_000_000
                          let sum := t.virtualNs + delta
                          if sum < t.virtualNs then 0xFFFFFFFFFFFFFFFF else sum
                      let tAdv := t.advanceVirtualTime targetNow
                      let pAdv := match tAdv.find? pid with | some pp => pp | none => p
                      let ready1 := epollReadyList tAdv pAdv epState
                      completeEpollReady tAdv pid pAdv eventsPtr maxevents ready1
          | _ => (t, errnoValue einval)

def ProcessTable.epollPwait2Syscall (t : ProcessTable) (pid epfd eventsPtr maxevents
    timeoutPtr sigmask sigsetsize : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      let mem := p.machine.cpu.mem
      if maxevents == 0 then (t, errnoValue einval)
      else if eventsPtr == 0 then (t, errnoValue efault)
      else if sigmask != 0 && sigsetsize != 8 then (t, errnoValue einval)
      else
        let timeoutRes : Option (Option UInt64) :=
          if timeoutPtr == 0 then some none
          else
            match timespecToNs (mem.read64 timeoutPtr)
                (mem.read64 (timeoutPtr + 8)) with
            | some ns => some (some ns)
            | none => none
        match timeoutRes with
        | none => (t, errnoValue einval)
        | some timeoutOpt =>
            match p.fds.lookup epfd with
            | none => (t, errnoValue ebadf)
            | some epEntry =>
                match epEntry.kind with
                | .epoll epollId =>
                    match t.epolls.find? (fun e => e.1 == epollId) with
                    | none => (t, errnoValue ebadf)
                    | some (_, epState) =>
                        let ready0 := epollReadyList t p epState
                        if !ready0.isEmpty then
                          completeEpollReady t pid p eventsPtr maxevents ready0
                        else if timeoutOpt == some 0 then (t, 0)
                        else
                          let targetNow :=
                            match timeoutOpt with
                            | none =>
                                match earliestTimerDeadlineFor t p t.virtualNs with
                                | some d => d
                                | none => t.virtualNs
                            | some ns =>
                                let sum := t.virtualNs + ns
                                if sum < t.virtualNs then 0xFFFFFFFFFFFFFFFF else sum
                          let tAdv := t.advanceVirtualTime targetNow
                          let pAdv := match tAdv.find? pid with
                            | some pp => pp
                            | none => p
                          let ready1 := epollReadyList tAdv pAdv epState
                          completeEpollReady tAdv pid pAdv eventsPtr maxevents ready1
                | _ => (t, errnoValue einval)

def ProcessTable.statxSyscall (t : ProcessTable) (pid dirfd pathPtr flags mask statxbuf : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
          let follow := (flags &&& atSymlinkNofollow) == 0
          if statxbuf == 0 then (t, errnoValue efault)
          else if (mask &&& 0x80000000) != 0 then (t, errnoValue einval)
          else if !follow && t.isSymlinkPath path then
            match t.symlinks.find? (fun e => e.1 == path) with
            | none => (t, errnoValue enoent)
            | some (_, target) =>
                let (ou, og) := t.ownerOf path
                let mem := writeStatxStruct p.machine.cpu.mem statxbuf
                  target.toUTF8.toList.length statFileModeLnk.toUInt16 1
                  ou.toUInt32 og.toUInt32
                let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, 0)
          else
            let resolved := resolvePathFollow p.cwd t.symlinks path
            if t.isDirPath resolved then
              let (ou, og) := t.ownerOf resolved
              let mem := writeStatxStruct p.machine.cpu.mem statxbuf 4096
                (statSIFDir ||| t.modeOf resolved true).toUInt16 2
                ou.toUInt32 og.toUInt32
              let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
              let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
              ({ t with entries := entries' }, 0)
            else
              match t.fsFind? resolved with
              | none => (t, errnoValue enoent)
              | some content =>
                  let (ou, og) := t.ownerOf resolved
                  let mem := writeStatxStruct p.machine.cpu.mem statxbuf content.length
                    (statSIFReg ||| t.modeOf resolved false).toUInt16 1
                    ou.toUInt32 og.toUInt32
                  let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                  let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                  ({ t with entries := entries' }, 0)

def ProcessTable.fcntlSyscall (t : ProcessTable) (pid fd cmd arg : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match cmd with
          | 0 =>
              if arg.toNat >= p.fdLimit then (t, errnoValue einval)
              else
                match p.fds.lowestFreeFrom arg.toNat p.fdLimit with
                | none => (t, errnoValue emfile)
                | some newfd =>
                    let fds' := p.fds.setEntry newfd { entry with cloexec := false }
                    let entries' := t.entries.map (fun e =>
                      if e.1 == pid then (e.1, { p with fds := fds' }) else e)
                    ({ t with entries := entries' }, newfd)
          | 1030 =>
              if arg.toNat >= p.fdLimit then (t, errnoValue einval)
              else
                match p.fds.lowestFreeFrom arg.toNat p.fdLimit with
                | none => (t, errnoValue emfile)
                | some newfd =>
                    let fds' := p.fds.setEntry newfd { entry with cloexec := true }
                    let entries' := t.entries.map (fun e =>
                      if e.1 == pid then (e.1, { p with fds := fds' }) else e)
                    ({ t with entries := entries' }, newfd)
          | 1 => (t, if entry.cloexec then fdCloexec else 0)
          | 2 =>
              let entry' := { entry with cloexec := (arg &&& fdCloexec) != 0 }
              let fds' := p.fds.setEntry fd entry'
              let entries' := t.entries.map (fun e =>
                if e.1 == pid then (e.1, { p with fds := fds' }) else e)
              ({ t with entries := entries' }, 0)
          | 3 =>
              let flags := match entry.kind with
                | .file fileId => (t.openFiles.lookup fileId).map (fun d => d.statusFlags) |>.getD 0
                | .stdin | .pipeRead _ => oRdonly
                | .stdout | .stderr | .pipeWrite _ => oWronly
                | .eventfd eventId =>
                    let nb := match t.eventfdFind? eventId with
                      | some st => if st.nonblock then oNonblock else 0
                      | none => 0
                    oRdwr ||| nb
                | .epoll _ => oRdonly
                | .socket socketId =>
                    let nb := match t.socketFind? socketId with
                      | some st => if st.nonblock then oNonblock else 0
                      | none => 0
                    oRdwr ||| nb
                | .signalfd signalFdId =>
                    let nb := match t.signalfdFind? signalFdId with
                      | some sf => if sf.nonblock then oNonblock else 0
                      | none => 0
                    oRdonly ||| nb
                | .timerfd timerId =>
                    let nb := match t.timerfdFind? timerId with
                      | some stT => if stT.nonblock then oNonblock else 0
                      | none => 0
                    oRdonly ||| nb
                | .inotify inotifyId =>
                    let nb := match t.inotifyFind? inotifyId with
                      | some stI => if stI.nonblock then oNonblock else 0
                      | none => 0
                    oRdonly ||| nb
                | .pidfd _ => oRdonly
                | .ruleset _ => oRdonly
                | .ioUring _ => oRdonly
                | .fsContext _ => oRdonly
                | .mount _ => oRdonly
                | .mqueue _ => oRdonly
                | .fanotify _ => oRdonly
                | .userfaultfd _ => oRdonly
                | .bpf _ => oRdonly
                | .perf _ => oRdonly
              (t, flags)
          | 4 =>
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      let newFlags := (desc.statusFlags &&& ~~~fcntlSetFlMask) ||| (arg &&& fcntlSetFlMask)
                      ({ t with openFiles := t.openFiles.setEntry fileId { desc with statusFlags := newFlags } }, 0)
              | .eventfd eventId =>
                  match t.eventfdFind? eventId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      let st' := { st with nonblock := (arg &&& oNonblock) != 0 }
                      ({ t with eventfds := t.eventfds.map (fun e =>
                          if e.1 == eventId then (e.1, st') else e) }, 0)
              | .socket socketId =>
                  match t.socketFind? socketId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      (t.socketSet socketId { st with nonblock := (arg &&& oNonblock) != 0 }, 0)
              | .signalfd signalFdId =>
                  match t.signalfdFind? signalFdId with
                  | none => (t, errnoValue ebadf)
                  | some sf =>
                      (t.signalfdSet signalFdId { sf with nonblock := (arg &&& oNonblock) != 0 }, 0)
              | .timerfd timerId =>
                  match t.timerfdFind? timerId with
                  | none => (t, errnoValue ebadf)
                  | some stT =>
                      (t.timerfdSet timerId { stT with nonblock := (arg &&& oNonblock) != 0 }, 0)
              | _ => (t, errnoValue einval)
          | 1033 =>
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      if !desc.memfd then (t, errnoValue einval)
                      else if (arg &&& ~~~fSealSupportedMask) != 0 then
                        (t, errnoValue einval)
                      else if (desc.seals &&& fSealSeal) != 0 then
                        (t, errnoValue eperm)
                      else
                        let seals' := desc.seals ||| arg
                        let ofs' := t.openFiles.setEntry fileId { desc with seals := seals' }
                        ({ t with openFiles := ofs' }, 0)
              | _ => (t, errnoValue einval)
          | 1034 =>
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      if desc.memfd then (t, desc.seals) else (t, errnoValue einval)
              | _ => (t, errnoValue einval)
          | _ => (t, errnoValue einval)

def ProcessTable.ioctlSyscall (t : ProcessTable) (pid fd request arg : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          if request == ioctlFioclex || request == ioctlFionclex then
            let cloexec := request == ioctlFioclex
            let fds' := p.fds.setEntry fd { entry with cloexec := cloexec }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, { p with fds := fds' }) else e)
            ({ t with entries := entries' }, 0)
          else if request == ioctlFionread then
            if arg == 0 then (t, errnoValue efault)
            else
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      let tSynced :=
                        { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                      match tSynced.fsFind? desc.path with
                      | none => (t, errnoValue ebadf)
                      | some content =>
                          let avail :=
                            if desc.offset >= content.length then 0
                            else content.length - desc.offset
                          let mem := p.machine.cpu.mem.write32 arg avail.toUInt32
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := tSynced.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          ({ tSynced with entries := entries' }, 0)
              | .pipeRead pipeId =>
                  match t.pipeFind? pipeId with
                  | none => (t, errnoValue ebadf)
                  | some pipe =>
                      let mem := p.machine.cpu.mem.write32 arg pipe.buffer.length.toUInt32
                      let p' := { p with machine := { p.machine with
                        cpu := { p.machine.cpu with mem := mem } } }
                      let entries' := t.entries.map (fun e =>
                        if e.1 == pid then (e.1, p') else e)
                      ({ t with entries := entries' }, 0)
              | .socket socketId =>
                  match t.socketFind? socketId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      let mem := p.machine.cpu.mem.write32 arg st.recvQueue.length.toUInt32
                      let p' := { p with machine := { p.machine with
                        cpu := { p.machine.cpu with mem := mem } } }
                      let entries' := t.entries.map (fun e =>
                        if e.1 == pid then (e.1, p') else e)
                      ({ t with entries := entries' }, 0)
              | .stdin | .stdout | .stderr =>
                  let mem := p.machine.cpu.mem.write32 arg 0
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem } } }
                  let entries' := t.entries.map (fun e =>
                    if e.1 == pid then (e.1, p') else e)
                  ({ t with entries := entries' }, 0)
              | _ => (t, errnoValue enotty)
          else if request == ioctlFionbio then
            if arg == 0 then (t, errnoValue efault)
            else
              let enable := p.machine.cpu.mem.read32 arg != 0
              match entry.kind with
              | .file fileId =>
                  match t.openFiles.lookup fileId with
                  | none => (t, errnoValue ebadf)
                  | some desc =>
                      let newFlags :=
                        if enable then desc.statusFlags ||| oNonblock
                        else desc.statusFlags &&& ~~~oNonblock
                      let ofs' := t.openFiles.setEntry fileId { desc with statusFlags := newFlags }
                      ({ t with openFiles := ofs' }, 0)
              | .eventfd eventId =>
                  match t.eventfdFind? eventId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      let st' := { st with nonblock := enable }
                      ({ t with eventfds := t.eventfds.map (fun e =>
                          if e.1 == eventId then (e.1, st') else e) }, 0)
              | .socket socketId =>
                  match t.socketFind? socketId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      (t.socketSet socketId { st with nonblock := enable }, 0)
              | .signalfd signalFdId =>
                  match t.signalfdFind? signalFdId with
                  | none => (t, errnoValue ebadf)
                  | some sf =>
                      (t.signalfdSet signalFdId { sf with nonblock := enable }, 0)
              | .timerfd timerId =>
                  match t.timerfdFind? timerId with
                  | none => (t, errnoValue ebadf)
                  | some st =>
                      (t.timerfdSet timerId { st with nonblock := enable }, 0)
              | _ => (t, 0)
          else (t, errnoValue enotty)

def ProcessTable.truncateSyscall (t : ProcessTable) (pid pathPtr length : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match readCStringAt p.machine.cpu.mem pathPtr with
      | none => (t, errnoValue efault)
      | some raw =>
          if isError length then (t, errnoValue einval)
          else if length.toNat > 16_777_216 then (t, errnoValue enomem)
          else
            let resolved := resolvePathFollow p.cwd t.symlinks raw
            if t.isDirPath resolved then (t, errnoValue eisdir)
            else
              match t.fsFind? resolved with
              | none => (t, errnoValue enoent)
              | some content =>
                  if !t.permAllowsAt p resolved false permWrite then
                    (t, errnoValue eacces)
                  else
                    let content' := truncateList content length.toNat
                    let fs' := (t.filesystem.filter (fun e => e.1 != resolved)) ++
                      [(resolved, content')]
                    ({ (t.inotifyNotifyObject resolved inModify) with filesystem := fs' }, 0)

def ProcessTable.ftruncateSyscall (t : ProcessTable) (pid fd length : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if isError length then (t, errnoValue einval)
      else if length.toNat > 16_777_216 then (t, errnoValue enomem)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if desc.isDir then (t, errnoValue einval)
                    else if !desc.writable then (t, errnoValue ebadf)
                    else
                      match t.fsFind? desc.path with
                      | none => (t, errnoValue ebadf)
                      | some content =>
                          let newLen := length.toNat
                          if newLen < content.length && (desc.seals &&& fSealShrink) != 0 then
                            (t, errnoValue eperm)
                          else if newLen > content.length && (desc.seals &&& fSealGrow) != 0 then
                            (t, errnoValue eperm)
                          else
                            let content' := truncateList content newLen
                            ((t.fsSet desc.path content').inotifyNotifyObject desc.path inModify, 0)
            | _ => (t, errnoValue einval)

def fallocateContent (content : List UInt8) (mode offset len : UInt64) :
    List UInt8 :=
  let start := offset.toNat
  let endPos := (offset + len).toNat
  let keepSize := (mode &&& fallocKeepSize) != 0
  let isPunch := (mode &&& fallocPunchHole) != 0
  let isZero := (mode &&& fallocZeroRange) != 0
  let zeroed :=
    if isPunch || isZero then
      let oEnd := min endPos content.length
      if start < oEnd then
        writeListAt content start (List.replicate (oEnd - start) 0)
      else content
    else content
  if !keepSize && endPos > zeroed.length then
    zeroed ++ List.replicate (endPos - zeroed.length) 0
  else zeroed

def ProcessTable.fallocateSyscall (t : ProcessTable) (pid fd mode offset len : UInt64) :
    ProcessTable × UInt64 :=
  if (mode &&& ~~~fallocSupportedModesMask) != 0 then (t, errnoValue eopnotsupp)
  else if (mode &&& fallocPunchHole) != 0 && (mode &&& fallocKeepSize) == 0 then
    (t, errnoValue einval)
  else if (mode &&& fallocPunchHole) != 0 && (mode &&& fallocZeroRange) != 0 then
    (t, errnoValue einval)
  else if len == 0 then (t, errnoValue einval)
  else if offset > 0xFFFFFFFFFFFFFFFF - len then (t, errnoValue einval)
  else if offset + len > 16_777_216 then (t, errnoValue enomem)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if desc.isDir then (t, errnoValue ebadf)
                    else if !desc.writable then (t, errnoValue ebadf)
                    else
                      match t.fsFind? desc.path with
                      | none => (t, errnoValue ebadf)
                      | some content =>
                          let endPos := (offset + len).toNat
                          let writesContent :=
                            (mode &&& (fallocPunchHole ||| fallocZeroRange)) != 0
                          if desc.memfd && writesContent &&
                              (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                            (t, errnoValue eperm)
                          else if endPos > content.length &&
                              (desc.seals &&& fSealGrow) != 0 then
                            (t, errnoValue eperm)
                          else
                            (t.fsSet desc.path
                              (fallocateContent content mode offset len), 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.fsyncSyscall (t : ProcessTable) (pid fd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .file fileId =>
              if (t.openFiles.lookup fileId).isSome then (t, 0)
              else (t, errnoValue ebadf)
          | _ => (t, errnoValue einval)

def ProcessTable.pipe2Syscall (t : ProcessTable) (pid fdsPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (flags &&& ~~~pipe2SupportedFlagsMask) != 0 then (t, errnoValue einval)
      else
        let limit := p.fdLimit
        let cloexec := (flags &&& oCloexec) != 0
        match p.fds.alloc limit (.pipeRead t.nextPipeId) cloexec with
        | none => (t, errnoValue emfile)
        | some (rd, fds1) =>
            match fds1.alloc limit (.pipeWrite t.nextPipeId) cloexec with
            | none => (t, errnoValue emfile)
            | some (wr, fds2) =>
                let mem := p.machine.cpu.mem
                let mem := mem.write32 fdsPtr rd.toUInt32
                let mem := mem.write32 (fdsPtr + 4) wr.toUInt32
                let p' := { p with fds := fds2, machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries', pipes := t.pipes ++ [(t.nextPipeId, { buffer := [] })], nextPipeId := t.nextPipeId + 1 }, 0)

private def fdKindIsPipe : FdKind → Bool
  | .pipeRead _ => true
  | .pipeWrite _ => true
  | _ => false

def ProcessTable.vmspliceSyscall (t : ProcessTable) (pid fd iov iovcnt flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~spliceSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .pipeWrite pipeId =>
                match gatherIovecBytesAt p.machine.cpu.mem iov iovcnt.toNat with
                | none => (t, errnoValue einval)
                | some data =>
                    if data.isEmpty then (t, 0)
                    else if !t.pipeHasReadRef pipeId then (t, errnoValue epipe)
                    else
                      match t.pipeFind? pipeId with
                      | none => (t, errnoValue ebadf)
                      | some pipe =>
                          (t.pipeSet pipeId { buffer := pipe.buffer ++ data },
                            UInt64.ofNat data.length)
            | .pipeRead pipeId =>
                match iovecTotalBytes p.machine.cpu.mem iov iovcnt.toNat with
                | none => (t, errnoValue einval)
                | some totalU =>
                    if totalU > 16_777_216 then (t, errnoValue einval)
                    else if totalU == 0 then (t, 0)
                    else
                      match t.pipeFind? pipeId with
                      | none => (t, errnoValue ebadf)
                      | some pipe =>
                          if pipe.buffer.isEmpty then
                            if t.pipeHasWriteRef pipeId then (t, errnoValue eagain)
                            else (t, 0)
                          else
                            let n := min totalU.toNat pipe.buffer.length
                            let data := pipe.buffer.take n
                            let rest := pipe.buffer.drop n
                            match scatterIovecBytesAt p.machine.cpu.mem
                                iov iovcnt.toNat data with
                            | none => (t, errnoValue einval)
                            | some (mem', got) =>
                                let t1 := t.pipeSet pipeId { buffer := rest }
                                (t1.setProcessMemory pid mem', UInt64.ofNat got)
            | _ => (t, errnoValue ebadf)

def ProcessTable.spliceSyscall (t : ProcessTable) (pid fdIn offIn fdOut offOut len flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fdIn, p.fds.lookup fdOut with
      | none, _ => (t, errnoValue ebadf)
      | _, none => (t, errnoValue ebadf)
      | some inEntry, some outEntry =>
          let lenNat := min len.toNat 16_777_216
          if lenNat == 0 then (t, 0)
          else if (flags &&& ~~~spliceSupportedFlagsMask) != 0 then
            (t, errnoValue einval)
          else
            let inIsPipe := fdKindIsPipe inEntry.kind
            let outIsPipe := fdKindIsPipe outEntry.kind
            if !inIsPipe && !outIsPipe then (t, errnoValue einval)
            else
              let inputOk : Bool :=
                match inEntry.kind with
                | .pipeRead _ => true
                | .file fileId => match t.openFiles.lookup fileId with
                    | some desc => desc.readable
                    | none => false
                | _ => false
              let outputOk : Bool :=
                match outEntry.kind with
                | .pipeWrite _ => true
                | .file fileId => match t.openFiles.lookup fileId with
                    | some desc => desc.writable
                    | none => false
                | .socket socketId => (t.sockets.find? (fun e => e.1 == socketId)).isSome
                | _ => false
              if !inputOk || !outputOk then (t, errnoValue ebadf)
              else
                let inExplicit := offIn != 0
                let outExplicit := offOut != 0
                let inOffsetVal :=
                  if inExplicit then p.machine.cpu.mem.read64 offIn else 0
                let outOffsetVal :=
                  if outExplicit then p.machine.cpu.mem.read64 offOut else 0
                if (inIsPipe && inExplicit) || (outIsPipe && outExplicit) then
                  (t, errnoValue espipe)
                else if
                    (match outEntry.kind with
                     | .socket _ => outExplicit
                     | _ => false) then
                  (t, errnoValue espipe)
                else if inExplicit && !inIsPipe && isError inOffsetVal then
                  (t, errnoValue einval)
                else if outExplicit && !outIsPipe &&
                    (match outEntry.kind with | .file _ => true | _ => false) &&
                    isError outOffsetVal then
                  (t, errnoValue einval)
                else
                  match inEntry.kind, outEntry.kind with
                  | .pipeRead inPipeId, .pipeWrite outPipeId =>
                      if !t.pipeHasReadRef outPipeId then (t, errnoValue epipe)
                      else
                        match t.pipeFind? inPipeId, t.pipeFind? outPipeId with
                        | none, _ | _, none => (t, errnoValue ebadf)
                        | some inPipe, some outPipe =>
                            if inPipe.buffer.isEmpty then
                              if t.pipeHasWriteRef inPipeId then (t, errnoValue eagain)
                              else (t, 0)
                            else
                              let n := min lenNat inPipe.buffer.length
                              let chunk := inPipe.buffer.take n
                              let rest := inPipe.buffer.drop n
                              if inPipeId == outPipeId then
                                (t, UInt64.ofNat n)
                              else
                                let t1 := t.pipeSet inPipeId { buffer := rest }
                                let t2 := t1.pipeSet outPipeId
                                  { buffer := outPipe.buffer ++ chunk }
                                (t2, UInt64.ofNat n)
                  | .file inFileId, .pipeWrite outPipeId =>
                      if !t.pipeHasReadRef outPipeId then (t, errnoValue epipe)
                      else
                        match t.openFiles.lookup inFileId with
                        | none => (t, errnoValue ebadf)
                        | some inDesc =>
                            if !inDesc.readable then (t, errnoValue ebadf)
                            else
                              match t.pipeFind? outPipeId with
                              | none => (t, errnoValue ebadf)
                              | some outPipe =>
                                  let tSynced := { t with filesystem :=
                                    flushSharedMappingsPath p inDesc.path t.filesystem }
                                  match tSynced.fsFind? inDesc.path with
                                  | none => (tSynced, errnoValue ebadf)
                                  | some content =>
                                      let inOff :=
                                        if inExplicit then inOffsetVal.toNat
                                        else inDesc.offset
                                      let n :=
                                        if inOff >= content.length then 0
                                        else min lenNat (content.length - inOff)
                                      let chunk := (content.drop inOff).take n
                                      let newInOff := inOff + n
                                      let t1 := tSynced.pipeSet outPipeId
                                        { buffer := outPipe.buffer ++ chunk }
                                      let t2 :=
                                        if inExplicit then t1
                                        else
                                          let ofs := t1.openFiles.setEntry inFileId
                                            { inDesc with offset := newInOff }
                                          { t1 with openFiles := ofs }
                                      let t3 :=
                                        if inExplicit then
                                          t2.setProcessMemory pid
                                            (p.machine.cpu.mem.write64 offIn
                                              (UInt64.ofNat newInOff))
                                        else t2
                                      (t3, UInt64.ofNat n)
                  | .pipeRead inPipeId, .file outFileId =>
                      match t.openFiles.lookup outFileId with
                      | none => (t, errnoValue ebadf)
                      | some outDesc =>
                          if !outDesc.writable then (t, errnoValue ebadf)
                          else
                            match t.pipeFind? inPipeId with
                            | none => (t, errnoValue ebadf)
                            | some inPipe =>
                                if inPipe.buffer.isEmpty then
                                  if t.pipeHasWriteRef inPipeId then (t, errnoValue eagain)
                                  else (t, 0)
                                else
                                  let tSynced := { t with filesystem :=
                                    flushSharedMappingsPath p outDesc.path t.filesystem }
                                  match tSynced.fsFind? outDesc.path with
                                  | none => (tSynced, errnoValue ebadf)
                                  | some outContent =>
                                      let n := min lenNat inPipe.buffer.length
                                      let chunk := inPipe.buffer.take n
                                      let rest := inPipe.buffer.drop n
                                      let outOff :=
                                        if outExplicit then outOffsetVal.toNat
                                        else if (outDesc.statusFlags &&& oAppend) != 0 then
                                          outContent.length
                                        else outDesc.offset
                                      if (outDesc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                        (tSynced, errnoValue eperm)
                                      else if outOff + n > outContent.length &&
                                          (outDesc.seals &&& fSealGrow) != 0 then
                                        (tSynced, errnoValue eperm)
                                      else
                                        let outContent' := writeListAt outContent outOff chunk
                                        let newOutOff := outOff + n
                                        let t1 := tSynced.fsSet outDesc.path outContent'
                                        let t2 :=
                                          if outExplicit then t1
                                          else
                                            let ofs := t1.openFiles.setEntry outFileId
                                              { outDesc with offset := newOutOff }
                                            { t1 with openFiles := ofs }
                                        let t3 := t2.pipeSet inPipeId { buffer := rest }
                                        let t4 :=
                                          if outExplicit then
                                            t3.setProcessMemory pid
                                              (p.machine.cpu.mem.write64 offOut
                                                (UInt64.ofNat newOutOff))
                                          else t3
                                        (t4, UInt64.ofNat n)
                  | .pipeRead inPipeId, .socket socketId =>
                      match t.socketFind? socketId with
                      | none => (t, errnoValue ebadf)
                      | some st =>
                          if st.writeShutdown then (t, errnoValue epipe)
                          else
                            match st.peerId with
                            | none => (t, errnoValue enotconn)
                            | some peerId =>
                                if !t.socketRefExists peerId then (t, errnoValue epipe)
                                else
                                  match t.socketFind? peerId with
                                  | none => (t, errnoValue epipe)
                                  | some peerSt =>
                                      match t.pipeFind? inPipeId with
                                      | none => (t, errnoValue ebadf)
                                      | some inPipe =>
                                          if inPipe.buffer.isEmpty then
                                            if t.pipeHasWriteRef inPipeId then
                                              (t, errnoValue eagain)
                                            else (t, 0)
                                          else
                                            let n := min lenNat inPipe.buffer.length
                                            let chunk := inPipe.buffer.take n
                                            let rest := inPipe.buffer.drop n
                                            let t1 := t.pipeSet inPipeId { buffer := rest }
                                            let t2 := t1.socketSet peerId
                                              { peerSt with recvQueue := peerSt.recvQueue ++ chunk }
                                            (t2, UInt64.ofNat n)
                  | _, _ => (t, errnoValue einval)

def ProcessTable.teeSyscall (t : ProcessTable) (pid fdIn fdOut len flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~spliceSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fdIn, p.fds.lookup fdOut with
        | none, _ => (t, errnoValue ebadf)
        | _, none => (t, errnoValue ebadf)
        | some inEntry, some outEntry =>
            if !fdKindIsPipe inEntry.kind || !fdKindIsPipe outEntry.kind then
              (t, errnoValue einval)
            else
              match inEntry.kind, outEntry.kind with
              | .pipeRead inPipeId, .pipeWrite outPipeId =>
                  let lenNat := min len.toNat 16_777_216
                  if lenNat == 0 then (t, 0)
                  else if !t.pipeHasReadRef outPipeId then (t, errnoValue epipe)
                  else
                    match t.pipeFind? inPipeId, t.pipeFind? outPipeId with
                    | none, _ | _, none => (t, errnoValue ebadf)
                    | some inPipe, some outPipe =>
                        if inPipe.buffer.isEmpty then
                          if t.pipeHasWriteRef inPipeId then (t, errnoValue eagain)
                          else (t, 0)
                        else
                          let n := min lenNat inPipe.buffer.length
                          let chunk := inPipe.buffer.take n
                          let t1 :=
                            if inPipeId == outPipeId then
                              t.pipeSet inPipeId { buffer := inPipe.buffer ++ chunk }
                            else t.pipeSet outPipeId { buffer := outPipe.buffer ++ chunk }
                          (t1, UInt64.ofNat n)
              | _, _ => (t, errnoValue ebadf)

def ProcessTable.inotifyInit1Syscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~(inNonblock ||| inCloexec)) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let cloexec := (flags &&& inCloexec) != 0
        let nonblock := (flags &&& inNonblock) != 0
        match p.fds.alloc p.fdLimit (.inotify t.nextInotifyId) cloexec with
        | none => (t, errnoValue emfile)
        | some (fd, fds') =>
            let p' := { p with fds := fds' }
            let entries' := t.entries.map (fun e =>
              if e.1 == pid then (e.1, p') else e)
            let inotifies' := t.inotifies ++ [(t.nextInotifyId, { nonblock := nonblock })]
            ({ t with entries := entries', inotifies := inotifies', nextInotifyId := t.nextInotifyId + 1 }, fd)

def ProcessTable.inotifyAddWatchSyscall (t : ProcessTable) (pid fd pathPtr maskArg : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .inotify inotifyId =>
              let mask32 := maskArg.toUInt32
              if (mask32 &&& ~~~inotifyMaskSupported) != 0 then (t, errnoValue einval)
              else if pathPtr == 0 then (t, errnoValue efault)
              else
                match readCStringAt p.machine.cpu.mem pathPtr with
                | none => (t, errnoValue efault)
                | some raw =>
                    if raw == "" then (t, errnoValue enoent)
                    else
                      let resolved :=
                        if (mask32 &&& inDontFollow) != 0 then
                          stripTrailingSlash (resolvePathWithCwd p.cwd raw)
                        else resolvePathFollow p.cwd t.symlinks raw
                      if !(t.isDirPath resolved || t.pathExists resolved || t.isSymlinkPath resolved) then
                        (t, errnoValue enoent)
                      else if (mask32 &&& inOnlydir) != 0 && !t.isDirPath resolved then
                        (t, errnoValue enotdir)
                      else
                        match t.inotifyFind? inotifyId with
                        | none => (t, errnoValue ebadf)
                        | some st =>
                            match st.watches.find? (fun w => w.path == resolved) with
                            | some old =>
                                if (mask32 &&& inMaskCreate) != 0 then
                                  (t, errnoValue eexist)
                                else
                                  let newMask :=
                                    if (mask32 &&& inMaskAdd) != 0 then
                                      old.mask ||| mask32
                                    else mask32
                                  let watches' := st.watches.map (fun w =>
                                    if w.wd == old.wd then { w with mask := newMask } else w)
                                  (t.inotifySet inotifyId { st with watches := watches' },
                                    old.wd.toUInt64)
                            | none =>
                                let wd := t.nextWatchDesc
                                let watch : InotifyWatch :=
                                  { wd := wd, path := resolved, mask := mask32 }
                                let st' := { st with watches := st.watches ++ [watch] }
                                let t1 := t.inotifySet inotifyId st'
                                ({ t1 with nextWatchDesc := wd + 1 }, wd.toUInt64)
          | _ => (t, errnoValue einval)

def ProcessTable.inotifyRmWatchSyscall (t : ProcessTable) (pid fd wd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .inotify inotifyId =>
              match t.inotifyFind? inotifyId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  let wd32 := wd.toUInt32
                  match st.watches.find? (fun w => w.wd == wd32) with
                  | none => (t, errnoValue einval)
                  | some _ =>
                      let watches' := st.watches.filter (fun w => w.wd != wd32)
                      let ev : InotifyEvent :=
                        { wd := wd32, mask := inIgnored, cookie := 0, name := "" }
                      let st' := { st with watches := watches',
                                             events := st.events ++ [ev] }
                      (t.inotifySet inotifyId st', 0)
          | _ => (t, errnoValue einval)

def ProcessTable.closeSyscall (t : ProcessTable) (pid fd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          let t0 :=
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => t
                | some desc =>
                    if desc.writable then t.inotifyNotifyObject desc.path inCloseWrite
                    else t.inotifyNotifyObject desc.path inCloseNowrite
            | _ => t
          let p' := { p with fds := p.fds.remove fd }
          let entries' := t0.entries.map (fun e =>
            if e.1 == pid then (e.1, p') else e)
          ({ t0 with entries := entries' }, 0)

private def inotifyNameField (name : String) : List UInt8 :=
  let raw := name.toUTF8.toList
  if raw.isEmpty then []
  else
    let withNull := raw ++ [(0 : UInt8)]
    let padded := ((withNull.length + inotifyNameAlign - 1) / inotifyNameAlign) * inotifyNameAlign
    withNull ++ List.replicate (padded - withNull.length) (0 : UInt8)

private def inotifyEventSize (ev : InotifyEvent) : Nat :=
  inotifyEventHeaderSize + (inotifyNameField ev.name).length

private def writeInotifyEvent (mem : Memory) (addr : UInt64) (ev : InotifyEvent) : Memory :=
  let nf := inotifyNameField ev.name
  let m := mem.write32 addr ev.wd
  let m := m.write32 (addr + 4) ev.mask
  let m := m.write32 (addr + 8) ev.cookie
  let m := m.write32 (addr + 12) (UInt32.ofNat nf.length)
  fdWriteBytesAt m (addr + UInt64.ofNat inotifyEventHeaderSize) nf

private def packInotifyEvents (mem : Memory) (buf : UInt64) (avail : Nat) :
    List InotifyEvent → Memory × List InotifyEvent × Nat
  | [] => (mem, [], 0)
  | ev :: rest =>
      let sz := inotifyEventSize ev
      if sz > avail then (mem, ev :: rest, 0)
      else
        let mem1 := writeInotifyEvent mem buf ev
        let (mem2, rem, bytes) :=
          packInotifyEvents mem1 (buf + UInt64.ofNat sz) (avail - sz) rest
        (mem2, rem, sz + bytes)

private def lowestSignalIn (x : UInt64) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if i >= 64 then none
    else if (x &&& sigBit i) != 0 then some i
    else go (i + 1)
  go 1

private def writeSignalfdInfo (mem : Memory) (addr signo pid : UInt64)
    (entry? : Option QueuedSignal) : Memory :=
  let m0 := clearSiginfo mem addr
  match entry? with
  | some e =>
      if e.payload.length == siginfoSize then
        let m := (List.range siginfoSize).foldl (fun m i =>
          m.write8 (addr + UInt64.ofNat i) (e.payload.getD i 0)) m0
        m.write32 (addr + UInt64.ofNat ssiSignoOffset) (UInt32.ofNat signo.toNat)
      else
        let m := m0.write32 (addr + UInt64.ofNat ssiSignoOffset) (UInt32.ofNat signo.toNat)
        let m := m.write32 (addr + UInt64.ofNat ssiErrnoOffset) 0
        let m := m.write32 (addr + UInt64.ofNat ssiCodeOffset) e.code.toUInt32
        let m := m.write32 (addr + UInt64.ofNat ssiPidOffset) pid.toUInt32
        m.write32 (addr + UInt64.ofNat ssiUidOffset) 0
  | none =>
      let m := m0.write32 (addr + UInt64.ofNat ssiSignoOffset) (UInt32.ofNat signo.toNat)
      let m := m.write32 (addr + UInt64.ofNat ssiErrnoOffset) 0
      let m := m.write32 (addr + UInt64.ofNat ssiCodeOffset) 0
      let m := m.write32 (addr + UInt64.ofNat ssiPidOffset) pid.toUInt32
      m.write32 (addr + UInt64.ofNat ssiUidOffset) 0

def ProcessTable.readSyscall (t : ProcessTable) (pid fd buf count : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          let countNat := min count.toNat 16_777_216
          match entry.kind with
          | .stdin => (t, 0)
          | .stdout | .stderr | .pipeWrite _ => (t, errnoValue ebadf)
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !desc.readable then (t, errnoValue ebadf)
                  else
                    let tSynced :=
                      { t with filesystem := flushSharedMappingsPath p desc.path t.filesystem }
                    match tSynced.fsFind? desc.path with
                    | none => (t, errnoValue ebadf)
                    | some content =>
                        if countNat == 0 then (tSynced, 0)
                        else if desc.offset >= content.length then (tSynced, 0)
                        else
                          let n := min countNat (content.length - desc.offset)
                          let data := (content.drop desc.offset).take n
                          let mem := fdWriteBytesAt p.machine.cpu.mem buf data
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := tSynced.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          let desc' := { desc with offset := desc.offset + n }
                          ({ tSynced with entries := entries', openFiles := tSynced.openFiles.setEntry fileId desc' }, UInt64.ofNat n)
          | .eventfd eventId =>
              match t.eventfdFind? eventId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if countNat < 8 then (t, errnoValue einval)
                  else if st.counter == 0 then (t, errnoValue eagain)
                  else
                    let value := if st.semaphore then 1 else st.counter
                    let counter' := if st.semaphore then st.counter - 1 else 0
                    let mem := p.machine.cpu.mem.write64 buf value
                    let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                    let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                    let t1 := { t with entries := entries' }
                    (t1.eventfdSet eventId { st with counter := counter' }, 8)
          | .epoll _ => (t, errnoValue ebadf)
          | .signalfd signalFdId =>
              match t.signalfdFind? signalFdId with
              | none => (t, errnoValue ebadf)
              | some sf =>
                  if countNat < signalfdInfoSize then (t, errnoValue einval)
                  else
                    let due := p.signals.pending &&& sf.mask
                    if due == 0 then (t, errnoValue eagain)
                    else
                      match lowestSignalIn due with
                      | none => (t, errnoValue eagain)
                      | some signo =>
                          let (entry?, sigs') := p.signals.takeQueued signo
                          let mem := writeSignalfdInfo p.machine.cpu.mem buf signo.toUInt64 p.pid entry?
                          let p' := { p with signals := sigs', machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := t.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          ({ t with entries := entries' }, UInt64.ofNat signalfdInfoSize)
          | .timerfd timerId =>
              match t.timerfdFind? timerId with
              | none => (t, errnoValue ebadf)
              | some stT =>
                  if countNat < 8 then (t, errnoValue einval)
                  else
                    let nowClock := clockNowNsWith t.realtimeBaseNs stT.clockId t.virtualNs
                    let ticked := tickTimerfd stT nowClock
                    if ticked.expirations > 0 then
                      let value := ticked.expirations
                      let mem := p.machine.cpu.mem.write64 buf value
                      let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                      let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                      let t1 := { t with entries := entries' }
                      (t1.timerfdSet timerId { ticked with expirations := 0 }, 8)
                    else
                      match ticked.nextExpiry with
                      | some deadline =>
                          if !stT.nonblock && deadline > nowClock then
                            let delta := deadline - nowClock
                            let newVirtual :=
                              if t.virtualNs > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
                              else t.virtualNs + delta
                            let ticked2 := tickTimerfd ticked deadline
                            let value := if ticked2.expirations > 0 then ticked2.expirations else 1
                            let mem := p.machine.cpu.mem.write64 buf value
                            let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := mem } } }
                            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
                            let t1 := { t with entries := entries' }
                            let tAdv := t1.advanceVirtualTime newVirtual
                            (tAdv.timerfdSet timerId { ticked2 with expirations := 0 }, 8)
                          else (t.timerfdSet timerId ticked, errnoValue eagain)
                      | none => (t.timerfdSet timerId ticked, errnoValue eagain)
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if st.readShutdown then (t, 0)
                  else
                    match st.peerId with
                    | none => (t, errnoValue enotconn)
                    | some peerId =>
                        if !t.socketRefExists peerId then (t, 0)
                        else if st.recvQueue.isEmpty then (t, errnoValue eagain)
                        else
                          let n := min countNat st.recvQueue.length
                          let data := st.recvQueue.take n
                          let rest := st.recvQueue.drop n
                          let mem := fdWriteBytesAt p.machine.cpu.mem buf data
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let entries' := t.entries.map (fun e =>
                            if e.1 == pid then (e.1, p') else e)
                          let t1 := { t with entries := entries' }
                          (t1.socketSet socketId { st with recvQueue := rest }, UInt64.ofNat n)
          | .pidfd _ => (t, errnoValue ebadf)
          | .inotify inotifyId =>
              match t.inotifyFind? inotifyId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  match st.events with
                  | [] => (t, errnoValue eagain)
                  | ev :: _ =>
                      if countNat < inotifyEventSize ev then (t, errnoValue einval)
                      else
                        let (mem', rem, bytes) :=
                          packInotifyEvents p.machine.cpu.mem buf countNat st.events
                        let t1 := t.inotifySet inotifyId { st with events := rem }
                        let t2 := t1.setProcessMemory pid mem'
                        (t2, UInt64.ofNat bytes)
          | .ruleset _ => (t, errnoValue ebadf)
          | .ioUring _ => (t, errnoValue ebadf)
          | .fsContext _ => (t, errnoValue ebadf)
          | .mount _ => (t, errnoValue ebadf)
          | .mqueue _ => (t, errnoValue ebadf)
          | .fanotify _ => (t, errnoValue ebadf)
          | .userfaultfd _ => (t, errnoValue ebadf)
          | .bpf _ => (t, errnoValue ebadf)
          | .perf _ => (t, errnoValue ebadf)
          | .pipeRead pipeId =>
              if countNat == 0 then (t, 0)
              else
                match t.pipeFind? pipeId with
                | none => (t, errnoValue ebadf)
                | some pipe =>
                    if pipe.buffer.isEmpty then
                      if t.pipeHasWriteRef pipeId then (t, errnoValue eagain)
                      else (t, 0)
                    else
                      let n := min countNat pipe.buffer.length
                      let data := pipe.buffer.take n
                      let rest := pipe.buffer.drop n
                      let mem := fdWriteBytesAt p.machine.cpu.mem buf data
                      let p' := { p with machine := { p.machine with
                        cpu := { p.machine.cpu with mem := mem } } }
                      let entries' := t.entries.map (fun e =>
                        if e.1 == pid then (e.1, p') else e)
                      let t' := { t with entries := entries' }
                      let t'' := t'.pipeSet pipeId { buffer := rest }
                      (t'', UInt64.ofNat n)

def ProcessTable.writeSyscall (t : ProcessTable) (pid fd buf count : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          let countNat := min count.toNat 16_777_216
          match entry.kind with
          | .stdin | .pipeRead _ => (t, errnoValue ebadf)
          | .stdout | .stderr => (t, UInt64.ofNat countNat)
          | .file fileId =>
              match t.openFiles.lookup fileId with
              | none => (t, errnoValue ebadf)
              | some desc =>
                  if !desc.writable then (t, errnoValue ebadf)
                  else
                    match t.fsFind? desc.path with
                    | none => (t, errnoValue ebadf)
                    | some content =>
                        let data := fdReadBytesAt p.machine.cpu.mem buf countNat
                        let writeOffset :=
                          if (desc.statusFlags &&& oAppend) != 0 then content.length
                          else desc.offset
                        if !data.isEmpty &&
                            (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                          (t, errnoValue eperm)
                        else if !data.isEmpty && writeOffset + data.length > content.length &&
                            (desc.seals &&& fSealGrow) != 0 then
                          (t, errnoValue eperm)
                        else
                          let content' := writeListAt content writeOffset data
                          let desc' := { desc with offset := writeOffset + data.length }
                          let t1 := (t.fsSet desc.path content').inotifyNotifyObject desc.path inModify
                          ({ t1 with openFiles := t1.openFiles.setEntry fileId desc' },
                            UInt64.ofNat countNat)
          | .eventfd eventId =>
              match t.eventfdFind? eventId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if countNat < 8 then (t, errnoValue einval)
                  else
                    let value := p.machine.cpu.mem.read64 buf
                    let newCounter := st.counter + value
                    if value == 0xFFFFFFFFFFFFFFFF then (t, errnoValue einval)
                    else if newCounter < st.counter || newCounter > 0xFFFFFFFFFFFFFFFE then (t, errnoValue eagain)
                    else (t.eventfdSet eventId { st with counter := newCounter }, 8)
          | .epoll _ => (t, errnoValue ebadf)
          | .signalfd _ => (t, errnoValue einval)
          | .timerfd _ => (t, errnoValue einval)
          | .inotify _ => (t, errnoValue ebadf)
          | .pidfd _ => (t, errnoValue ebadf)
          | .ruleset _ => (t, errnoValue ebadf)
          | .ioUring _ => (t, errnoValue ebadf)
          | .fsContext _ => (t, errnoValue ebadf)
          | .mount _ => (t, errnoValue ebadf)
          | .mqueue _ => (t, errnoValue ebadf)
          | .fanotify _ => (t, errnoValue ebadf)
          | .userfaultfd _ => (t, errnoValue ebadf)
          | .bpf _ => (t, errnoValue ebadf)
          | .perf _ => (t, errnoValue ebadf)
          | .socket socketId =>
              match t.socketFind? socketId with
              | none => (t, errnoValue ebadf)
              | some st =>
                  if st.writeShutdown then (t, errnoValue epipe)
                  else
                    match st.peerId with
                    | none => (t, errnoValue enotconn)
                    | some peerId =>
                        if !t.socketRefExists peerId then (t, errnoValue epipe)
                        else
                          match t.socketFind? peerId with
                          | none => (t, errnoValue epipe)
                          | some peerSt =>
                              let data := fdReadBytesAt p.machine.cpu.mem buf countNat
                              let peerSt' := { peerSt with recvQueue := peerSt.recvQueue ++ data }
                              (t.socketSet peerId peerSt', UInt64.ofNat countNat)
          | .pipeWrite pipeId =>
              if !t.pipeHasReadRef pipeId then (t, errnoValue epipe)
              else
                match t.pipeFind? pipeId with
                | none => (t, errnoValue ebadf)
                | some pipe =>
                    let data := fdReadBytesAt p.machine.cpu.mem buf countNat
                    let t' := t.pipeSet pipeId { buffer := pipe.buffer ++ data }
                    (t', UInt64.ofNat countNat)

/-- Process-table level Linux syscall dispatcher adding clone/futex/gettid/wait4. -/
def ProcessTable.pidfdOpenSyscall (t : ProcessTable) (pid targetPid flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if targetPid == 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match t.find? targetPid with
        | none => (t, errnoValue esrch)
        | some _ =>
            match p.fds.alloc p.fdLimit (.pidfd targetPid) true with
            | none => (t, errnoValue emfile)
            | some (fd, fds') =>
                let p' := { p with fds := fds' }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                ({ t with entries := entries' }, fd)

def ProcessTable.pidfdSendSignalSyscall (t : ProcessTable) (pid pidfd signo infoPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if signo >= 64 then (t, errnoValue einval)
  else if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup pidfd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .pidfd targetPid =>
                match t.find? targetPid with
                | none => (t, errnoValue esrch)
                | some _ =>
                    if signo == 0 then (t, 0)
                    else if infoPtr == 0 then t.killSignal pid targetPid signo
                    else t.rtSigqueueinfoSyscall pid targetPid signo infoPtr
            | _ => (t, errnoValue ebadf)

def ProcessTable.pidfdGetfdSyscall (t : ProcessTable) (pid pidfd targetFd flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some caller =>
        match caller.fds.lookup pidfd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .pidfd targetPid =>
                match t.find? targetPid with
                | none => (t, errnoValue esrch)
                | some target =>
                    match target.fds.lookup targetFd with
                    | none => (t, errnoValue ebadf)
                    | some targetEntry =>
                        match caller.fds.alloc caller.fdLimit targetEntry.kind true with
                        | none => (t, errnoValue emfile)
                        | some (newFd, fds') =>
                            let caller' := { caller with fds := fds' }
                            let t1 := t.replaceProcess pid caller'
                            (t1, newFd)
            | _ => (t, errnoValue ebadf)

def ProcessTable.getrlimitSyscall (t : ProcessTable) (pid resource rlim : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if resource >= rlimitNlimits then (t, errnoValue einval)
      else if rlim == 0 then (t, errnoValue efault)
      else
        let lim := rlimitGet p.rlimits resource
        let mem := rlimitWrite p.machine.cpu.mem rlim lim
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let entries' := t.entries.map (fun e =>
          if e.1 == pid then (e.1, p') else e)
        ({ t with entries := entries' }, 0)

def ProcessTable.setrlimitSyscall (t : ProcessTable) (pid resource rlim : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if resource >= rlimitNlimits then (t, errnoValue einval)
      else if rlim == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        let cur := mem.read64 rlim
        let max := mem.read64 (rlim + 8)
        if cur > max then (t, errnoValue einval)
        else
          let p' := { p with rlimits := rlimitSet p.rlimits resource { cur := cur, max := max } }
          let entries' := t.entries.map (fun e =>
            if e.1 == pid then (e.1, p') else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.rulesetFind? (t : ProcessTable) (id : UInt64) : Option LandlockRuleset :=
  (t.rulesets.find? (fun e => e.1 == id)).map (·.2)

def ProcessTable.rulesetSet (t : ProcessTable) (id : UInt64)
    (rs : LandlockRuleset) : ProcessTable :=
  { t with rulesets := t.rulesets.map (fun e => if e.1 == id then (e.1, rs) else e) }

def ProcessTable.landlockCreateRulesetSyscall (t : ProcessTable) (pid attr size flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags == landlockCreateRulesetVersion then
    if attr == 0 && size == 0 then (t, landlockAbiVersion)
    else (t, errnoValue einval)
  else if flags == landlockCreateRulesetErrata then
    if attr == 0 && size == 0 then (t, landlockErrataMask)
    else (t, errnoValue einval)
  else if flags != 0 then (t, errnoValue einval)
  else if attr == 0 then (t, errnoValue efault)
  else if size < landlockRulesetAttrMinSize then (t, errnoValue einval)
  else if size > landlockRulesetAttrMaxSize then (t, errnoValue e2big)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let handledFs := mem.read64 attr
        let handledNet := if size >= 16 then mem.read64 (attr + 8) else 0
        if (handledFs &&& ~~~landlockAccessFsSupportedMask) != 0 ||
            (handledNet &&& ~~~landlockAccessNetSupportedMask) != 0 then
          (t, errnoValue einval)
        else if handledFs == 0 && handledNet == 0 then
          (t, errnoValue enomsg)
        else
          match p.fds.alloc p.fdLimit (.ruleset t.nextRulesetId) false with
          | none => (t, errnoValue emfile)
          | some (fd, fds') =>
              let rs : LandlockRuleset := { handledFs := handledFs, handledNet := handledNet }
              let p' := { p with fds := fds' }
              let entries' := t.entries.map (fun e =>
                if e.1 == pid then (e.1, p') else e)
              let rulesets' := t.rulesets ++ [(t.nextRulesetId, rs)]
              ({ t with entries := entries', rulesets := rulesets', nextRulesetId := t.nextRulesetId + 1 }, fd)

def ProcessTable.landlockAddRuleSyscall (t : ProcessTable) (pid rulesetFd ruleType
    ruleAttr flags : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if ruleType != landlockRulePathBeneath then (t, errnoValue einval)
  else if ruleAttr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup rulesetFd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .ruleset rsId =>
                match t.rulesetFind? rsId with
                | none => (t, errnoValue ebadfd)
                | some rs =>
                    let mem := p.machine.cpu.mem
                    let allowed := mem.read64 ruleAttr
                    let parentFd := (mem.read32 (ruleAttr + 8)).toUInt64
                    if allowed == 0 then (t, errnoValue enomsg)
                    else if (allowed &&& ~~~rs.handledFs) != 0 then (t, errnoValue einval)
                    else
                      match p.fds.lookup parentFd with
                      | none => (t, errnoValue ebadf)
                      | some pEntry =>
                          match pEntry.kind with
                          | .file fileId =>
                              match t.openFiles.lookup fileId with
                              | none => (t, errnoValue ebadf)
                              | some desc =>
                                  let rs' := { rs with rules := rs.rules ++ [(desc.path, allowed)] }
                                  (t.rulesetSet rsId rs', 0)
                          | _ => (t, errnoValue ebadfd)
            | _ => (t, errnoValue ebadfd)

def ProcessTable.landlockRestrictSelfSyscall (t : ProcessTable) (pid rulesetFd flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup rulesetFd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .ruleset rsId =>
                match t.rulesetFind? rsId with
                | none => (t, errnoValue ebadfd)
                | some rs =>
                    if p.noNewPrivs == 0 then (t, errnoValue eperm)
                    else
                      let t1 := t.rulesetSet rsId { rs with restricted := true }
                      let p' := { p with landlockDomains := p.landlockDomains + 1 }
                      let entries' := t1.entries.map (fun e =>
                        if e.1 == pid then (e.1, p') else e)
                      ({ t1 with entries := entries' }, 0)
            | _ => (t, errnoValue ebadfd)

def ProcessTable.ioUringFind? (t : ProcessTable) (id : UInt64) : Option IoUringState :=
  (t.ioUrings.find? (fun e => e.1 == id)).map (·.2)

def ProcessTable.ioUringSet (t : ProcessTable) (id : UInt64)
    (st : IoUringState) : ProcessTable :=
  { t with ioUrings := t.ioUrings.map (fun e => if e.1 == id then (e.1, st) else e) }

def ProcessTable.ioUringSetupSyscall (t : ProcessTable) (pid entries params : UInt64) :
    ProcessTable × UInt64 :=
  if entries == 0 || entries > ioUringMaxEntries then (t, errnoValue einval)
  else if params == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let flags := (mem.read32 (params + 8)).toUInt64
        if (flags &&& ~~~ioUringSetupSupportedFlagsMask) != 0 then
          (t, errnoValue einval)
        else
          let reqCq := (mem.read32 (params + 4)).toUInt64
          let cqRaw := if (flags &&& ioUringSetupCqsize) != 0 then reqCq else entries * 2
          if cqRaw < entries || cqRaw > ioUringMaxEntries * 2 then (t, errnoValue einval)
          else
            let state : IoUringState :=
              { entries := entries.toNat, cqEntries := cqRaw.toNat,
                flags := flags, enabled := (flags &&& ioUringSetupDisabled) == 0 }
            match p.fds.alloc p.fdLimit (.ioUring t.nextIoUringId) false with
            | none => (t, errnoValue emfile)
            | some (fd, fds') =>
                let mem' := mem.write32 params entries.toUInt32
                let mem' := mem'.write32 (params + 4) cqRaw.toUInt32
                let mem' := mem'.write32 (params + 8) flags.toUInt32
                let mem' := mem'.write32 (params + 20) ioUringFeatures.toUInt32
                let p' := { p with fds := fds', machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem' } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, p') else e)
                let t1 := { t with entries := entries' }
                let t2 := { t1 with ioUrings := t.ioUrings ++ [(t.nextIoUringId, state)] }
                let t3 := { t2 with nextIoUringId := t.nextIoUringId + 1 }
                (t3, fd)

def ProcessTable.ioUringEnterSyscall (t : ProcessTable) (pid fd toSubmit minComplete
    flags sig sigsz : UInt64) : ProcessTable × UInt64 :=
  if (flags &&& ~~~ioUringEnterSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if sig != 0 && sigsz != 8 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .ioUring ringId =>
                match t.ioUringFind? ringId with
                | none => (t, errnoValue ebadf)
                | some ring =>
                    if !ring.enabled then (t, errnoValue einval)
                    else if toSubmit > UInt64.ofNat ring.entries then (t, errnoValue einval)
                    else if minComplete > UInt64.ofNat ring.cqEntries then (t, errnoValue einval)
                    else
                      let ring' := { ring with submitCount := ring.submitCount + toSubmit.toNat }
                      (t.ioUringSet ringId ring', toSubmit)
            | _ => (t, errnoValue ebadf)

def ProcessTable.ioUringRegisterSyscall (t : ProcessTable) (pid fd opcode arg nrArgs : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .ioUring ringId =>
              match t.ioUringFind? ringId with
              | none => (t, errnoValue ebadf)
              | some ring =>
                  if opcode == ioUringRegisterBuffers then
                    if nrArgs == 0 || nrArgs > ioUringMaxRegistered then (t, errnoValue einval)
                    else if arg == 0 then (t, errnoValue efault)
                    else (t.ioUringSet ringId { ring with registeredBuffers := nrArgs.toNat }, 0)
                  else if opcode == ioUringUnregisterBuffers then
                    if nrArgs != 0 then (t, errnoValue einval)
                    else (t.ioUringSet ringId { ring with registeredBuffers := 0 }, 0)
                  else if opcode == ioUringRegisterFiles then
                    if nrArgs == 0 || nrArgs > ioUringMaxRegistered then (t, errnoValue einval)
                    else if arg == 0 then (t, errnoValue efault)
                    else (t.ioUringSet ringId { ring with registeredFiles := nrArgs.toNat }, 0)
                  else if opcode == ioUringUnregisterFiles then
                    if nrArgs != 0 then (t, errnoValue einval)
                    else (t.ioUringSet ringId { ring with registeredFiles := 0 }, 0)
                  else if opcode == ioUringRegisterEventfd then
                    if nrArgs != 1 then (t, errnoValue einval)
                    else if arg == 0 then (t, errnoValue efault)
                    else
                      let efd := (p.machine.cpu.mem.read32 arg).toUInt64
                      match p.fds.lookup efd with
                      | none => (t, errnoValue ebadf)
                      | some efEntry =>
                          match efEntry.kind with
                          | .eventfd _ =>
                              (t.ioUringSet ringId { ring with eventfdFd := efd }, 0)
                          | _ => (t, errnoValue ebadf)
                  else if opcode == ioUringUnregisterEventfd then
                    if nrArgs != 0 then (t, errnoValue einval)
                    else (t.ioUringSet ringId { ring with eventfdFd := 0 }, 0)
                  else (t, errnoValue einval)
          | _ => (t, errnoValue ebadf)

def ProcessTable.fsContextFind? (t : ProcessTable) (id : UInt64) : Option FsContextState :=
  (t.fsContexts.find? (fun e => e.1 == id)).map (·.2)

def ProcessTable.fsContextSet (t : ProcessTable) (id : UInt64)
    (st : FsContextState) : ProcessTable :=
  { t with fsContexts := t.fsContexts.map (fun e => if e.1 == id then (e.1, st) else e) }

def ProcessTable.mountFind? (t : ProcessTable) (id : UInt64) : Option MountState :=
  (t.mounts.find? (fun e => e.1 == id)).map (·.2)

def ProcessTable.mountSet (t : ProcessTable) (id : UInt64)
    (st : MountState) : ProcessTable :=
  { t with mounts := t.mounts.map (fun e => if e.1 == id then (e.1, st) else e) }

def ProcessTable.mountFindAttached? (t : ProcessTable) (path : String) :
    Option (UInt64 × MountState) :=
  t.mounts.find? (fun e => e.2.attached && e.2.attachedPath == path)

private def mountAttrValid (v : UInt64) : Bool :=
  if (v &&& ~~~mountAttrSupportedMask) != 0 then false
  else
    let atime := v &&& mountAttrAtimeMask
    atime == 0 || atime == mountAttrNoatime || atime == mountAttrStrictatime

private def mountPropagationValid (v : UInt64) : Bool :=
  v == 0 || v == msUnbindable || v == msPrivate || v == msSlave || v == msShared

private def ProcessTable.dirfdBasePath? (t : ProcessTable) (p : Process)
    (dirfd : UInt64) : Except UInt64 String :=
  if dirfd == atFdcwd then .ok p.cwd
  else
    match p.fds.lookup dirfd with
    | none => .error ebadf
    | some entry =>
        match entry.kind with
        | .file fileId =>
            match t.openFiles.lookup fileId with
            | none => .error ebadf
            | some desc => if desc.isDir then .ok desc.path else .error enotdir
        | .mount mountId =>
            match t.mountFind? mountId with
            | none => .error ebadf
            | some m =>
                if m.sourcePath != "" then .ok m.sourcePath
                else if m.attachedPath != "" then .ok m.attachedPath
                else .error enoent
        | _ => .error enotdir

private def ProcessTable.resolvePathAt (t : ProcessTable) (p : Process)
    (dirfd : UInt64) (raw : String) : Except UInt64 String :=
  if raw.startsWith "/" || dirfd == atFdcwd then
    .ok (resolvePathFollow p.cwd t.symlinks raw)
  else
    match t.dirfdBasePath? p dirfd with
    | .error e => .error e
    | .ok base => .ok (resolvePathFollow base t.symlinks raw)

private def ProcessTable.emptyPathFromFd? (t : ProcessTable) (p : Process)
    (dirfd : UInt64) : Except UInt64 String :=
  if dirfd == atFdcwd then .error eacces
  else
    match p.fds.lookup dirfd with
    | none => .error ebadf
    | some entry =>
        match entry.kind with
        | .file fileId =>
            match t.openFiles.lookup fileId with
            | none => .error ebadf
            | some desc => .ok desc.path
        | .mount mountId =>
            match t.mountFind? mountId with
            | none => .error ebadf
            | some m =>
                if m.attachedPath != "" then .ok m.attachedPath
                else if m.sourcePath != "" then .ok m.sourcePath
                else .error enoent
        | _ => .error eacces

def ProcessTable.openTreeSyscall (t : ProcessTable) (pid dirfd pathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~openTreeSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if pathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        match readCStringAt mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let srcRes : Except UInt64 String :=
              if raw == "" then
                if (flags &&& atEmptyPath) == 0 then .error enoent
                else t.emptyPathFromFd? p dirfd
              else
                match t.resolvePathAt p dirfd raw with
                | .error e => .error e
                | .ok resolved =>
                    if t.isDirPath resolved || t.pathExists resolved then .ok resolved
                    else .error enoent
            match srcRes with
            | .error e => (t, errnoValue e)
            | .ok srcPath =>
                match p.fds.alloc p.fdLimit (.mount t.nextMountId)
                    ((flags &&& openTreeCloexec) != 0) with
                | none => (t, errnoValue emfile)
                | some (fd, fds') =>
                    let m : MountState :=
                      { sourcePath := srcPath, clone := (flags &&& openTreeClone) != 0 }
                    let p' := { p with fds := fds' }
                    let t1 := t.replaceProcess pid p'
                    let t2 := { t1 with mounts := t1.mounts ++ [(t.nextMountId, m)] }
                    ({ t2 with nextMountId := t.nextMountId + 1 }, fd)

def ProcessTable.fsopenSyscall (t : ProcessTable) (pid fsNamePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~fsopenSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if fsNamePtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem fsNamePtr with
        | none => (t, errnoValue efault)
        | some name =>
            if name == "" then (t, errnoValue einval)
            else
              match p.fds.alloc p.fdLimit (.fsContext t.nextFsContextId)
                  ((flags &&& fsopenCloexec) != 0) with
              | none => (t, errnoValue emfile)
              | some (fd, fds') =>
                  let ctx : FsContextState := { fsType := name }
                  let p' := { p with fds := fds' }
                  let t1 := t.replaceProcess pid p'
                  let t2 := { t1 with fsContexts := t1.fsContexts ++ [(t.nextFsContextId, ctx)] }
                  ({ t2 with nextFsContextId := t.nextFsContextId + 1 }, fd)

def ProcessTable.fsconfigSyscall (t : ProcessTable) (pid fd cmd keyPtr valuePtr aux : UInt64) :
    ProcessTable × UInt64 :=
  if cmd > fsconfigMaxCmd then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .fsContext ctxId =>
                match t.fsContextFind? ctxId with
                | none => (t, errnoValue ebadf)
                | some ctx =>
                    let mem := p.machine.cpu.mem
                    let keyCheck : Except UInt64 Unit :=
                      if keyPtr == 0 then .error einval
                      else match readCStringAt mem keyPtr with
                        | none => .error efault
                        | some k => if k == "" then .error einval else .ok ()
                    let bump := fun (c : FsContextState) =>
                      (t.fsContextSet ctxId { c with optionCount := c.optionCount + 1 }, 0)
                    if cmd == fsconfigSetFlag then
                      match keyCheck with
                      | .error e => (t, errnoValue e)
                      | .ok _ =>
                          if valuePtr != 0 || aux != 0 then (t, errnoValue einval)
                          else bump ctx
                    else if cmd == fsconfigSetString || cmd == fsconfigSetPath ||
                        cmd == fsconfigSetPathEmpty then
                      match keyCheck with
                      | .error e => (t, errnoValue e)
                      | .ok _ =>
                          if valuePtr == 0 then (t, errnoValue efault)
                          else if aux != 0 && cmd != fsconfigSetPath &&
                              cmd != fsconfigSetPathEmpty then (t, errnoValue einval)
                          else match readCStringAt mem valuePtr with
                            | none => (t, errnoValue efault)
                            | some _ => bump ctx
                    else if cmd == fsconfigSetBinary then
                      match keyCheck with
                      | .error e => (t, errnoValue e)
                      | .ok _ =>
                          if valuePtr == 0 then (t, errnoValue efault)
                          else if aux == 0 then (t, errnoValue einval)
                          else bump ctx
                    else if cmd == fsconfigSetFd then
                      match keyCheck with
                      | .error e => (t, errnoValue e)
                      | .ok _ =>
                          if valuePtr != 0 then (t, errnoValue einval)
                          else if !(p.fds.has aux) then (t, errnoValue ebadf)
                          else bump ctx
                    else
                      if keyPtr != 0 || valuePtr != 0 || aux != 0 then (t, errnoValue einval)
                      else if cmd == fsconfigCmdCreate || cmd == fsconfigCmdCreateExcl then
                        (t.fsContextSet ctxId { ctx with created := true }, 0)
                      else
                        (t.fsContextSet ctxId { ctx with reconfigured := true }, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.fsmountSyscall (t : ProcessTable) (pid fd flags msFlags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~fsmountSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if !mountAttrValid msFlags then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .fsContext ctxId =>
                match t.fsContextFind? ctxId with
                | none => (t, errnoValue ebadf)
                | some ctx =>
                    if !ctx.created then (t, errnoValue einval)
                    else
                      match p.fds.alloc p.fdLimit (.mount t.nextMountId)
                          ((flags &&& fsmountCloexec) != 0) with
                      | none => (t, errnoValue emfile)
                      | some (mfd, fds') =>
                          let m : MountState :=
                            { fsType := ctx.fsType, mountAttr := msFlags,
                              contextId := ctxId }
                          let p' := { p with fds := fds' }
                          let t1 := t.replaceProcess pid p'
                          let t2 := { t1 with mounts := t1.mounts ++ [(t.nextMountId, m)] }
                          ({ t2 with nextMountId := t.nextMountId + 1 }, mfd)
            | _ => (t, errnoValue ebadf)

def ProcessTable.fspickSyscall (t : ProcessTable) (pid dirfd pathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~fspickSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if pathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let pathRes : Except UInt64 String :=
              if raw == "" then
                if (flags &&& fspickEmptyPath) == 0 then .error enoent
                else t.emptyPathFromFd? p dirfd
              else
                match t.resolvePathAt p dirfd raw with
                | .error e => .error e
                | .ok resolved =>
                    if t.isDirPath resolved then .ok resolved
                    else if t.pathExists resolved then .error enotdir
                    else .error enoent
            match pathRes with
            | .error e => (t, errnoValue e)
            | .ok picked =>
                match p.fds.alloc p.fdLimit (.fsContext t.nextFsContextId)
                    ((flags &&& fspickCloexec) != 0) with
                | none => (t, errnoValue emfile)
                | some (fd, fds') =>
                    let ctx : FsContextState := { pickedPath := picked }
                    let p' := { p with fds := fds' }
                    let t1 := t.replaceProcess pid p'
                    let t2 := { t1 with fsContexts := t1.fsContexts ++ [(t.nextFsContextId, ctx)] }
                    ({ t2 with nextFsContextId := t.nextFsContextId + 1 }, fd)

def ProcessTable.moveMountSyscall (t : ProcessTable) (pid fromDfd fromPathPtr toDfd
    toPathPtr flags : UInt64) : ProcessTable × UInt64 :=
  if (flags &&& ~~~moveMountSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if fromPathPtr == 0 || toPathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        match readCStringAt mem fromPathPtr, readCStringAt mem toPathPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some fromRaw, some toRaw =>
            let srcRes : Except UInt64 (UInt64 × MountState) :=
              if fromRaw == "" then
                if (flags &&& moveMountFEmptyPath) == 0 then .error enoent
                else match p.fds.lookup fromDfd with
                  | none => .error ebadf
                  | some entry =>
                      match entry.kind with
                      | .mount mid =>
                          match t.mountFind? mid with
                          | some m => .ok (mid, m)
                          | none => .error ebadf
                      | _ => .error einval
              else
                match t.resolvePathAt p fromDfd fromRaw with
                | .error e => .error e
                | .ok fromPath =>
                    match t.mountFindAttached? fromPath with
                    | some e => .ok e
                    | none => .error einval
            match srcRes with
            | .error e => (t, errnoValue e)
            | .ok (srcId, srcMount) =>
                let dstRes : Except UInt64 String :=
                  if toRaw == "" then
                    if (flags &&& moveMountTEmptyPath) == 0 then .error enoent
                    else match p.fds.lookup toDfd with
                      | none => .error ebadf
                      | some entry =>
                          match entry.kind with
                          | .file fileId =>
                              match t.openFiles.lookup fileId with
                              | none => .error ebadf
                              | some desc =>
                                  if desc.path != "" then .ok desc.path else .error enoent
                          | .mount mid =>
                              match t.mountFind? mid with
                              | none => .error ebadf
                              | some m =>
                                  if m.attachedPath != "" then .ok m.attachedPath
                                  else if m.sourcePath != "" then .ok m.sourcePath
                                  else .error enoent
                          | _ => .error einval
                  else
                    match t.resolvePathAt p toDfd toRaw with
                    | .error e => .error e
                    | .ok dst =>
                        if t.isDirPath dst then .ok dst
                        else if t.pathExists dst then .error enotdir
                        else .error enoent
                match dstRes with
                | .error e => (t, errnoValue e)
                | .ok dstPath =>
                    let src' := { srcMount with attached := true, attachedPath := dstPath }
                    (t.mountSet srcId src', 0)

def ProcessTable.mountSetattrSyscall (t : ProcessTable) (pid dirfd pathPtr flags
    uattr usize : UInt64) : ProcessTable × UInt64 :=
  if (flags &&& ~~~mountSetattrSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if usize < mountSetattrSizeVer0 then (t, errnoValue einval)
  else if uattr == 0 then (t, errnoValue efault)
  else if pathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let attrSet := mem.read64 uattr
        let attrClr := mem.read64 (uattr + 8)
        let propagation := mem.read64 (uattr + 16)
        let usernsFd := mem.read64 (uattr + 24)
        if (attrSet &&& attrClr) != 0 then (t, errnoValue einval)
        else if !mountAttrValid attrSet || !mountAttrValid attrClr then
          (t, errnoValue einval)
        else if !mountPropagationValid propagation || usernsFd != 0 then
          (t, errnoValue einval)
        else
          match readCStringAt mem pathPtr with
          | none => (t, errnoValue efault)
          | some raw =>
              let targetRes : Except UInt64 (UInt64 × MountState) :=
                if raw == "" then
                  if (flags &&& atEmptyPath) == 0 then .error enoent
                  else if dirfd == atFdcwd then .error eacces
                  else match p.fds.lookup dirfd with
                    | none => .error ebadf
                    | some entry =>
                        match entry.kind with
                        | .mount mid =>
                            match t.mountFind? mid with
                            | some m => .ok (mid, m)
                            | none => .error ebadf
                        | _ => .error einval
                else
                  match t.resolvePathAt p dirfd raw with
                  | .error e => .error e
                  | .ok resolved =>
                      match t.mountFindAttached? resolved with
                      | some e => .ok e
                      | none => .error einval
              match targetRes with
              | .error e => (t, errnoValue e)
              | .ok (mid, old) =>
                  let newAttr := (old.mountAttr &&& ~~~attrClr) ||| attrSet
                  let newProp := if propagation != 0 then propagation else old.propagation
                  (t.mountSet mid { old with mountAttr := newAttr, propagation := newProp }, 0)

private def writeMountIdList (mem : Memory) (ptr : UInt64) (ids : List UInt64) : Memory :=
  let rec go (i : Nat) (m : Memory) : List UInt64 → Memory
    | [] => m
    | id :: rest => go (i + 1) (m.write64 (ptr + UInt64.ofNat (i * 8)) id) rest
  go 0 mem ids

def ProcessTable.statmountSyscall (t : ProcessTable) (pid req buf bufsize flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if req == 0 || buf == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let reqSize := (mem.read32 req).toUInt64
        let spare := (mem.read32 (req + 4)).toUInt64
        if reqSize < mntIdReqSizeVer0 then (t, errnoValue einval)
        else if spare != 0 then (t, errnoValue einval)
        else
          let reqMntId := mem.read64 (req + 8)
          let reqMask := mem.read64 (req + 16)
          if (reqMask &&& ~~~statmountSupportedMask) != 0 then (t, errnoValue einval)
          else
            let mid := if reqMntId == lsmtRoot then 1 else reqMntId
            match t.mountFind? mid with
            | none => (t, errnoValue enoent)
            | some m =>
                let rootStr := if m.sourcePath != "" then m.sourcePath else "/"
                let pointStr := if m.attachedPath != "" then m.attachedPath else "/"
                let fsBytes :=
                  if (reqMask &&& statmountFsType) != 0 then
                    m.fsType.toUTF8.toList ++ [0]
                  else []
                let rootBytes :=
                  if (reqMask &&& statmountMntRoot) != 0 then
                    rootStr.toUTF8.toList ++ [0]
                  else []
                let pointBytes :=
                  if (reqMask &&& statmountMntPoint) != 0 then
                    pointStr.toUTF8.toList ++ [0]
                  else []
                let fsOff := 0
                let rootOff := fsBytes.length
                let pointOff := fsBytes.length + rootBytes.length
                let blob := fsBytes ++ rootBytes ++ pointBytes
                let total := UInt64.ofNat (statmountStructSize + blob.length)
                if bufsize < total then (t, errnoValue eoverflow)
                else
                  let m0 := (List.range (statmountStructSize / 8)).foldl
                    (fun mm i => mm.write64 (buf + UInt64.ofNat (i * 8)) 0) mem
                  let m1 := m0.write32 buf total.toUInt32
                  let m1 := m1.write64 (buf + 8) reqMask
                  let m2 :=
                    if (reqMask &&& statmountSbBasic) != 0 then
                      let mm := m1.write32 (buf + 16) 0
                      let mm := mm.write32 (buf + 20) 1
                      let mm := mm.write64 (buf + 24) 0x01021994
                      let sbFlags : UInt32 :=
                        if (m.mountAttr &&& mountAttrRdonly) != 0 then 1 else 0
                      mm.write32 (buf + 32) sbFlags
                    else m1
                  let m3 :=
                    if (reqMask &&& statmountMntBasic) != 0 then
                      let mm := m2.write64 (buf + 40) mid
                      let mm := mm.write64 (buf + 48) 0
                      let mm := mm.write32 (buf + 56) mid.toUInt32
                      let mm := mm.write32 (buf + 60) 0
                      let mm := mm.write64 (buf + 64) m.mountAttr
                      let mm := mm.write64 (buf + 72) m.propagation
                      let mm := mm.write64 (buf + 80) 0
                      mm.write64 (buf + 88) 0
                    else m2
                  let m4 :=
                    if (reqMask &&& statmountPropagateFrom) != 0 then
                      m3.write64 (buf + 96) 0
                    else m3
                  let m5 :=
                    if (reqMask &&& statmountMntRoot) != 0 then
                      m4.write32 (buf + UInt64.ofNat statmountMntRootOffset)
                        (UInt64.ofNat rootOff).toUInt32
                    else m4
                  let m6 :=
                    if (reqMask &&& statmountMntPoint) != 0 then
                      m5.write32 (buf + UInt64.ofNat statmountMntPointOffset)
                        (UInt64.ofNat pointOff).toUInt32
                    else m5
                  let m7 :=
                    if (reqMask &&& statmountFsType) != 0 then
                      m6.write32 (buf + UInt64.ofNat statmountFsTypeOffset)
                        (UInt64.ofNat fsOff).toUInt32
                    else m6
                  let m8 := fdWriteBytesAt m7
                    (buf + UInt64.ofNat statmountStrOffset) blob
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := m8 } } }
                  (t.replaceProcess pid p', 0)

def ProcessTable.listmountSyscall (t : ProcessTable) (pid req idsPtr nrMntIds flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~listmountReverse) != 0 then (t, errnoValue einval)
  else if req == 0 || idsPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let reqSize := (mem.read32 req).toUInt64
        let spare := (mem.read32 (req + 4)).toUInt64
        if reqSize < mntIdReqSizeVer0 then (t, errnoValue einval)
        else if spare != 0 then (t, errnoValue einval)
        else
          let reqMntId := mem.read64 (req + 8)
          let lastId := mem.read64 (req + 16)
          let validParent :=
            reqMntId == lsmtRoot || reqMntId == 0 || (t.mountFind? reqMntId).isSome
          if !validParent then (t, errnoValue enoent)
          else
            let allIds :=
              if reqMntId == lsmtRoot || reqMntId == 0 then
                t.mounts.map (·.1)
              else []
            let reverse := (flags &&& listmountReverse) != 0
            let ordered := if reverse then allIds.reverse else allIds
            let filtered :=
              if lastId == 0 then ordered
              else if reverse then ordered.filter (fun id => id < lastId)
              else ordered.filter (fun id => id > lastId)
            let n := min filtered.length nrMntIds.toNat
            let chosen := filtered.take n
            let mem' := writeMountIdList mem idsPtr chosen
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }
            (t.replaceProcess pid p', UInt64.ofNat n)

private def lsmWriteCtx (m : Memory) (base : UInt64) (id : UInt64)
    (ctx : List UInt8) : Memory :=
  let ctxLen := ctx.length
  let rawLen := lsmCtxHeaderSize + ctxLen
  let aligned := ((rawLen + 7) / 8) * 8
  let m0 := (m.write64 base id).write64 (base + 8) 0
  let m1 := m0.write64 (base + 16) (UInt64.ofNat aligned)
  let m2 := m1.write64 (base + 24) (UInt64.ofNat ctxLen)
  let m3 := fdWriteBytesAt m2 (base + UInt64.ofNat lsmCtxHeaderSize) ctx
  (List.range (aligned - rawLen)).foldl
    (fun mm i => mm.write8
      (base + UInt64.ofNat (lsmCtxHeaderSize + ctxLen + i)) 0) m3

def ProcessTable.lsmListModulesSyscall (t : ProcessTable) (pid idsPtr sizePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if sizePtr == 0 || idsPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let reqSize := mem.read64 sizePtr
        if reqSize < UInt64.ofNat lsmListModulesSize then
          let mem' := mem.write64 sizePtr (UInt64.ofNat lsmListModulesSize)
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem' } } }
          (t.replaceProcess pid p', errnoValue erange)
        else
          let mem' := (mem.write64 idsPtr lsmIdCapability)
          let mem' := mem'.write64 (idsPtr + 8) lsmIdLandlock
          let mem' := mem'.write64 sizePtr (UInt64.ofNat lsmListModulesSize)
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem' } } }
          (t.replaceProcess pid p', 0)

def ProcessTable.lsmGetSelfAttrSyscall (t : ProcessTable) (pid attr ctxPtr sizePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~lsmFlagSingle) != 0 then (t, errnoValue einval)
  else if attr < lsmAttrMin || attr > lsmAttrMax then (t, errnoValue einval)
  else if sizePtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let single := (flags &&& lsmFlagSingle) != 0
        let capCtx := "capability".toUTF8.toList ++ [0]
        let llCtx := "landlock".toUTF8.toList ++ [0]
        let total : Nat :=
          if attr != lsmAttrCurrent then 0
          else if single then lsmCtxEntrySize
          else lsmCtxEntrySize * 2
        let reqSize := mem.read64 sizePtr
        if reqSize < UInt64.ofNat total then
          let mem' := mem.write64 sizePtr (UInt64.ofNat total)
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem' } } }
          (t.replaceProcess pid p', errnoValue erange)
        else if ctxPtr == 0 then (t, errnoValue efault)
        else
          let mem' :=
            if attr != lsmAttrCurrent then mem
            else
              let m1 := lsmWriteCtx mem ctxPtr lsmIdCapability capCtx
              if single then m1
              else lsmWriteCtx m1 (ctxPtr + UInt64.ofNat lsmCtxEntrySize)
                lsmIdLandlock llCtx
          let mem'' := mem'.write64 sizePtr (UInt64.ofNat total)
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem'' } } }
          (t.replaceProcess pid p', 0)

def ProcessTable.lsmSetSelfAttrSyscall (t : ProcessTable) (pid attr ctxPtr size flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if attr < lsmAttrMin || attr > lsmAttrMax then (t, errnoValue einval)
  else if ctxPtr == 0 then (t, errnoValue efault)
  else if size < UInt64.ofNat lsmCtxHeaderSize then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let id := mem.read64 ctxPtr
        let cflags := mem.read64 (ctxPtr + 8)
        let len := mem.read64 (ctxPtr + 16)
        let ctxLen := mem.read64 (ctxPtr + 24)
        if cflags != 0 then (t, errnoValue einval)
        else if id != lsmIdCapability && id != lsmIdLandlock then
          (t, errnoValue einval)
        else if len < UInt64.ofNat lsmCtxHeaderSize || len > size then
          (t, errnoValue einval)
        else if ctxLen > len - UInt64.ofNat lsmCtxHeaderSize then
          (t, errnoValue einval)
        else if ctxLen > 4096 then (t, errnoValue einval)
        else
          let p' := { p with
            lsmAttrSet := attr, lsmCtxId := id, lsmCtxLen := ctxLen }
          (t.replaceProcess pid p', 0)

def ProcessTable.processMreleaseSyscall (t : ProcessTable) (pid pidfd flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup pidfd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .pidfd targetPid =>
                match t.find? targetPid with
                | none => (t, errnoValue esrch)
                | some target =>
                    if target.exitCode.isNone then (t, errnoValue einval)
                    else
                      let target' := { target with memReleased := true }
                      (t.replaceProcess targetPid target', 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.setMempolicyHomeNodeSyscall (t : ProcessTable) (pid start len homeNode
    flags : UInt64) : ProcessTable × UInt64 :=
  if flags != 0 || (start &&& 0xFFF) != 0 || len == 0 ||
      homeNode >= mempolicyMaxNode then (t, errnoValue einval)
  else if start + len < start then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let p' := { p with mempolicyStart := start, mempolicyLen := len,
                            mempolicyHomeNode := homeNode }
        (t.replaceProcess pid p', 0)

def ProcessTable.cachestatSyscall (t : ProcessTable) (pid fd rangePtr statPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if flags != 0 then (t, errnoValue einval)
  else if rangePtr == 0 || statPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    let mem := p.machine.cpu.mem
                    let off := mem.read64 rangePtr
                    let len := mem.read64 (rangePtr + 8)
                    if (off &&& 0xFFF) != 0 || len == 0 then (t, errnoValue einval)
                    else if off + len < off then (t, errnoValue einval)
                    else
                      match t.fsFind? desc.path with
                      | none => (t, errnoValue ebadf)
                      | some content =>
                          let fileLen := UInt64.ofNat content.length
                          let avail := if fileLen > off then fileLen - off else 0
                          let rangePages := len / cachestatPageSize +
                            (if len % cachestatPageSize == 0 then 0 else 1)
                          let filePages := avail / cachestatPageSize +
                            (if avail % cachestatPageSize == 0 then 0 else 1)
                          let nrCache := if rangePages < filePages then rangePages else filePages
                          let mem1 := mem.write64 statPtr nrCache
                          let mem1 := mem1.write64 (statPtr + 8) 0
                          let mem1 := mem1.write64 (statPtr + 16) 0
                          let mem1 := mem1.write64 (statPtr + 24) 0
                          let mem1 := mem1.write64 (statPtr + 32) 0
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem1 } } }
                          (t.replaceProcess pid p', 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.mapShadowStackSyscall (t : ProcessTable) (pid addr size flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~shadowStackSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if size == 0 || (size &&& 0xFFF) != 0 then (t, errnoValue einval)
  else if addr != 0 && (addr &&& 0xFFF) != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let base := if addr != 0 then addr else pageAlignUp p.mmapNext
        if base + size < base then (t, errnoValue enomem)
        else
          let next := if base + size > p.mmapNext then base + size else p.mmapNext
          let p' := { p with mmapNext := next }
          (t.replaceProcess pid p', base)

def mempolicyAllowedMask (maxnode : UInt64) : UInt64 :=
  if maxnode >= mempolicyMaxNode then 0xFFFFFFFFFFFFFFFF
  else UInt64.ofNat ((1 <<< maxnode.toNat) - 1)

def mempolicyModeValid (mode : UInt64) : Bool :=
  if (mode &&& ~~~(mpolModeFlagsMask ||| 7)) != 0 then false
  else (mode &&& 7) < mpolMax

def mempolicyNodesFor (mem : Memory) (mode nodemask maxnode : UInt64) :
    Except UInt64 UInt64 :=
  let baseMode := mode &&& 7
  if baseMode == mpolDefault || baseMode == mpolLocal then
    if nodemask == 0 && maxnode == 0 then .ok 0 else .error einval
  else if maxnode == 0 || maxnode > mempolicyMaxNode then .error einval
  else if nodemask == 0 then .error efault
  else
    let mask := mem.read64 nodemask
    if mask == 0 || (mask &&& ~~~mempolicyAllowedMask maxnode) != 0 then
      .error einval
    else .ok mask

def ProcessTable.setMempolicySyscall (t : ProcessTable) (pid mode nodemask maxnode : UInt64) :
    ProcessTable × UInt64 :=
  if !mempolicyModeValid mode then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match mempolicyNodesFor p.machine.cpu.mem mode nodemask maxnode with
        | .error e => (t, errnoValue e)
        | .ok mask =>
            let p' := { p with mempolicyMode := mode, mempolicyNodes := mask }
            (t.replaceProcess pid p', 0)

def ProcessTable.getMempolicySyscall (t : ProcessTable) (pid modePtr nodemaskPtr maxnode
    addr flags : UInt64) : ProcessTable × UInt64 :=
  let _ := addr
  if flags != 0 then (t, errnoValue einval)
  else if modePtr == 0 && nodemaskPtr == 0 then (t, errnoValue efault)
  else if nodemaskPtr != 0 && (maxnode == 0 || maxnode > mempolicyMaxNode) then
    (t, errnoValue einval)
  else if nodemaskPtr == 0 && maxnode != 0 then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let mem1 :=
          if modePtr != 0 then mem.write32 modePtr p.mempolicyMode.toUInt32 else mem
        let mem2 :=
          if nodemaskPtr != 0 then
            mem1.write64 nodemaskPtr (p.mempolicyNodes &&& mempolicyAllowedMask maxnode)
          else mem1
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem2 } } }
        (t.replaceProcess pid p', 0)

def ProcessTable.mbindSyscall (t : ProcessTable) (pid addr len mode nodemask maxnode
    flags : UInt64) : ProcessTable × UInt64 :=
  if (addr &&& 0xFFF) != 0 || len == 0 then (t, errnoValue einval)
  else if (flags &&& ~~~mpolMFSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if !mempolicyModeValid mode then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match mempolicyNodesFor p.machine.cpu.mem mode nodemask maxnode with
        | .error e => (t, errnoValue e)
        | .ok mask =>
            let p' := { p with mbindStart := addr, mbindLen := len,
                                mbindMode := mode, mbindNodes := mask,
                                mbindFlags := flags }
            (t.replaceProcess pid p', 0)

def ioprioValid (v : UInt64) : Bool :=
  if v > 0xFFFF then false
  else
    let cls := (v >>> ioprioClassShift) &&& ioprioClassMask
    if cls > ioprioClassIdle then false
    else if cls == ioprioClassNone then v == 0
    else if cls == ioprioClassIdle then (v &&& ioprioPrioMask) == 0
    else true

def ioprioClassRank (c : UInt64) : Nat :=
  if c == ioprioClassRt then 3
  else if c == ioprioClassBe then 2
  else if c == ioprioClassNone then 1
  else 0

def ioprioBetter (a b : UInt64) : Bool :=
  let ca := (a >>> ioprioClassShift) &&& ioprioClassMask
  let cb := (b >>> ioprioClassShift) &&& ioprioClassMask
  if ioprioClassRank ca != ioprioClassRank cb then
    ioprioClassRank ca > ioprioClassRank cb
  else if ca == ioprioClassRt || ca == ioprioClassBe then
    (a &&& ioprioLevelMask) < (b &&& ioprioLevelMask)
  else false

def ProcessTable.ioprioSetSyscall (t : ProcessTable) (pid which who ioprio : UInt64) :
    ProcessTable × UInt64 :=
  if which != ioprioWhoProcess && which != ioprioWhoPgrp && which != ioprioWhoUser then
    (t, errnoValue einval)
  else if !ioprioValid ioprio then (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some caller =>
        let matchPred : Process → Bool :=
          if which == ioprioWhoProcess then
            fun p => p.pid == (if who == 0 then pid else who)
          else if which == ioprioWhoPgrp then
            fun p => p.pgid == (if who == 0 then caller.pgid else who)
          else fun p => p.uid == (if who == 0 then caller.uid else who)
        if !t.entries.any (fun e => matchPred e.2) then (t, errnoValue esrch)
        else
          let entries' := t.entries.map (fun e =>
            if matchPred e.2 then (e.1, { e.2 with ioPriority := ioprio }) else e)
          ({ t with entries := entries' }, 0)

def ProcessTable.ioprioGetSyscall (t : ProcessTable) (pid which who : UInt64) :
    ProcessTable × UInt64 :=
  if which != ioprioWhoProcess && which != ioprioWhoPgrp && which != ioprioWhoUser then
    (t, errnoValue einval)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some caller =>
        let matchPred : Process → Bool :=
          if which == ioprioWhoProcess then
            fun p => p.pid == (if who == 0 then pid else who)
          else if which == ioprioWhoPgrp then
            fun p => p.pgid == (if who == 0 then caller.pgid else who)
          else fun p => p.uid == (if who == 0 then caller.uid else who)
        let matched := (t.entries.filter (fun e => matchPred e.2)).map (·.2)
        match matched with
        | [] => (t, errnoValue esrch)
        | p0 :: rest =>
            let best := rest.foldl (fun acc p =>
              if ioprioBetter p.ioPriority acc then p.ioPriority else acc) p0.ioPriority
            (t, best)

def capWordsForVersion : UInt64 → Option Nat
  | v => if v == capVersion1 then some 1
         else if v == capVersion2 || v == capVersion3 then some 2
         else none

private def capWriteSet (mem : Memory) (base eff perm inh : UInt64) (words : Nat) : Memory :=
  let lo := 0xFFFFFFFF
  let m := (mem.write32 base (eff &&& lo).toUInt32)
  let m := (m.write32 (base + 4) (perm &&& lo).toUInt32)
  let m := (m.write32 (base + 8) (inh &&& lo).toUInt32)
  if words <= 1 then m
  else
    let m := (m.write32 (base + 12) ((eff >>> 32).toUInt32))
    let m := (m.write32 (base + 16) ((perm >>> 32).toUInt32))
    m.write32 (base + 20) ((inh >>> 32).toUInt32)

private def capReadSet (mem : Memory) (base : UInt64) (words : Nat) : UInt64 × UInt64 × UInt64 :=
  let e0 := (mem.read32 base).toUInt64
  let p0 := (mem.read32 (base + 4)).toUInt64
  let i0 := (mem.read32 (base + 8)).toUInt64
  if words <= 1 then (e0 &&& 0xFFFFFFFF, p0 &&& 0xFFFFFFFF, i0 &&& 0xFFFFFFFF)
  else
    let e1 := (mem.read32 (base + 12)).toUInt64
    let p1 := (mem.read32 (base + 16)).toUInt64
    let i1 := (mem.read32 (base + 20)).toUInt64
    (e0 ||| (e1 <<< 32), p0 ||| (p1 <<< 32), i0 ||| (i1 <<< 32))

def ProcessTable.capgetSyscall (t : ProcessTable) (pid hdrp datap : UInt64) :
    ProcessTable × UInt64 :=
  if hdrp == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let version := (mem.read32 hdrp).toUInt64
        match capWordsForVersion version with
        | none =>
            let mem' := mem.write32 hdrp capVersion3.toUInt32
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }
            (t.replaceProcess pid p', errnoValue einval)
        | some words =>
            if datap == 0 then (t, errnoValue efault)
            else
              let hdrPid := (mem.read32 (hdrp + 4)).toUInt64
              if hdrPid > 0x7FFFFFFF then (t, errnoValue einval)
              else
                let targetPid := if hdrPid == 0 then pid else hdrPid
                match t.find? targetPid with
                | none => (t, errnoValue esrch)
                | some target =>
                    let mem' := capWriteSet mem datap target.capEffective
                      target.capPermitted target.capInheritable words
                    let p' := { p with machine := { p.machine with
                      cpu := { p.machine.cpu with mem := mem' } } }
                    (t.replaceProcess pid p', 0)

def ProcessTable.capsetSyscall (t : ProcessTable) (pid hdrp datap : UInt64) :
    ProcessTable × UInt64 :=
  if hdrp == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let version := (mem.read32 hdrp).toUInt64
        match capWordsForVersion version with
        | none =>
            let mem' := mem.write32 hdrp capVersion3.toUInt32
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem' } } }
            (t.replaceProcess pid p', errnoValue einval)
        | some words =>
            if datap == 0 then (t, errnoValue efault)
            else
              let hdrPid := (mem.read32 (hdrp + 4)).toUInt64
              if hdrPid != 0 && hdrPid != p.tid && hdrPid != p.pid then
                (t, errnoValue eperm)
              else
                let (eff, perm, inh) := capReadSet mem datap words
                if (eff ||| perm ||| inh) &&& ~~~capabilityFullMask != 0 then
                  (t, errnoValue einval)
                else if (eff &&& ~~~perm) != 0 then (t, errnoValue eperm)
                else if (perm &&& ~~~p.capPermitted) != 0 then
                  (t, errnoValue eperm)
                else if (inh &&& ~~~(p.capInheritable ||| p.capPermitted)) != 0 then
                  (t, errnoValue eperm)
                else
                  let p' := { p with capEffective := eff, capPermitted := perm,
                                     capInheritable := inh }
                  (t.replaceProcess pid p', 0)

def ProcessTable.personalitySyscall (t : ProcessTable) (pid persona : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if persona == personalityGet then (t, p.personality)
      else if (persona &&& ~~~personalitySupportedMask) != 0 then
        (t, errnoValue einval)
      else
        let old := p.personality
        let p' := { p with personality := persona }
        (t.replaceProcess pid p', old)

def rebootCommandValid (cmd : UInt64) : Bool :=
  cmd == rebootCmdRestart || cmd == rebootCmdHalt ||
  cmd == rebootCmdCadOn || cmd == rebootCmdCadOff ||
  cmd == rebootCmdPowerOff || cmd == rebootCmdRestart2 ||
  cmd == rebootCmdSwSuspend || cmd == rebootCmdKexec

def rebootMagic2Valid (v : UInt64) : Bool :=
  v == rebootMagic2 || v == rebootMagic2A ||
  v == rebootMagic2B || v == rebootMagic2C

def ProcessTable.vhangupSyscall (t : ProcessTable) (pid : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p => if p.euid != 0 then (t, errnoValue eperm) else (t, 0)

def ProcessTable.unshareSyscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if (flags &&& ~~~unshareSupportedNsMask) != 0 then (t, errnoValue einval)
      else
        let p' := { p with nsMask := p.nsMask ||| flags }
        (t.replaceProcess pid p', 0)

def ProcessTable.rebootSyscall (t : ProcessTable) (pid magic1 magic2 cmd : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if magic1 != rebootMagic1 || !rebootMagic2Valid magic2 then
        (t, errnoValue einval)
      else if !rebootCommandValid cmd then (t, errnoValue einval)
      else if cmd == rebootCmdCadOff then
        ({ t with cadEnabled := false }, 0)
      else if cmd == rebootCmdCadOn then
        ({ t with cadEnabled := true }, 0)
      else ({ t with rebootCmd := cmd }, 0)

def ProcessTable.seccompSyscall (t : ProcessTable) (pid op flags args : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if op == seccompSetModeStrict then
        if flags != 0 || args != 0 then (t, errnoValue einval)
        else if p.seccompMode != 0 then (t, errnoValue einval)
        else
          let p' := { p with seccompMode := 1, seccompFlags := 0 }
          (t.replaceProcess pid p', 0)
      else if op == seccompSetModeFilter then
        if (flags &&& ~~~seccompFilterFlagsMask) != 0 then (t, errnoValue einval)
        else if args == 0 then (t, errnoValue efault)
        else if p.noNewPrivs == 0 then (t, errnoValue eperm)
        else if p.seccompMode == 1 then (t, errnoValue einval)
        else
          let p' := { p with seccompMode := 2, seccompFlags := flags }
          (t.replaceProcess pid p', 0)
      else (t, errnoValue einval)

private def pkeyFindFreeLoop (mask : UInt64) : Nat → Nat → Option UInt64
  | 0, _ => none
  | fuel + 1, id =>
      if id > 15 then none
      else if (mask &&& UInt64.ofNat (1 <<< id)) == 0 then some (UInt64.ofNat id)
      else pkeyFindFreeLoop mask fuel (id + 1)

def ProcessTable.pkeyAllocSyscall (t : ProcessTable) (pid flags accessRights : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if flags != 0 || (accessRights &&& ~~~pkeyAccessMask) != 0 then
        (t, errnoValue einval)
      else
        match pkeyFindFreeLoop p.pkeyMask 15 1 with
        | none => (t, errnoValue enospc)
        | some id =>
            let bit := (1 : UInt64) <<< id
            let p' := { p with pkeyMask := p.pkeyMask ||| bit }
            (t.replaceProcess pid p', id)

def ProcessTable.pkeyFreeSyscall (t : ProcessTable) (pid pkey : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if pkey == 0 || pkey > pkeyMax then (t, errnoValue einval)
      else
        let bit := (1 : UInt64) <<< pkey
        if (p.pkeyMask &&& bit) == 0 then (t, errnoValue einval)
        else
          let p' := { p with pkeyMask := p.pkeyMask &&& ~~~bit }
          (t.replaceProcess pid p', 0)

def ProcessTable.pkeyMprotectSyscall (t : ProcessTable) (pid addr len prot pkey : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if addr == 0 || (addr &&& 0xFFF) != 0 || len == 0 then
        (t, errnoValue einval)
      else if (prot &&& ~~~(7 : UInt64)) != 0 then (t, errnoValue einval)
      else if pkey != pkeyDefault &&
          (pkey > pkeyMax || (p.pkeyMask &&& ((1 : UInt64) <<< pkey)) == 0) then
        (t, errnoValue einval)
      else if addr + len < addr then (t, errnoValue enomem)
      else (t, 0)

def ProcessTable.swaponSyscall (t : ProcessTable) (pid pathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if (flags &&& ~~~swapSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else if (flags &&& swapFlagPrefer) == 0 && (flags &&& swapFlagPrioMask) != 0 then
        (t, errnoValue einval)
      else if pathPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if t.directories.contains path then (t, errnoValue einval)
            else if (t.fsFind? path).isNone then (t, errnoValue enoent)
            else if (t.swaps.find? (fun e => e.1 == path)).isSome then
              (t, errnoValue ebusy)
            else ({ t with swaps := t.swaps ++ [(path, flags)] }, 0)

def ProcessTable.swapoffSyscall (t : ProcessTable) (pid pathPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if pathPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if (t.swaps.find? (fun e => e.1 == path)).isSome then
              ({ t with swaps := t.swaps.filter (fun e => e.1 != path) }, 0)
            else (t, errnoValue einval)

def mknodTypeValid (fileType : UInt32) : Bool :=
  fileType == 0 || fileType == statSIFReg || fileType == statSIFChr ||
  fileType == statSIFBlk || fileType == statSIFIfo || fileType == statSIFSock

private def fileTimeGet (l : List (String × UInt64)) (path : String) : UInt64 :=
  match l.find? (fun e => e.1 == path) with
  | some e => e.2
  | none => 0

private def fileTimeSet (l : List (String × UInt64)) (path : String) (v : UInt64) :
    List (String × UInt64) :=
  (l.filter (fun e => e.1 != path)) ++ [(path, v)]

def ProcessTable.mknodatSyscall (t : ProcessTable) (pid dirfd pathPtr mode dev : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  let _ := dev
  if pathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if t.pathExists path then (t, errnoValue eexist)
            else if !t.parentDirExists path then (t, errnoValue enoent)
            else
              let fileType := mode.toUInt32 &&& statSIFMT
              if !mknodTypeValid fileType then (t, errnoValue einval)
              else
                let parent := pathParent path
                if !t.permAllowsAt p parent true (permWrite ||| permExec) then
                  (t, errnoValue eacces)
                else
                  let perms := (mode.toUInt32 &&& statPermMask) &&&
                    ~~~((p.umask.toUInt32) &&& statPermMask)
                  let t1 := t.setMode path perms
                  let t1 := t1.inotifyNotifyChild path inCreate 0
                  ({ t1 with filesystem := t1.filesystem ++ [(path, [])] }, 0)

def ProcessTable.linkatSyscall (t : ProcessTable) (pid olddirfd oldPathPtr
    newdirfd newPathPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := olddirfd
  let _ := newdirfd
  if (flags &&& ~~~linkatSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if oldPathPtr == 0 || newPathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem oldPathPtr,
              readCStringAt p.machine.cpu.mem newPathPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some oldRaw, some newRaw =>
            let oldPath := stripTrailingSlash (resolvePathWithCwd p.cwd oldRaw)
            let newPath := stripTrailingSlash (resolvePathWithCwd p.cwd newRaw)
            if oldPath == "" || newPath == "" then (t, errnoValue enoent)
            else if t.directories.contains oldPath || t.isSymlinkPath oldPath then
              (t, errnoValue eperm)
            else
              match t.fsFind? oldPath with
              | none => (t, errnoValue enoent)
              | some content =>
                  if t.pathExists newPath then (t, errnoValue eexist)
                  else if !t.parentDirExists newPath then (t, errnoValue enoent)
                  else
                    let parent := pathParent newPath
                    if !t.permAllowsAt p parent true (permWrite ||| permExec) then
                      (t, errnoValue eacces)
                    else
                      let mode := t.modeOf oldPath false
                      let (ou, og) := t.ownerOf oldPath
                      let atVal := fileTimeGet t.atimes oldPath
                      let mtVal := fileTimeGet t.mtimes oldPath
                      let t1 := t.fsSet newPath content
                      let t1 := t1.setMode newPath mode
                      let t1 := t1.setOwner newPath ou og
                      let t1 := { t1 with
                        atimes := fileTimeSet t1.atimes newPath atVal,
                        mtimes := fileTimeSet t1.mtimes newPath mtVal }
                      let t1 := t1.inotifyNotifyChild newPath inCreate 0
                      (t1, 0)

def ProcessTable.utimensatSyscall (t : ProcessTable) (pid dirfd pathPtr timesPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  if (flags &&& ~~~utimensatSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if pathPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if !t.pathExists path then (t, errnoValue enoent)
            else
              let oldAt := fileTimeGet t.atimes path
              let oldMt := fileTimeGet t.mtimes path
              let newTimes : Option (UInt64 × UInt64) :=
                if timesPtr == 0 then some (t.virtualNs, t.virtualNs)
                else
                  let mem := p.machine.cpu.mem
                  let aSec := mem.read64 timesPtr
                  let aNsec := mem.read64 (timesPtr + 8)
                  let mSec := mem.read64 (timesPtr + 16)
                  let mNsec := mem.read64 (timesPtr + 24)
                  let aVal : Option (Option UInt64) :=
                    if aNsec == utimeOmit then some none
                    else if aNsec == utimeNow then some (some t.virtualNs)
                    else
                      match timespecToNs aSec aNsec with
                      | some ns => some (some ns)
                      | none => none
                  let mVal : Option (Option UInt64) :=
                    if mNsec == utimeOmit then some none
                    else if mNsec == utimeNow then some (some t.virtualNs)
                    else
                      match timespecToNs mSec mNsec with
                      | some ns => some (some ns)
                      | none => none
                  match aVal, mVal with
                  | some av, some mv =>
                      let atVal := match av with | some v => v | none => oldAt
                      let mtVal := match mv with | some v => v | none => oldMt
                      some (atVal, mtVal)
                  | _, _ => none
              match newTimes with
              | none => (t, errnoValue einval)
              | some (atVal, mtVal) =>
                  ({ t with atimes := fileTimeSet t.atimes path atVal,
                              mtimes := fileTimeSet t.mtimes path mtVal }, 0)

def ProcessTable.acctSyscall (t : ProcessTable) (pid pathPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if pathPtr == 0 then ({ t with acctPath := "" }, 0)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if t.directories.contains path then (t, errnoValue eacces)
            else if (t.fsFind? path).isNone then (t, errnoValue enoent)
            else ({ t with acctPath := path }, 0)

def ProcessTable.remapFilePagesSyscall (t : ProcessTable) (pid addr size prot pgoff flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := pgoff
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _p =>
      if flags != 0 then (t, errnoValue einval)
      else if addr == 0 || (addr &&& 0xFFF) != 0 || size == 0 then
        (t, errnoValue einval)
      else if (prot &&& ~~~(7 : UInt64)) != 0 then (t, errnoValue einval)
      else
        let rounded := (size + 0xFFF) &&& ~~~(0xFFF : UInt64)
        if addr + rounded < addr then (t, errnoValue enomem)
        else (t, 0)

def ProcessTable.migratePagesSyscall (t : ProcessTable) (pid targetPid maxnode
    oldPtr newPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      if caller.euid != 0 then (t, errnoValue eperm)
      else
        let tid := if targetPid == 0 then pid else targetPid
        match t.find? tid with
        | none => (t, errnoValue esrch)
        | some target =>
            if maxnode == 0 || maxnode > mempolicyMaxNode then
              (t, errnoValue einval)
            else if oldPtr == 0 || newPtr == 0 then (t, errnoValue efault)
            else
              let mem := caller.machine.cpu.mem
              let oldMask := mem.read64 oldPtr
              let newMask := mem.read64 newPtr
              let allowed := mempolicyAllowedMask maxnode
              if oldMask == 0 || newMask == 0 ||
                  (oldMask &&& ~~~allowed) != 0 ||
                  (newMask &&& ~~~allowed) != 0 then
                (t, errnoValue einval)
              else
                let target' := { target with
                  migrateOldMask := oldMask, migrateNewMask := newMask,
                  migrateMaxNode := maxnode }
                (t.replaceProcess tid target', 0)

def ProcessTable.aioFind? (t : ProcessTable) (ctxId : UInt64) : Option AioContext :=
  (t.aioContexts.find? (fun e => e.1 == ctxId)).map (·.2)

def ProcessTable.aioSet (t : ProcessTable) (ctxId : UInt64) (ctx : AioContext) :
    ProcessTable :=
  { t with aioContexts := (t.aioContexts.filter (fun e => e.1 != ctxId)) ++ [(ctxId, ctx)] }

def aioOpcodeValid (op : UInt64) : Bool :=
  op == iocbCmdPread || op == iocbCmdPwrite || op == iocbCmdFsync ||
  op == iocbCmdFdsync || op == iocbCmdPoll || op == iocbCmdNoop ||
  op == iocbCmdPreadv || op == iocbCmdPwritev

private def aioUsesBuffer (op : UInt64) : Bool :=
  op == iocbCmdPread || op == iocbCmdPwrite ||
  op == iocbCmdPreadv || op == iocbCmdPwritev

private def aioEventOfIocb (mem : Memory) (ptr : UInt64) : Except UInt64 AioEvent :=
  let opcode := (mem.read32 (ptr + 16)).toUInt64 &&& 0xFFFF
  let flags := (mem.read32 (ptr + 56)).toUInt64
  if !aioOpcodeValid opcode then .error einval
  else if (flags &&& ~~~iocbSupportedFlagsMask) != 0 then .error einval
  else
    let buf := mem.read64 (ptr + 24)
    let nbytes := mem.read64 (ptr + 32)
    if aioUsesBuffer opcode && nbytes != 0 && buf == 0 then .error efault
    else
      let res := if aioUsesBuffer opcode then nbytes else 0
      .ok { data := mem.read64 ptr, obj := ptr, res := res, res2 := 0 }

private def aioBuildEvents (mem : Memory) (iocbpp : UInt64) :
    Nat → Nat → Nat → Except UInt64 (List AioEvent)
  | 0, _, _ => .ok []
  | fuel + 1, nr, i =>
      if i >= nr then .ok []
      else
        let ptr := mem.read64 (iocbpp + UInt64.ofNat (i * 8))
        if ptr == 0 then .error efault
        else
          match aioEventOfIocb mem ptr with
          | .error e => .error e
          | .ok ev =>
              match aioBuildEvents mem iocbpp fuel nr (i + 1) with
              | .error e => .error e
              | .ok rest => .ok (ev :: rest)

private def aioCancelFind (events : List AioEvent) (obj : UInt64) :
    Option (AioEvent × List AioEvent) :=
  match events with
  | [] => none
  | e :: rest =>
      if e.obj == obj then some (e, rest)
      else
        match aioCancelFind rest obj with
        | some (ev, rest') => some (ev, e :: rest')
        | none => none

private def aioWriteEvents (mem : Memory) (base : UInt64) (idx : Nat) :
    List AioEvent → Memory
  | [] => mem
  | e :: rest =>
      let off := base + UInt64.ofNat (idx * 32)
      let m := mem.write64 off e.data
      let m := m.write64 (off + 8) e.obj
      let m := m.write64 (off + 16) e.res
      let m := m.write64 (off + 24) e.res2
      aioWriteEvents m base (idx + 1) rest

def ProcessTable.ioSetupSyscall (t : ProcessTable) (pid nrEvents ctxPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if ctxPtr == 0 then (t, errnoValue efault)
      else if nrEvents == 0 || nrEvents > aioMaxEvents then (t, errnoValue einval)
      else
        let mem := p.machine.cpu.mem
        if mem.read64 ctxPtr != 0 then (t, errnoValue einval)
        else
          let id := t.nextAioId
          let mem' := mem.write64 ctxPtr id
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem' } } }
          let t1 := t.replaceProcess pid p'
          ({ t1 with
            aioContexts := t1.aioContexts ++ [(id, { maxEvents := nrEvents, events := [] })],
            nextAioId := id + 1 }, 0)

def ProcessTable.ioDestroySyscall (t : ProcessTable) (ctxId : UInt64) :
    ProcessTable × UInt64 :=
  match t.aioFind? ctxId with
  | none => (t, errnoValue einval)
  | some _ =>
      ({ t with aioContexts := t.aioContexts.filter (fun e => e.1 != ctxId) }, 0)

def ProcessTable.ioSubmitSyscall (t : ProcessTable) (pid ctxId nr iocbpp : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.aioFind? ctxId with
      | none => (t, errnoValue einval)
      | some ctx =>
          if nr == 0 then (t, 0)
          else if iocbpp == 0 then (t, errnoValue efault)
          else if nr > aioMaxEvents then (t, errnoValue einval)
          else
            match aioBuildEvents p.machine.cpu.mem iocbpp nr.toNat nr.toNat 0 with
            | .error e => (t, errnoValue e)
            | .ok evs =>
                let ctx' := { ctx with events := ctx.events ++ evs }
                (t.aioSet ctxId ctx', nr)

def ProcessTable.ioCancelSyscall (t : ProcessTable) (pid ctxId iocbPtr resultPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if iocbPtr == 0 || resultPtr == 0 then (t, errnoValue efault)
      else
        match t.aioFind? ctxId with
        | none => (t, errnoValue einval)
        | some ctx =>
            match aioCancelFind ctx.events iocbPtr with
            | none => (t, errnoValue eagain)
            | some (ev, rest) =>
                let mem := p.machine.cpu.mem
                let mem := mem.write64 resultPtr ev.data
                let mem := mem.write64 (resultPtr + 8) ev.obj
                let mem := mem.write64 (resultPtr + 16) ev.res
                let mem := mem.write64 (resultPtr + 24) ev.res2
                let p' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let t1 := t.replaceProcess pid p'
                (t1.aioSet ctxId { ctx with events := rest }, 0)

def ProcessTable.ioGeteventsSyscall (t : ProcessTable) (pid ctxId minNr nr
    eventsPtr timeoutPtr sigPtr : UInt64) :
    ProcessTable × UInt64 :=
  let _ := sigPtr
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.aioFind? ctxId with
      | none => (t, errnoValue einval)
      | some ctx =>
          if minNr > nr then (t, errnoValue einval)
          else if nr == 0 then (t, 0)
          else if eventsPtr == 0 then (t, errnoValue efault)
          else if timeoutPtr != 0 &&
              (match timespecToNs (p.machine.cpu.mem.read64 timeoutPtr)
                  (p.machine.cpu.mem.read64 (timeoutPtr + 8)) with
               | some _ => false
               | none => true) then (t, errnoValue einval)
          else
            let count := min nr.toNat ctx.events.length
            let taken := ctx.events.take count
            let rest := ctx.events.drop count
            let mem := aioWriteEvents p.machine.cpu.mem eventsPtr 0 taken
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem } } }
            let t1 := t.replaceProcess pid p'
            (t1.aioSet ctxId { ctx with events := rest }, UInt64.ofNat count)

def adjModeSupported (modes : UInt64) : Bool :=
  if modes == adjOffsetSingleshot || modes == adjOffsetSsRead then true
  else if (modes &&& ~~~adjBasicModesMask) != 0 then false
  else true

def ProcessTable.mountLegacySyscall (t : ProcessTable) (pid sourcePtr targetPtr
    fstypePtr flags dataPtr : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~mountLegacySupportedFlagsMask) != 0 then
    (t, errnoValue einval)
  else if sourcePtr == 0 || targetPtr == 0 || fstypePtr == 0 then
    (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        match readCStringAt mem sourcePtr, readCStringAt mem targetPtr,
              readCStringAt mem fstypePtr, readCStringAt mem dataPtr with
        | none, _, _, _ => (t, errnoValue efault)
        | _, none, _, _ => (t, errnoValue efault)
        | _, _, none, _ => (t, errnoValue efault)
        | _, _, _, none => (t, errnoValue efault)
        | some source, some targetRaw, some fsType, some _data =>
            let target := stripTrailingSlash (resolvePathWithCwd p.cwd targetRaw)
            if target == "" then (t, errnoValue enoent)
            else if !t.isDirPath target then
              if t.pathExists target then (t, errnoValue enotdir)
              else (t, errnoValue enoent)
            else if fsType == "" then (t, errnoValue einval)
            else if (flags &&& mountRemountFlag) != 0 then
              match t.mountFindAttached? target with
              | none => (t, errnoValue einval)
              | some (mid, m) =>
                  let m' := { m with mountAttr := flags }
                  (t.mountSet mid m', 0)
            else
              let m : MountState := {
                sourcePath := source, fsType := fsType, mountAttr := flags,
                attached := true, attachedPath := target }
              ({ t with mounts := t.mounts ++ [(t.nextMountId, m)],
                             nextMountId := t.nextMountId + 1 }, 0)

def ProcessTable.umount2Syscall (t : ProcessTable) (pid targetPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if (flags &&& ~~~umount2SupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if targetPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem targetPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let target := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if target == "" then (t, errnoValue enoent)
            else
              match t.mountFindAttached? target with
              | none => (t, errnoValue einval)
              | some (mid, _) =>
                  ({ t with mounts := t.mounts.filter (fun e => e.1 != mid) }, 0)

def ProcessTable.lookupDcookieSyscall (t : ProcessTable) (pid buffer len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if buffer == 0 then (t, errnoValue efault)
      else if len == 0 then (t, errnoValue erange)
      else (t, errnoValue einval)

def ProcessTable.restartSyscall (t : ProcessTable) (pid : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ => (t, errnoValue eintr)

def ProcessTable.kcmpSyscall (t : ProcessTable) (pid pid1 pid2 typ idx1 idx2 : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid, t.find? pid1, t.find? pid2 with
  | none, _, _ => (t, errnoValue esrch)
  | _, none, _ => (t, errnoValue esrch)
  | _, _, none => (t, errnoValue esrch)
  | some caller, some p1, some p2 =>
      if typ > kcmpEpollTfd then (t, errnoValue einval)
      else if typ == kcmpEpollTfd then (t, errnoValue eopnotsupp)
      else if caller.euid != 0 && (p1.uid != caller.uid || p2.uid != caller.uid) then
        (t, errnoValue eperm)
      else if typ == kcmpFile then
        match p1.fds.lookup idx1, p2.fds.lookup idx2 with
        | none, _ => (t, errnoValue ebadf)
        | _, none => (t, errnoValue ebadf)
        | some e1, some e2 =>
            (t, if e1.kind == e2.kind then 0 else 3)
      else if typ == kcmpVm then
        (t, if p1.pid == p2.pid || (p1.vmId != 0 && p1.vmId == p2.vmId)
          then 0 else 3)
      else if typ == kcmpFiles then
        (t, if p1.pid == p2.pid || p1.fds == p2.fds then 0 else 3)
      else if typ == kcmpFs then
        (t, if p1.pid == p2.pid || (p1.cwd == p2.cwd && p1.umask == p2.umask)
          then 0 else 3)
      else (t, if p1.pid == p2.pid then 0 else 3)

def ProcessTable.clockAdjtimeSyscall (t : ProcessTable) (pid clockId buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if !clockIdSupported clockId then (t, errnoValue einval)
      else if buf == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        let modes := (mem.read32 buf).toUInt64
        if !adjModeSupported modes then (t, errnoValue einval)
        else if (modes &&& adjMicro) != 0 && (modes &&& adjNano) != 0 then
          (t, errnoValue einval)
        else if modes != 0 && modes != adjOffsetSsRead && p.euid != 0 then
          (t, errnoValue eperm)
        else
          let offset := mem.read64 (buf + 8)
          let status := (mem.read32 (buf + 40)).toUInt64
          let offset' :=
            if modes == adjOffsetSingleshot || (modes &&& adjOffset) != 0 then offset
            else t.timexOffset
          let status' :=
            if (modes &&& adjStatus) != 0 then status else t.timexStatus
          let now := clockNowNsWith t.realtimeBaseNs clockRealtime t.virtualNs
          let mem := mem.write64 (buf + 8) offset'
          let mem := mem.write32 (buf + 40) status'.toUInt32
          let mem := mem.write64 (buf + 72) (now / nanosPerSec)
          let mem := mem.write64 (buf + 80) ((now % nanosPerSec) / 1000)
          let p' := { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := mem } } }
          let t1 := { t with timexModes := modes, timexOffset := offset',
                              timexStatus := status' }
          (t1.replaceProcess pid p', 0)

private def readUserBytesAt (mem : Memory) (addr : UInt64) (len : UInt64) : List UInt8 :=
  (List.range (min len keyMaxPayload).toNat).map
    (fun i => mem.read8 (addr + UInt64.ofNat i))

def ProcessTable.addKeySyscall (t : ProcessTable) (pid typePtr descPtr payloadPtr plen
    keyring : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if typePtr == 0 || descPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem typePtr,
              readCStringAt p.machine.cpu.mem descPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some keyType, some descStr =>
            if keyType == "" || descStr == "" then (t, errnoValue einval)
            else if plen > keyMaxPayload then (t, errnoValue einval)
            else if plen != 0 && payloadPtr == 0 then (t, errnoValue efault)
            else
              let payload := readUserBytesAt p.machine.cpu.mem payloadPtr plen
              match t.keys.find? (fun k =>
                  k.keyType == keyType && k.description == descStr && k.keyring == keyring) with
              | some k =>
                  if k.revoked then (t, errnoValue ekeyrevoked)
                  else
                    let k' := { k with payload := payload }
                    let keys' := t.keys.map (fun e => if e.id == k.id then k' else e)
                    ({ t with keys := keys' }, k.id)
              | none =>
                  let id := t.nextKeyId
                  let k : KeyRecord := {
                    id := id
                    keyType := keyType
                    description := descStr
                    payload := payload
                    keyring := keyring
                    revoked := false }
                  ({ t with keys := t.keys ++ [k], nextKeyId := id + 1 }, id)

def ProcessTable.requestKeySyscall (t : ProcessTable) (pid typePtr descPtr calloutPtr
    destKeyring : UInt64) :
    ProcessTable × UInt64 :=
  let _ := destKeyring
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if typePtr == 0 || descPtr == 0 then (t, errnoValue efault)
      else if calloutPtr != 0 && (readCStringAt p.machine.cpu.mem calloutPtr).isNone then
        (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem typePtr,
              readCStringAt p.machine.cpu.mem descPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some keyType, some descStr =>
            if keyType == "" || descStr == "" then (t, errnoValue einval)
            else
              match t.keys.find? (fun k =>
                  k.keyType == keyType && k.description == descStr && !k.revoked) with
              | some k => (t, k.id)
              | none => (t, errnoValue enokey)

def ProcessTable.keyctlSyscall (t : ProcessTable) (pid op arg2 arg3 arg4 arg5 : UInt64) :
    ProcessTable × UInt64 :=
  let _ := arg5
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if op == keyctlUpdate then
        match t.keys.find? (fun k => k.id == arg2) with
        | none => (t, errnoValue enokey)
        | some k =>
            if k.revoked then (t, errnoValue ekeyrevoked)
            else if arg4 > keyMaxPayload then (t, errnoValue einval)
            else if arg4 != 0 && arg3 == 0 then (t, errnoValue efault)
            else
              let payload := readUserBytesAt p.machine.cpu.mem arg3 arg4
              let k' := { k with payload := payload }
              ({ t with keys := t.keys.map (fun e => if e.id == k.id then k' else e) }, 0)
      else if op == keyctlRevoke then
        match t.keys.find? (fun k => k.id == arg2) with
        | none => (t, errnoValue enokey)
        | some k =>
            let k' := { k with revoked := true }
            ({ t with keys := t.keys.map (fun e => if e.id == k.id then k' else e) }, 0)
      else if op == keyctlRead then
        match t.keys.find? (fun k => k.id == arg2) with
        | none => (t, errnoValue enokey)
        | some k =>
            if k.revoked then (t, errnoValue ekeyrevoked)
            else
              let plen := UInt64.ofNat k.payload.length
              if arg3 == 0 then (t, plen)
              else if arg4 < plen then (t, errnoValue erange)
              else
                let mem := fdWriteBytesAt p.machine.cpu.mem arg3 k.payload
                let p' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                (t.replaceProcess pid p', plen)
      else if op == keyctlLink then
        match t.keys.find? (fun k => k.id == arg2) with
        | none => (t, errnoValue enokey)
        | some k =>
            let k' := { k with keyring := arg3 }
            ({ t with keys := t.keys.map (fun e => if e.id == k.id then k' else e) }, 0)
      else if op == keyctlUnlink then
        match t.keys.find? (fun k => k.id == arg2) with
        | none => (t, errnoValue enokey)
        | some k =>
            if k.keyring != arg3 then (t, errnoValue enokey)
            else
              let k' := { k with keyring := 0 }
              ({ t with keys := t.keys.map (fun e => if e.id == k.id then k' else e) }, 0)
      else if op == keyctlClear then
        if (t.keys.find? (fun k => k.keyring == arg2)).isNone then
          (t, errnoValue enokey)
        else ({ t with keys := t.keys.filter (fun k => k.keyring != arg2) }, 0)
      else (t, errnoValue eopnotsupp)

def ProcessTable.nameToHandleAtSyscall (t : ProcessTable) (pid dirfd pathPtr handlePtr
    mountPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := dirfd
  if (flags &&& ~~~nameToHandleSupportedFlagsMask) != 0 then (t, errnoValue einval)
  else if pathPtr == 0 || handlePtr == 0 || mountPtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            let path := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
            if path == "" then (t, errnoValue enoent)
            else if !t.pathExists path then (t, errnoValue enoent)
            else
              let mem := p.machine.cpu.mem
              let cap := (mem.read32 handlePtr).toUInt64
              if cap > maxHandleSz then (t, errnoValue einval)
              else
                let mem1 := mem.write32 mountPtr (1 : UInt32)
                if cap < fileHandleRequiredSize then
                  let mem2 := mem1.write32 handlePtr fileHandleRequiredSize.toUInt32
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem2 } } }
                  (t.replaceProcess pid p', errnoValue eoverflow)
                else
                  let existing := t.handles.find? (fun e => e.2 == path)
                  let (id, t1) :=
                    match existing with
                    | some (hid, _) => (hid, t)
                    | none =>
                        (t.nextHandleId,
                         { t with handles := t.handles ++ [(t.nextHandleId, path)],
                                  nextHandleId := t.nextHandleId + 1 })
                  let mem2 := mem1.write32 handlePtr fileHandleRequiredSize.toUInt32
                  let mem3 := mem2.write32 (handlePtr + 4) fileHandleType.toUInt32
                  let mem4 := mem3.write64 (handlePtr + 8) id
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem4 } } }
                  (t1.replaceProcess pid p', 0)

def ProcessTable.openByHandleAtSyscall (t : ProcessTable) (pid mountFd handlePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  if handlePtr == 0 then (t, errnoValue efault)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let mem := p.machine.cpu.mem
        let bytes := (mem.read32 handlePtr).toUInt64
        let htype := (mem.read32 (handlePtr + 4)).toUInt64
        let hid := mem.read64 (handlePtr + 8)
        if bytes < fileHandleRequiredSize || htype != fileHandleType then
          (t, errnoValue einval)
        else if !openatFlagsValid flags then (t, errnoValue einval)
        else if mountFd != atFdcwd && (p.fds.lookup mountFd).isNone then
          (t, errnoValue ebadf)
        else
          match t.handles.find? (fun e => e.1 == hid) with
          | none => (t, errnoValue estale)
          | some (_, path) =>
              let resolved := resolvePathFollow p.cwd t.symlinks path
              t.openResolvedSyscall pid p resolved flags 0

def ProcessTable.chrootSyscall (t : ProcessTable) (pid pathPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if pathPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem pathPtr with
        | none => (t, errnoValue efault)
        | some raw =>
            if raw == "" then (t, errnoValue enoent)
            else
              let resolved := stripTrailingSlash (resolvePathWithCwd p.cwd raw)
              if resolved == "" then (t, errnoValue enoent)
              else if t.isDirPath resolved then
                (t.replaceProcess pid { p with chrootPath := resolved }, 0)
              else if t.pathExists resolved then (t, errnoValue enotdir)
              else (t, errnoValue enoent)

def ProcessTable.pivotRootSyscall (t : ProcessTable) (pid newRootPtr putOldPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if newRootPtr == 0 || putOldPtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem newRootPtr,
              readCStringAt p.machine.cpu.mem putOldPtr with
        | none, _ => (t, errnoValue efault)
        | _, none => (t, errnoValue efault)
        | some newRaw, some oldRaw =>
            if newRaw == "" || oldRaw == "" then (t, errnoValue enoent)
            else
              let newPath := stripTrailingSlash (resolvePathWithCwd p.cwd newRaw)
              let oldPath := stripTrailingSlash (resolvePathWithCwd p.cwd oldRaw)
              if newPath == "" || oldPath == "" then (t, errnoValue enoent)
              else if newPath == oldPath then (t, errnoValue einval)
              else if !t.isDirPath newPath then
                if t.pathExists newPath then (t, errnoValue enotdir)
                else (t, errnoValue enoent)
              else if !t.isDirPath oldPath then
                if t.pathExists oldPath then (t, errnoValue enotdir)
                else (t, errnoValue enoent)
              else (t.replaceProcess pid { p with chrootPath := newPath }, 0)

def ProcessTable.setnsSyscall (t : ProcessTable) (pid fd flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if flags != 0 && (flags &&& ~~~unshareSupportedNsMask) != 0 then
        (t, errnoValue einval)
      else if flags != 0 && (flags &&& (flags - 1)) != 0 then
        (t, errnoValue einval)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some _ =>
            (t.replaceProcess pid { p with nsMask := p.nsMask ||| flags }, 0)

def ProcessTable.ptraceSyscall (t : ProcessTable) (pid req targetPid addr data : UInt64) :
    ProcessTable × UInt64 :=
  if !ptraceRequestValid req then (t, errnoValue eio)
  else if req == ptraceTraceme then
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some p =>
        let tracer := if p.parentPid == 0 then p.pid else p.parentPid
        (t.replaceProcess pid { p with ptraceTracer := tracer }, 0)
  else
    match t.find? pid with
    | none => (t, errnoValue esrch)
    | some caller =>
        if targetPid == 0 then (t, errnoValue esrch)
        else
          match t.find? targetPid with
          | none => (t, errnoValue esrch)
          | some target =>
              if caller.euid != 0 && caller.euid != target.euid &&
                  target.ptraceTracer != pid then
                (t, errnoValue eperm)
              else if req == ptraceAttach || req == ptraceSeize then
                if targetPid == pid then (t, errnoValue eperm)
                else
                  (t.replaceProcess targetPid
                    { target with ptraceTracer := pid }, 0)
              else if req == ptraceDetach then
                if target.ptraceTracer != pid then (t, errnoValue esrch)
                else
                  (t.replaceProcess targetPid
                    { target with ptraceTracer := 0 }, 0)
              else if req == ptraceCont || req == ptraceKill then
                if target.ptraceTracer != pid then (t, errnoValue esrch)
                else if req == ptraceKill then
                  (t.replaceProcess targetPid
                    { target with ptraceTracer := 0 }, 0)
                else (t, 0)
              else if req == ptracePeekText || req == ptracePeekData then
                if target.ptraceTracer != pid then (t, errnoValue esrch)
                else if (addr &&& 7) != 0 then (t, errnoValue eio)
                else (t, target.machine.cpu.mem.read64 addr)
              else
                if target.ptraceTracer != pid then (t, errnoValue esrch)
                else if (addr &&& 7) != 0 then (t, errnoValue eio)
                else
                  let mem := target.machine.cpu.mem.write64 addr data
                  let target' := { target with machine := { target.machine with
                    cpu := { target.machine.cpu with mem := mem } } }
                  (t.replaceProcess targetPid target', 0)

def ProcessTable.syslogSyscall (t : ProcessTable) (pid action buf len : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if !syslogActionValid action then (t, errnoValue einval)
      else if action == syslogActionClose || action == syslogActionOpen then (t, 0)
      else if action == syslogActionConsoleOff then
        ({ t with consoleLevel := 0 }, 0)
      else if action == syslogActionConsoleOn then
        ({ t with consoleLevel := 7 }, 0)
      else if action == syslogActionConsoleLevel then
        if len < 1 || len > 8 then (t, errnoValue einval)
        else ({ t with consoleLevel := len }, 0)
      else if action == syslogActionClear then
        ({ t with syslogData := [] }, 0)
      else if action == syslogActionSizeUnread then
        (t, UInt64.ofNat t.syslogData.length)
      else if action == syslogActionSizeBuffer then
        (t, syslogBufferCapacity)
      else if buf == 0 && len > 0 then (t, errnoValue efault)
      else
        let n := min len (UInt64.ofNat t.syslogData.length)
        let chunk := t.syslogData.take n.toNat
        let mem := fdWriteBytesAt p.machine.cpu.mem buf chunk
        let p' := { p with machine := { p.machine with
          cpu := { p.machine.cpu with mem := mem } } }
        let t1 := t.replaceProcess pid p'
        let data' :=
          if action == syslogActionReadAll then t.syslogData
          else if action == syslogActionReadClear then []
          else t.syslogData.drop n.toNat
        ({ t1 with syslogData := data' }, n)

def ProcessTable.quotactlSyscall (t : ProcessTable) (pid cmd specialPtr id addr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if specialPtr == 0 then (t, errnoValue efault)
      else if !quotaCmdValid cmd then (t, errnoValue einval)
      else
        let base := cmd >>> quotaCmdShift
        let mem := p.machine.cpu.mem
        if base == quotaSync then (t, 0)
        else if base == quotaOn then ({ t with quotaEnabled := true, quotaId := id }, 0)
        else if base == quotaOff then ({ t with quotaEnabled := false }, 0)
        else if base == quotaGetInfo || base == quotaSetInfo then
          if addr == 0 then (t, errnoValue efault) else (t, 0)
        else if base == quotaSetQuota then
          if addr == 0 then (t, errnoValue efault)
          else ({ t with quotaId := mem.read64 addr }, 0)
        else
          if addr == 0 then (t, errnoValue efault)
          else
            let mem1 := (mem.write64 addr t.quotaId).write64 (addr + 8)
              (if t.quotaEnabled then 1 else 0)
            let p' := { p with machine := { p.machine with
              cpu := { p.machine.cpu with mem := mem1 } } }
            (t.replaceProcess pid p', 0)

def ProcessTable.kexecLoadSyscall (t : ProcessTable) (pid entry nrSegments segments
    flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if (flags &&& ~~~(kexecLoadFlagsMask ||| kexecArchMask)) != 0 then
        (t, errnoValue einval)
      else
        let arch := flags &&& kexecArchMask
        if arch != 0 && arch != kexecArchAarch64 then (t, errnoValue einval)
        else if nrSegments == 0 || nrSegments > kexecMaxSegments then
          (t, errnoValue einval)
        else if segments == 0 then (t, errnoValue efault)
        else if entry == 0 then (t, errnoValue einval)
        else ({ t with kexecLoaded := true }, 0)

def ProcessTable.kexecFileLoadSyscall (t : ProcessTable) (pid kernelFd initrdFd
    cmdlineLen cmdlinePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if (flags &&& ~~~kexecFileSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else if kernelFd >= 0x8000000000000000 then (t, errnoValue ebadf)
      else
        match p.fds.lookup kernelFd with
        | none => (t, errnoValue ebadf)
        | some _ =>
            let initrdOk := initrdFd == 0xFFFFFFFFFFFFFFFF ||
              (p.fds.lookup initrdFd).isSome
            if !initrdOk then (t, errnoValue ebadf)
            else if cmdlineLen != 0 && cmdlinePtr == 0 then (t, errnoValue efault)
            else ({ t with kexecFileLoaded := true }, 0)

def ProcessTable.initModuleSyscall (t : ProcessTable) (pid imagePtr len paramPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if imagePtr == 0 then (t, errnoValue efault)
      else if len == 0 then (t, errnoValue einval)
      else if paramPtr != 0 &&
          (readCStringAt p.machine.cpu.mem paramPtr).isNone then
        (t, errnoValue efault)
      else
        let name := "module" ++ toString t.nextModuleId
        ({ t with modules := t.modules ++ [(name, 0)],
                  nextModuleId := t.nextModuleId + 1 }, 0)

def ProcessTable.finitModuleSyscall (t : ProcessTable) (pid fd paramPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if (flags &&& ~~~moduleInitSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else if paramPtr != 0 &&
          (readCStringAt p.machine.cpu.mem paramPtr).isNone then
        (t, errnoValue efault)
      else
        match p.fds.lookup fd with
        | none => (t, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .file fileId =>
                match t.openFiles.lookup fileId with
                | none => (t, errnoValue ebadf)
                | some desc =>
                    if desc.path == "" then (t, errnoValue enoent)
                    else if (t.modules.any (fun e => e.1 == desc.path)) then
                      (t, errnoValue eexist)
                    else ({ t with modules := t.modules ++ [(desc.path, flags)] }, 0)
            | _ => (t, errnoValue ebadf)

def ProcessTable.deleteModuleSyscall (t : ProcessTable) (pid namePtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if p.euid != 0 then (t, errnoValue eperm)
      else if (flags &&& ~~~deleteModuleSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else if namePtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem namePtr with
        | none => (t, errnoValue efault)
        | some name =>
            if name == "" then (t, errnoValue einval)
            else if !(t.modules.any (fun e => e.1 == name)) then
              (t, errnoValue enoent)
            else
              ({ t with modules := t.modules.filter (fun e => e.1 != name) }, 0)

def ProcessTable.movePagesSyscall (t : ProcessTable) (pid targetPid count pagesPtr
    nodesPtr statusPtr flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some caller =>
      if (flags &&& ~~~movePagesSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else
        let tid := if targetPid == 0 then pid else targetPid
        match t.find? tid with
        | none => (t, errnoValue esrch)
        | some target =>
            if caller.euid != 0 && caller.euid != target.euid then
              (t, errnoValue eperm)
            else if count > movePagesMaxCount then (t, errnoValue einval)
            else if count == 0 then (t, 0)
            else if pagesPtr == 0 || statusPtr == 0 then (t, errnoValue efault)
            else
              let mem := caller.machine.cpu.mem
              let result := (List.range count.toNat).foldl (fun acc i =>
                match acc with
                | none => none
                | some mem' =>
                    if nodesPtr != 0 &&
                        (mem.read32 (nodesPtr + UInt64.ofNat (i * 4))).toUInt64 >=
                          movePagesMaxNode then
                      none
                    else some (mem'.write32 (statusPtr + UInt64.ofNat (i * 4)) 0))
                (some mem)
              match result with
              | none => (t, errnoValue einval)
              | some mem' =>
                  let caller' := { caller with machine := { caller.machine with
                    cpu := { caller.machine.cpu with mem := mem' } } }
                  (t.replaceProcess pid caller', 0)

private def listSetAt (l : List UInt64) (i : Nat) (v : UInt64) : List UInt64 :=
  match l, i with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, k + 1 => x :: listSetAt xs k v

private def listGet? (l : List UInt64) (i : Nat) : Option UInt64 :=
  match l, i with
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet? xs k

private def listTakeFirst (pred : UInt64 × List UInt8 → Bool) :
    List (UInt64 × List UInt8) → Option ((UInt64 × List UInt8) × List (UInt64 × List UInt8))
  | [] => none
  | x :: xs =>
      if pred x then some (x, xs)
      else
        match listTakeFirst pred xs with
        | none => none
        | some (y, ys) => some (y, x :: ys)

private def msgPayloadBytes (qs : MsgQueue) : Nat :=
  (qs.messages.map (fun m => m.2.length)).sum

private def writeU32Values : Memory → UInt64 → List UInt64 → Memory
  | mem, _, [] => mem
  | mem, base, v :: vs =>
      writeU32Values (mem.write32 base v.toUInt32) (base + 4) vs

def ProcessTable.msgGetSyscall (t : ProcessTable) (pid key flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if (flags &&& ~~~ipcGetFlagsMask) != 0 then (t, errnoValue einval)
      else
        let existing := if key == 0 then none else
          t.msgQueues.find? (fun q => q.key == key)
        match existing with
        | some q =>
            if (flags &&& ipcCreat) != 0 && (flags &&& ipcExcl) != 0 then
              (t, errnoValue eexist)
            else (t, q.id)
        | none =>
            if key != 0 && (flags &&& ipcCreat) == 0 then
              (t, errnoValue enoent)
            else
              let id := t.nextMsgId
              let q : MsgQueue := {
                id := id
                key := key
                mode := flags &&& ipcModeMask
                qbytes := msgQueueBytes
                messages := [] }
              ({ t with msgQueues := t.msgQueues ++ [q], nextMsgId := id + 1 }, id)

def ProcessTable.msgctlSyscall (t : ProcessTable) (pid msqid cmd buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.msgQueues.find? (fun q => q.id == msqid) with
      | none => (t, errnoValue einval)
      | some q =>
          if cmd == ipcRmid then
            ({ t with msgQueues := t.msgQueues.filter (fun e => e.id != msqid) }, 0)
          else if cmd == ipcStat then
            if buf == 0 then (t, errnoValue efault)
            else
              let mem := p.machine.cpu.mem
              let mem := mem.write64 buf q.key
              let mem := mem.write64 (buf + 8) q.mode
              let mem := mem.write64 (buf + 16) q.qbytes
              let mem := mem.write64 (buf + 24) (UInt64.ofNat q.messages.length)
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
              (t.replaceProcess pid p', 0)
          else if cmd == ipcSet then
            if buf == 0 then (t, errnoValue efault)
            else
              let mode := (p.machine.cpu.mem.read64 buf) &&& ipcModeMask
              let q' := { q with mode := mode }
              ({ t with msgQueues := t.msgQueues.map (fun e =>
                  if e.id == msqid then q' else e) }, 0)
          else (t, errnoValue einval)

def ProcessTable.msgsndSyscall (t : ProcessTable) (pid msqid msgp msgsz flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.msgQueues.find? (fun q => q.id == msqid) with
      | none => (t, errnoValue einval)
      | some q =>
          if msgp == 0 then (t, errnoValue efault)
          else if msgsz > msgMaxBytes then (t, errnoValue einval)
          else if (flags &&& ~~~ipcNowait) != 0 then (t, errnoValue einval)
          else
            let mem := p.machine.cpu.mem
            let mtype := mem.read64 msgp
            if mtype == 0 then (t, errnoValue einval)
            else if msgPayloadBytes q + msgsz.toNat > q.qbytes.toNat then
              (t, errnoValue eagain)
            else
              let payload := fdReadBytesAt mem (msgp + 8) msgsz.toNat
              let q' := { q with messages := q.messages ++ [(mtype, payload)] }
              ({ t with msgQueues := t.msgQueues.map (fun e =>
                  if e.id == msqid then q' else e) }, 0)

def ProcessTable.msgrcvSyscall (t : ProcessTable) (pid msqid msgp msgsz msgtyp flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.msgQueues.find? (fun q => q.id == msqid) with
      | none => (t, errnoValue einval)
      | some q =>
          if msgp == 0 then (t, errnoValue efault)
          else if (flags &&& ~~~(ipcNowait ||| msgNoerror ||| msgExcept)) != 0 then
            (t, errnoValue einval)
          else
            let pred := fun (m : UInt64 × List UInt8) =>
              if msgtyp == 0 then true
              else if msgtyp >= 0x8000000000000000 then
                let mag := 0 - msgtyp
                m.1 <= mag
              else m.1 == msgtyp
            match listTakeFirst pred q.messages with
            | none => (t, errnoValue eagain)
            | some ((mtype, payload), rest) =>
                if msgsz.toNat < payload.length && (flags &&& msgNoerror) == 0 then
                  (t, errnoValue e2big)
                else
                  let takeLen := min msgsz.toNat payload.length
                  let chunk := payload.take takeLen
                  let mem := p.machine.cpu.mem
                  let mem := mem.write64 msgp mtype
                  let mem := fdWriteBytesAt mem (msgp + 8) chunk
                  let p' := { p with machine := { p.machine with
                    cpu := { p.machine.cpu with mem := mem } } }
                  let q' := { q with messages := rest }
                  let t1 := t.replaceProcess pid p'
                  ({ t1 with msgQueues := t1.msgQueues.map (fun e =>
                      if e.id == msqid then q' else e) }, UInt64.ofNat takeLen)

def ProcessTable.semGetSyscall (t : ProcessTable) (pid key nsems flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if (flags &&& ~~~ipcGetFlagsMask) != 0 then (t, errnoValue einval)
      else
        let existing := if key == 0 then none else
          t.semSets.find? (fun s => s.key == key)
        match existing with
        | some s =>
            if (flags &&& ipcCreat) != 0 && (flags &&& ipcExcl) != 0 then
              (t, errnoValue eexist)
            else if nsems > UInt64.ofNat s.values.length then
              (t, errnoValue einval)
            else (t, s.id)
        | none =>
            if key != 0 && (flags &&& ipcCreat) == 0 then
              (t, errnoValue enoent)
            else if nsems == 0 || nsems > semMaxCount then
              (t, errnoValue einval)
            else
              let id := t.nextSemId
              let vals := List.replicate nsems.toNat (0 : UInt64)
              let s : SemSet := {
                id := id
                key := key
                mode := flags &&& ipcModeMask
                values := vals }
              ({ t with semSets := t.semSets ++ [s], nextSemId := id + 1 }, id)

def ProcessTable.semctlSyscall (t : ProcessTable) (pid semid semnum cmd arg : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.semSets.find? (fun s => s.id == semid) with
      | none => (t, errnoValue einval)
      | some s =>
          if cmd == ipcRmid then
            ({ t with semSets := t.semSets.filter (fun e => e.id != semid) }, 0)
          else if cmd == ipcStat then
            if arg == 0 then (t, errnoValue efault)
            else
              let mem := p.machine.cpu.mem
              let mem := mem.write64 arg s.key
              let mem := mem.write64 (arg + 8) s.mode
              let mem := mem.write64 (arg + 16) (UInt64.ofNat s.values.length)
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
              (t.replaceProcess pid p', 0)
          else if cmd == ipcSet then
            if arg == 0 then (t, errnoValue efault)
            else
              let mode := (p.machine.cpu.mem.read64 arg) &&& ipcModeMask
              let s' := { s with mode := mode }
              ({ t with semSets := t.semSets.map (fun e =>
                  if e.id == semid then s' else e) }, 0)
          else if cmd == semGetpid then (t, pid)
          else if cmd == semGetval then
            match listGet? s.values semnum.toNat with
            | some v => (t, v)
            | none => (t, errnoValue einval)
          else if cmd == semSetval then
            if semnum >= UInt64.ofNat s.values.length then (t, errnoValue einval)
            else if arg > semMaxValue then (t, errnoValue erange)
            else
              let vals' := listSetAt s.values semnum.toNat arg
              let s' := { s with values := vals' }
              ({ t with semSets := t.semSets.map (fun e =>
                  if e.id == semid then s' else e) }, 0)
          else if cmd == semGetall then
            if arg == 0 then (t, errnoValue efault)
            else
              let mem := writeU32Values p.machine.cpu.mem arg s.values
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
              (t.replaceProcess pid p', 0)
          else if cmd == semSetall then
            if arg == 0 then (t, errnoValue efault)
            else
              let mem := p.machine.cpu.mem
              let vals := (List.range s.values.length).map (fun i =>
                (mem.read32 (arg + UInt64.ofNat (i * 4))).toUInt64)
              if vals.any (fun v => v > semMaxValue) then (t, errnoValue erange)
              else
                let s' := { s with values := vals }
                ({ t with semSets := t.semSets.map (fun e =>
                    if e.id == semid then s' else e) }, 0)
          else if cmd == semGetncnt || cmd == semGetzcnt then
            if semnum >= UInt64.ofNat s.values.length then (t, errnoValue einval)
            else (t, 0)
          else (t, errnoValue einval)

def ProcessTable.semtimedopSyscall (t : ProcessTable) (pid semid sops nsops : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.semSets.find? (fun s => s.id == semid) with
      | none => (t, errnoValue einval)
      | some s =>
          if nsops == 0 then (t, errnoValue einval)
          else if nsops > semMaxOps then (t, errnoValue e2big)
          else if sops == 0 then (t, errnoValue efault)
          else
            let mem := p.machine.cpu.mem
            let result : Except UInt64 (List UInt64) :=
              (List.range nsops.toNat).foldl (fun acc i =>
                match acc with
                | .error e => .error e
                | .ok vals =>
                    let base := sops + UInt64.ofNat (i * semBufSize.toNat)
                    let snum := (mem.read32 (base + semBufNumOffset)).toUInt64
                    let raw := (mem.read32 (base + semBufOpOffset)).toUInt64
                    match listGet? vals snum.toNat with
                    | none => .error einval
                    | some val =>
                        if raw == 0 then
                          if val == 0 then .ok vals else .error eagain
                        else if raw >= 0x80000000 then
                          let dec := 0x100000000 - raw
                          if val < dec then .error eagain
                          else .ok (listSetAt vals snum.toNat (val - dec))
                        else
                          if val + raw > semMaxValue then .error eagain
                          else .ok (listSetAt vals snum.toNat (val + raw)))
                (.ok s.values)
            match result with
            | .error e => (t, errnoValue e)
            | .ok vals' =>
                let s' := { s with values := vals' }
                ({ t with semSets := t.semSets.map (fun e =>
                    if e.id == semid then s' else e) }, 0)

def ProcessTable.shmGetSyscall (t : ProcessTable) (pid key size flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if (flags &&& ~~~ipcGetFlagsMask) != 0 then (t, errnoValue einval)
      else
        let existing := if key == 0 then none else
          t.shmSegs.find? (fun s => s.key == key)
        match existing with
        | some s =>
            if (flags &&& ipcCreat) != 0 && (flags &&& ipcExcl) != 0 then
              (t, errnoValue eexist)
            else (t, s.id)
        | none =>
            if key != 0 && (flags &&& ipcCreat) == 0 then
              (t, errnoValue enoent)
            else if size == 0 || size > shmMaxSize then
              (t, errnoValue einval)
            else
              let id := t.nextShmId
              let seg : ShmSeg := {
                id := id
                key := key
                size := size
                mode := flags &&& ipcModeMask }
              ({ t with shmSegs := t.shmSegs ++ [seg], nextShmId := id + 1 }, id)

def ProcessTable.shmctlSyscall (t : ProcessTable) (pid shmid cmd buf : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match t.shmSegs.find? (fun s => s.id == shmid) with
      | none => (t, errnoValue einval)
      | some seg =>
          if cmd == ipcRmid then
            ({ t with shmSegs := t.shmSegs.filter (fun e => e.id != shmid),
                       shmAttaches := t.shmAttaches.filter (fun e => e.2.2 != shmid) }, 0)
          else if cmd == ipcStat then
            if buf == 0 then (t, errnoValue efault)
            else
              let mem := p.machine.cpu.mem
              let mem := mem.write64 buf seg.key
              let mem := mem.write64 (buf + 8) seg.size
              let mem := mem.write64 (buf + 16) seg.mode
              let p' := { p with machine := { p.machine with
                cpu := { p.machine.cpu with mem := mem } } }
              (t.replaceProcess pid p', 0)
          else if cmd == ipcSet then
            if buf == 0 then (t, errnoValue efault)
            else
              let mode := (p.machine.cpu.mem.read64 buf) &&& ipcModeMask
              let seg' := { seg with mode := mode }
              ({ t with shmSegs := t.shmSegs.map (fun e =>
                  if e.id == shmid then seg' else e) }, 0)
          else (t, errnoValue einval)

def ProcessTable.shmatSyscall (t : ProcessTable) (pid shmid shmaddr flags : UInt64) :
    ProcessTable × UInt64 :=
  let _ := shmaddr
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      match t.shmSegs.find? (fun s => s.id == shmid) with
      | none => (t, errnoValue einval)
      | some _ =>
          if (flags &&& ~~~shmRdonly) != 0 then (t, errnoValue einval)
          else
            let addr := shmAttachBase + shmid * shmAttachStride
            ({ t with shmAttaches := t.shmAttaches ++ [(pid, addr, shmid)] }, addr)

def ProcessTable.shmdtSyscall (t : ProcessTable) (pid shmaddr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if !(t.shmAttaches.any (fun e => e.1 == pid && e.2.1 == shmaddr)) then
        (t, errnoValue einval)
      else
        let attaches' := t.shmAttaches.filter
          (fun e => !(e.1 == pid && e.2.1 == shmaddr))
        ({ t with shmAttaches := attaches' }, 0)

private def bpfNextLoop (l : List (UInt64 × UInt64)) (prev : UInt64) (seen : Bool) :
    Option UInt64 :=
  match l with
  | [] => none
  | (k, _) :: rest =>
      if seen then some k
      else if k == prev then bpfNextLoop rest prev true
      else bpfNextLoop rest prev false

private def bpfNextKey? (entries : List (UInt64 × UInt64)) (prev : UInt64) : Option UInt64 :=
  if prev == 0 then (entries.head?).map (·.1)
  else bpfNextLoop entries prev false

private def bpfEntryLookup? (entries : List (UInt64 × UInt64)) (key : UInt64) :
    Option UInt64 :=
  (entries.find? (fun e => e.1 == key)).map (·.2)

private def bpfEntrySet (entries : List (UInt64 × UInt64)) (key value : UInt64) :
    List (UInt64 × UInt64) :=
  if entries.any (fun e => e.1 == key) then
    entries.map (fun e => if e.1 == key then (key, value) else e)
  else entries ++ [(key, value)]

def ProcessTable.allocSpecialFd (t : ProcessTable) (pid : UInt64) (kind : FdKind) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.alloc p.fdLimit kind false with
      | some (fd, fds') => (t.replaceProcess pid { p with fds := fds' }, fd)
      | none => (t, errnoValue emfile)

def ProcessTable.mqOpenSyscall (t : ProcessTable) (pid namePtr flags modeAttr attrPtr : UInt64) :
    ProcessTable × UInt64 :=
  let _ := modeAttr
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if namePtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem namePtr with
        | none => (t, errnoValue efault)
        | some name =>
            if name == "" then (t, errnoValue enoent)
            else if (flags &&& ~~~mqOpenSupportedFlagsMask) != 0 then
              (t, errnoValue einval)
            else
              match t.mqQueues.find? (fun q => q.name == name) with
              | some q =>
                  if (flags &&& oCreat) != 0 && (flags &&& oExcl) != 0 then
                    (t, errnoValue eexist)
                  else t.allocSpecialFd pid (.mqueue q.id)
              | none =>
                  if (flags &&& oCreat) == 0 then (t, errnoValue enoent)
                  else
                    let maxmsg := if attrPtr == 0 then mqDefaultMaxmsg
                      else p.machine.cpu.mem.read64 (attrPtr + 8)
                    let msgsize := if attrPtr == 0 then mqDefaultMsgsize
                      else p.machine.cpu.mem.read64 (attrPtr + 16)
                    if maxmsg == 0 || msgsize == 0 || msgsize > mqMaxMsgsize then
                      (t, errnoValue einval)
                    else
                      let id := t.nextMqId
                      let q : MqQueue := {
                        id := id
                        name := name
                        flags := flags
                        maxmsg := maxmsg
                        msgsize := msgsize
                        messages := [] }
                      let t1 := { t with mqQueues := t.mqQueues ++ [q],
                                          nextMqId := id + 1 }
                      t1.allocSpecialFd pid (.mqueue id)

def ProcessTable.mqUnlinkSyscall (t : ProcessTable) (pid namePtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if namePtr == 0 then (t, errnoValue efault)
      else
        match readCStringAt p.machine.cpu.mem namePtr with
        | none => (t, errnoValue efault)
        | some name =>
            if name == "" then (t, errnoValue enoent)
            else
              match t.mqQueues.find? (fun q => q.name == name) with
              | none => (t, errnoValue enoent)
              | some q =>
                  let q' := { q with name := "" }
                  ({ t with mqQueues := t.mqQueues.map (fun e =>
                      if e.id == q.id then q' else e) }, 0)

def ProcessTable.mqTimedsendSyscall (t : ProcessTable) (pid fd msgPtr msgsz prio flags
    timeoutPtr : UInt64) :
    ProcessTable × UInt64 :=
  let _ := timeoutPtr
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .mqueue mqId =>
              match t.mqQueues.find? (fun q => q.id == mqId) with
              | none => (t, errnoValue einval)
              | some q =>
                  if msgPtr == 0 then (t, errnoValue efault)
                  else if (flags &&& ~~~ipcNowait) != 0 then (t, errnoValue einval)
                  else if msgsz > q.msgsize then (t, errnoValue emsgsize)
                  else if prio >= mqMaxPriority then (t, errnoValue einval)
                  else if q.messages.length >= q.maxmsg.toNat then (t, errnoValue eagain)
                  else
                    let payload := fdReadBytesAt p.machine.cpu.mem msgPtr msgsz.toNat
                    let msg : MqMessage := { prio := prio, payload := payload }
                    let q' := { q with messages := q.messages ++ [msg] }
                    ({ t with mqQueues := t.mqQueues.map (fun e =>
                        if e.id == mqId then q' else e) }, 0)
          | _ => (t, errnoValue einval)

def ProcessTable.mqTimedreceiveSyscall (t : ProcessTable) (pid fd msgPtr msgsz prioPtr flags
    timeoutPtr : UInt64) :
    ProcessTable × UInt64 :=
  let _ := timeoutPtr
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .mqueue mqId =>
              match t.mqQueues.find? (fun q => q.id == mqId) with
              | none => (t, errnoValue einval)
              | some q =>
                  if msgPtr == 0 then (t, errnoValue efault)
                  else if (flags &&& ~~~ipcNowait) != 0 then (t, errnoValue einval)
                  else
                    match q.messages.head? with
                    | none => (t, errnoValue eagain)
                    | some msg =>
                        if msgsz < UInt64.ofNat msg.payload.length then
                          (t, errnoValue emsgsize)
                        else
                          let mem := p.machine.cpu.mem
                          let mem := if prioPtr == 0 then mem
                            else mem.write64 prioPtr msg.prio
                          let mem := fdWriteBytesAt mem msgPtr msg.payload
                          let p' := { p with machine := { p.machine with
                            cpu := { p.machine.cpu with mem := mem } } }
                          let t1 := t.replaceProcess pid p'
                          let q' := { q with messages := q.messages.drop 1 }
                          ({ t1 with mqQueues := t1.mqQueues.map (fun e =>
                              if e.id == mqId then q' else e) },
                           UInt64.ofNat msg.payload.length)
          | _ => (t, errnoValue einval)

def ProcessTable.mqNotifySyscall (t : ProcessTable) (pid fd sevp : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .mqueue mqId =>
              match t.mqQueues.find? (fun q => q.id == mqId) with
              | none => (t, errnoValue einval)
              | some _ =>
                  if sevp == 0 then (t, 0)
                  else
                    let notify := (p.machine.cpu.mem.read32 sevp).toUInt64
                    if notify == 0 || notify == 1 then (t, 0)
                    else (t, errnoValue einval)
          | _ => (t, errnoValue einval)

def ProcessTable.mqGetsetattrSyscall (t : ProcessTable) (pid fd newAttrPtr oldAttrPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .mqueue mqId =>
              match t.mqQueues.find? (fun q => q.id == mqId) with
              | none => (t, errnoValue einval)
              | some q =>
                  let mem := p.machine.cpu.mem
                  let newMax := if newAttrPtr == 0 then q.maxmsg
                    else mem.read64 (newAttrPtr + 8)
                  let newSize := if newAttrPtr == 0 then q.msgsize
                    else mem.read64 (newAttrPtr + 16)
                  if newMax == 0 || newSize == 0 || newSize > mqMaxMsgsize then
                    (t, errnoValue einval)
                  else
                    let mem1 := if oldAttrPtr == 0 then mem
                      else
                        let m := mem.write64 oldAttrPtr 0
                        let m := m.write64 (oldAttrPtr + 8) q.maxmsg
                        let m := m.write64 (oldAttrPtr + 16) q.msgsize
                        m.write64 (oldAttrPtr + 24) (UInt64.ofNat q.messages.length)
                    let p' := { p with machine := { p.machine with
                      cpu := { p.machine.cpu with mem := mem1 } } }
                    let t1 := t.replaceProcess pid p'
                    let q' := { q with maxmsg := newMax, msgsize := newSize }
                    ({ t1 with mqQueues := t1.mqQueues.map (fun e =>
                        if e.id == mqId then q' else e) }, 0)
          | _ => (t, errnoValue einval)

def ProcessTable.fanotifyInitSyscall (t : ProcessTable) (pid flags eventFlags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if (flags &&& ~~~fanInitSupportedFlagsMask) != 0 ||
          (eventFlags &&& ~~~fanEventFlagsMask) != 0 then
        (t, errnoValue einval)
      else
        let id := t.nextFanotifyId
        let t1 := { t with
          fanotifyInstances := t.fanotifyInstances ++ [(id, flags, 0)]
          nextFanotifyId := id + 1 }
        t1.allocSpecialFd pid (.fanotify id)

def ProcessTable.fanotifyMarkSyscall (t : ProcessTable) (pid fd flags mask dfd pathPtr : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match p.fds.lookup fd with
      | none => (t, errnoValue ebadf)
      | some entry =>
          match entry.kind with
          | .fanotify instId =>
              if (flags &&& ~~~fanMarkSupportedFlagsMask) != 0 then (t, errnoValue einval)
              else if pathPtr == 0 then (t, errnoValue efault)
              else if dfd != atFdcwd && (p.fds.lookup dfd).isNone then
                (t, errnoValue ebadf)
              else
                match readCStringAt p.machine.cpu.mem pathPtr with
                | none => (t, errnoValue efault)
                | some raw =>
                    let path := resolvePathWithCwd p.cwd raw
                    if path == "" then (t, errnoValue enoent)
                    else if !t.pathExists path then (t, errnoValue enoent)
                    else
                      match t.fanotifyInstances.find? (fun e => e.1 == instId) with
                      | none => (t, errnoValue einval)
                      | some (iid, iflags, oldMark) =>
                          if (flags &&& fanMarkFlush) != 0 then
                            let insts' := t.fanotifyInstances.map (fun e =>
                              if e.1 == iid then (iid, e.2.1, 0) else e)
                            ({ t with fanotifyInstances := insts' }, 0)
                          else if (flags &&& fanMarkAdd) != 0 &&
                              (flags &&& fanMarkRemove) != 0 then
                            (t, errnoValue einval)
                          else if mask == 0 then (t, errnoValue einval)
                          else if (flags &&& fanMarkAdd) != 0 then
                            let insts' := t.fanotifyInstances.map (fun e =>
                              if e.1 == iid then (iid, e.2.1, oldMark ||| mask) else e)
                            ({ t with fanotifyInstances := insts' }, 0)
                          else if (flags &&& fanMarkRemove) != 0 then
                            let insts' := t.fanotifyInstances.map (fun e =>
                              if e.1 == iid then (iid, e.2.1, oldMark &&& ~~~mask) else e)
                            ({ t with fanotifyInstances := insts' }, 0)
                          else (t, errnoValue einval)
          | _ => (t, errnoValue einval)

def ProcessTable.userfaultfdSyscall (t : ProcessTable) (pid flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some _ =>
      if (flags &&& ~~~userfaultfdSupportedFlagsMask) != 0 then
        (t, errnoValue einval)
      else
        let id := t.nextUffdId
        let t1 := { t with
          userfaultfds := t.userfaultfds ++ [(id, flags)]
          nextUffdId := id + 1 }
        t1.allocSpecialFd pid (.userfaultfd id)

def ProcessTable.perfEventOpenSyscall (t : ProcessTable) (pid attrPtr pidArg cpu groupFd
    flags : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if attrPtr == 0 then (t, errnoValue efault)
      else if (flags &&& ~~~perfSupportedFlagsMask) != 0 then (t, errnoValue einval)
      else
        let mem := p.machine.cpu.mem
        let attrType := (mem.read32 attrPtr).toUInt64
        let attrSize := (mem.read32 (attrPtr + 4)).toUInt64
        let config := mem.read64 (attrPtr + 8)
        if attrSize < perfAttrMinSize then (t, errnoValue einval)
        else if attrType > perfTypeMax then (t, errnoValue einval)
        else if cpu > perfMaxCpu then (t, errnoValue einval)
        else if groupFd != 0xFFFFFFFFFFFFFFFF && (p.fds.lookup groupFd).isNone then
          (t, errnoValue ebadf)
        else
          let id := t.nextPerfId
          let ev : PerfEventState := {
            id := id
            attrType := attrType
            attrSize := attrSize
            config := config
            pid := pidArg
            cpu := cpu
            flags := flags }
          let t1 := { t with perfEvents := t.perfEvents ++ [ev],
                              nextPerfId := id + 1 }
          t1.allocSpecialFd pid (.perf id)

def ProcessTable.bpfSyscall (t : ProcessTable) (pid cmd attrPtr size : UInt64) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      if attrPtr == 0 then (t, errnoValue efault)
      else
        let mem := p.machine.cpu.mem
        if cmd == bpfMapCreate then
          if size < bpfMapAttrMinSize then (t, errnoValue einval)
          else
            let mapType := (mem.read32 attrPtr).toUInt64
            let keySize := (mem.read32 (attrPtr + 4)).toUInt64
            let valueSize := (mem.read32 (attrPtr + 8)).toUInt64
            let maxEntries := (mem.read32 (attrPtr + 12)).toUInt64
            let mapFlags := (mem.read32 (attrPtr + 16)).toUInt64
            if mapType == 0 || mapType > bpfMapTypeMax then (t, errnoValue einval)
            else if keySize == 0 || keySize > 8 then (t, errnoValue einval)
            else if valueSize == 0 || valueSize > 8 then (t, errnoValue einval)
            else if maxEntries == 0 || maxEntries > bpfMaxEntries then (t, errnoValue einval)
            else if mapFlags != 0 then (t, errnoValue einval)
            else
              let id := t.nextBpfId
              let m : BpfMapState := {
                id := id
                mapType := mapType
                keySize := keySize
                valueSize := valueSize
                maxEntries := maxEntries
                frozen := false
                entries := [] }
              let t1 := { t with bpfMaps := t.bpfMaps ++ [m], nextBpfId := id + 1 }
              t1.allocSpecialFd pid (.bpf id)
        else if cmd == bpfProgLoad then
          if size < bpfProgAttrMinSize then (t, errnoValue einval)
          else
            let progType := (mem.read32 attrPtr).toUInt64
            let insnCnt := (mem.read32 (attrPtr + 4)).toUInt64
            let insnsPtr := mem.read64 (attrPtr + 8)
            if progType == 0 || progType > bpfProgTypeMax then (t, errnoValue einval)
            else if insnCnt == 0 || insnCnt > bpfMaxInsns then (t, errnoValue einval)
            else if insnsPtr == 0 then (t, errnoValue efault)
            else
              let id := t.nextBpfId
              let pr : BpfProgState := {
                id := id
                progType := progType
                insnCount := insnCnt }
              let t1 := { t with bpfProgs := t.bpfProgs ++ [pr], nextBpfId := id + 1 }
              t1.allocSpecialFd pid (.bpf id)
        else if cmd == bpfMapLookupElem || cmd == bpfMapUpdateElem ||
            cmd == bpfMapDeleteElem || cmd == bpfMapGetNextKey || cmd == bpfMapFreeze then
          if size < bpfMapAttrMinSize then (t, errnoValue einval)
          else
            let mapFd := (mem.read32 attrPtr).toUInt64
            match p.fds.lookup mapFd with
            | none => (t, errnoValue ebadf)
            | some fdEntry =>
                match fdEntry.kind with
                | .bpf id =>
                    match t.bpfMaps.find? (fun m => m.id == id) with
                    | none => (t, errnoValue einval)
                    | some m =>
                        if cmd == bpfMapFreeze then
                          let m' := { m with frozen := true }
                          ({ t with bpfMaps := t.bpfMaps.map (fun e =>
                              if e.id == id then m' else e) }, 0)
                        else if cmd == bpfMapLookupElem then
                          let keyPtr := mem.read64 (attrPtr + 8)
                          let valPtr := mem.read64 (attrPtr + 16)
                          if keyPtr == 0 || valPtr == 0 then (t, errnoValue efault)
                          else
                            let key := mem.read64 keyPtr
                            match bpfEntryLookup? m.entries key with
                            | none => (t, errnoValue enoent)
                            | some val =>
                                let mem1 := mem.write64 valPtr val
                                let p' := { p with machine := { p.machine with
                                  cpu := { p.machine.cpu with mem := mem1 } } }
                                (t.replaceProcess pid p', 0)
                        else if cmd == bpfMapUpdateElem then
                          let keyPtr := mem.read64 (attrPtr + 8)
                          let valPtr := mem.read64 (attrPtr + 16)
                          let uflags := mem.read64 (attrPtr + 24)
                          if keyPtr == 0 || valPtr == 0 then (t, errnoValue efault)
                          else if uflags > bpfUpdateSupportedFlagsMask || uflags == 3 then
                            (t, errnoValue einval)
                          else if m.frozen then (t, errnoValue eperm)
                          else
                            let key := mem.read64 keyPtr
                            let val := mem.read64 valPtr
                            let has := (bpfEntryLookup? m.entries key).isSome
                            if uflags == bpfUpdateNoexist && has then (t, errnoValue eexist)
                            else if uflags == bpfUpdateExist && !has then (t, errnoValue enoent)
                            else if !has && m.entries.length >= m.maxEntries.toNat then
                              (t, errnoValue enospc)
                            else
                              let m' := { m with entries := bpfEntrySet m.entries key val }
                              ({ t with bpfMaps := t.bpfMaps.map (fun e =>
                                  if e.id == id then m' else e) }, 0)
                        else if cmd == bpfMapDeleteElem then
                          let keyPtr := mem.read64 (attrPtr + 8)
                          if keyPtr == 0 then (t, errnoValue efault)
                          else if m.frozen then (t, errnoValue eperm)
                          else
                            let key := mem.read64 keyPtr
                            if !(m.entries.any (fun e => e.1 == key)) then
                              (t, errnoValue enoent)
                            else
                              let entries' := m.entries.filter (fun e => e.1 != key)
                              let m' := { m with entries := entries' }
                              ({ t with bpfMaps := t.bpfMaps.map (fun e =>
                                  if e.id == id then m' else e) }, 0)
                        else
                          let keyPtr := mem.read64 (attrPtr + 8)
                          let nextPtr := mem.read64 (attrPtr + 16)
                          if nextPtr == 0 then (t, errnoValue efault)
                          else
                            let prev := if keyPtr == 0 then 0 else mem.read64 keyPtr
                            match bpfNextKey? m.entries prev with
                            | none => (t, errnoValue enoent)
                            | some k =>
                                let mem1 := mem.write64 nextPtr k
                                let p' := { p with machine := { p.machine with
                                  cpu := { p.machine.cpu with mem := mem1 } } }
                                (t.replaceProcess pid p', 0)
                | _ => (t, errnoValue einval)
        else (t, errnoValue einval)

def ProcessTable.applySyscall (t : ProcessTable) (pid : UInt64) (sys : Syscall) :
    ProcessTable × UInt64 :=
  match t.find? pid with
  | none => (t, errnoValue esrch)
  | some p =>
      match sys with
      | .clone flags childStack parentTid childTid tls =>
          match t.cloneThread pid flags childStack parentTid childTid tls with
          | some (t', r) => (t', r)
          | none => (t, errnoValue esrch)
      | .clone3 argsPtr size => t.clone3Syscall pid argsPtr size
      | .pidfdOpen targetPid flags => t.pidfdOpenSyscall pid targetPid flags
      | .pidfdGetfd pidfd targetFd flags => t.pidfdGetfdSyscall pid pidfd targetFd flags
      | .pidfdSendSignal pidfd signo infoPtr flags =>
          t.pidfdSendSignalSyscall pid pidfd signo infoPtr flags
      | .execve pathPtr argvPtr envpPtr => t.execveSyscall pid pathPtr argvPtr envpPtr
      | .execveat dirfd pathPtr argvPtr envpPtr flags =>
          t.execveatSyscall pid dirfd pathPtr argvPtr envpPtr flags
      | .futex uaddr op val timeout uaddr2 val3 =>
          t.applyFutex pid uaddr op val timeout uaddr2 val3
      | .gettid => (t, p.tid)
      | .getppid => (t, p.parentPid)
      | .setpgid pidArg pgidArg => t.setPgid pid pidArg pgidArg
      | .getpgid pidArg => (t, t.getPgid pid pidArg)
      | .getsid pidArg => (t, t.getSid pid pidArg)
      | .setsid => t.setSid pid
      | .wait4 filterPid status options rusage =>
          t.wait4 pid filterPid status options rusage
      | .waitid idtype selectId infop options rusage =>
          t.waitid pid idtype selectId infop options rusage
      | .signalfd4 fd maskPtr sizemask flags =>
          t.signalfd4Syscall pid fd maskPtr sizemask flags
      | .timerfdCreate clockid flags => t.timerfdCreateSyscall pid clockid flags
      | .timerCreate clockid sevp timerid =>
          t.timerCreateSyscall pid clockid sevp timerid
      | .timerSettime timerid flags newValue oldValue =>
          t.timerSettimeSyscall pid timerid flags newValue oldValue
      | .timerGettime timerid currValue =>
          t.timerGettimeSyscall pid timerid currValue
      | .timerGetoverrun timerid => t.timerGetoverrunSyscall pid timerid
      | .timerDelete timerid => t.timerDeleteSyscall pid timerid
      | .timerfdSettime fd flags newValue oldValue =>
          t.timerfdSettimeSyscall pid fd flags newValue oldValue
      | .timerfdGettime fd currValue => t.timerfdGettimeSyscall pid fd currValue
      | .nanosleep req rem => t.nanosleepSyscall pid req rem
      | .gettimeofday tv tz => t.gettimeofdaySyscall pid tv tz
      | .settimeofday tv tz => t.settimeofdaySyscall pid tv tz
      | .getitimer which curr => t.getitimerSyscall pid which curr
      | .setregid rgid egid => t.setRegidSyscall pid rgid egid
      | .setgid gid => t.setGidSyscall pid gid
      | .setreuid ruid euid => t.setReuidSyscall pid ruid euid
      | .setuid uid => t.setUidSyscall pid uid
      | .setresuid ruid euid suid => t.setResuidSyscall pid ruid euid suid
      | .getresuid ruid euid suid => t.getresuidSyscall pid ruid euid suid
      | .setresgid rgid egid sgid => t.setResgidSyscall pid rgid egid sgid
      | .getresgid rgid egid sgid => t.getresgidSyscall pid rgid egid sgid
      | .setfsuid fsuid => t.setfsuidSyscall pid fsuid
      | .setfsgid fsgid => t.setfsgidSyscall pid fsgid
      | .getgroups size listPtr => t.getgroupsSyscall pid size listPtr
      | .setgroups size listPtr => t.setgroupsSyscall pid size listPtr
      | .umask mask => t.umaskSyscall pid mask
      | .getrusage who usage => t.getrusageSyscall pid who usage
      | .sysinfo info => t.sysinfoSyscall pid info
      | .times buf => t.timesSyscall pid buf
      | .schedSetparam pidArg paramPtr => t.schedSetparamSyscall pid pidArg paramPtr
      | .schedSetscheduler pidArg policy paramPtr =>
          t.schedSetschedulerSyscall pid pidArg policy paramPtr
      | .schedGetscheduler pidArg => t.schedGetschedulerSyscall pid pidArg
      | .schedGetparam pidArg paramPtr => t.schedGetparamSyscall pid pidArg paramPtr
      | .schedSetaffinity pidArg len maskPtr =>
          t.schedSetaffinitySyscall pid pidArg len maskPtr
      | .schedGetaffinity pidArg len maskPtr =>
          t.schedGetaffinitySyscall pid pidArg len maskPtr
      | .schedGetPriorityMax policy =>
          match schedPolicyPriorityMax? policy with
          | some v => (t, v)
          | none => (t, errnoValue einval)
      | .schedGetPriorityMin policy =>
          match schedPolicyPriorityMin? policy with
          | some v => (t, v)
          | none => (t, errnoValue einval)
      | .schedRrGetInterval pidArg intervalPtr =>
          t.schedRrGetIntervalSyscall pid pidArg intervalPtr
      | .schedSetattr pidArg attrPtr flags =>
          t.schedSetattrSyscall pid pidArg attrPtr flags
      | .schedGetattr pidArg attrPtr size flags =>
          t.schedGetattrSyscall pid pidArg attrPtr size flags
      | .setpriority which who prio => t.setprioritySyscall pid which who prio
      | .getpriority which who => t.getprioritySyscall pid which who
      | .rtSigqueueinfo pidArg signo uinfo =>
          t.rtSigqueueinfoSyscall pid pidArg signo uinfo
      | .rtTgsigqueueinfo tgid tid signo uinfo =>
          t.rtTgsigqueueinfoSyscall pid tgid tid signo uinfo
      | .rtSigsuspend maskPtr sigsetsize => t.rtSigsuspendSyscall pid maskPtr sigsetsize
      | .rtSigpending setPtr sigsetsize => t.rtSigpendingSyscall pid setPtr sigsetsize
      | .rtSigtimedwait setPtr infoPtr timeoutPtr sigsetsize =>
          t.rtSigtimedwaitSyscall pid setPtr infoPtr timeoutPtr sigsetsize
      | .setitimer which newValue oldValue =>
          t.setitimerSyscall pid which newValue oldValue
      | .clockSettime clockid ts => t.clockSettimeSyscall pid clockid ts
      | .clockGettime clockid ts => t.clockGettimeSyscall pid clockid ts
      | .clockGetres clockid res => t.clockGetresSyscall pid clockid res
      | .clockNanosleep clockid flags req rem =>
          t.clockNanosleepSyscall pid clockid flags req rem
      | .openat dirfd pathPtr flags mode => t.openatSyscall pid dirfd pathPtr flags mode
      | .openat2 dirfd pathPtr howPtr size =>
          t.openat2Syscall pid dirfd pathPtr howPtr size
      | .getcwd buf size => t.getcwdSyscall pid buf size
      | .chdir pathPtr => t.chdirSyscall pid pathPtr
      | .fchdir fd => t.fchdirSyscall pid fd
      | .fchmod fd mode => t.fchmodSyscall pid fd mode
      | .fchmodat dirfd pathPtr mode => t.fchmodatSyscall pid dirfd pathPtr mode
      | .fchmodat2 dirfd pathPtr mode flags =>
          t.fchmodat2Syscall pid dirfd pathPtr mode flags
      | .fchown fd owner group => t.fchownSyscall pid fd owner group
      | .fchownat dirfd pathPtr owner group flags =>
          t.fchownatSyscall pid dirfd pathPtr owner group flags
      | .fstat fd statbuf => t.fstatSyscall pid fd statbuf
      | .faccessat dirfd pathPtr mode => t.faccessatSyscall pid dirfd pathPtr mode
      | .faccessat2 dirfd pathPtr mode flags =>
          t.faccessat2Syscall pid dirfd pathPtr mode flags
      | .mkdirat dirfd pathPtr mode => t.mkdiratSyscall pid dirfd pathPtr mode
      | .unlinkat dirfd pathPtr flags => t.unlinkatSyscall pid dirfd pathPtr flags
      | .renameat olddirfd oldPtr newdirfd newPtr =>
          t.renameatSyscall pid olddirfd oldPtr newdirfd newPtr 0
      | .renameat2 olddirfd oldPtr newdirfd newPtr flags =>
          t.renameatSyscall pid olddirfd oldPtr newdirfd newPtr flags
      | .symlinkat targetPtr newdirfd linkPtr => t.symlinkatSyscall pid targetPtr newdirfd linkPtr
      | .getdents64 fd dirp count => t.getdents64Syscall pid fd dirp count
      | .readlinkat dirfd pathPtr buf bufsiz => t.readlinkatSyscall pid dirfd pathPtr buf bufsiz
      | .fstatat dirfd pathPtr statbuf flags => t.fstatatSyscall pid dirfd pathPtr statbuf flags
      | .lseek fd offset whence => t.lseekSyscall pid fd offset whence
      | .pread64 fd buf count offset => t.pread64Syscall pid fd buf count offset
      | .pwrite64 fd buf count offset => t.pwrite64Syscall pid fd buf count offset
      | .preadv fd iov iovcnt offset => t.preadvSyscall pid fd iov iovcnt offset
      | .pwritev fd iov iovcnt offset => t.pwritevSyscall pid fd iov iovcnt offset
      | .preadv2 fd iov iovcnt offset flags =>
          t.preadv2Syscall pid fd iov iovcnt offset flags
      | .pwritev2 fd iov iovcnt offset flags =>
          t.pwritev2Syscall pid fd iov iovcnt offset flags
      | .sendfile outFd inFd offsetPtr count =>
          t.sendfileSyscall pid outFd inFd offsetPtr count
      | .copyFileRange fdIn offIn fdOut offOut len flags =>
          t.copyFileRangeSyscall pid fdIn offIn fdOut offOut len flags
      | .processVmReadv targetPid localIov liovcnt remoteIov riovcnt flags =>
          t.processVmReadvSyscall pid targetPid localIov liovcnt remoteIov riovcnt flags
      | .processVmWritev targetPid localIov liovcnt remoteIov riovcnt flags =>
          t.processVmWritevSyscall pid targetPid localIov liovcnt remoteIov riovcnt flags
      | .vmsplice fd iov iovcnt flags => t.vmspliceSyscall pid fd iov iovcnt flags
      | .splice fdIn offIn fdOut offOut len flags =>
          t.spliceSyscall pid fdIn offIn fdOut offOut len flags
      | .tee fdIn fdOut len flags => t.teeSyscall pid fdIn fdOut len flags
      | .syncfs fd => t.syncfsSyscall pid fd
      | .syncFileRange fd offset nbytes flags =>
          t.syncFileRangeSyscall pid fd offset nbytes flags
      | .readahead fd offset count => t.readaheadSyscall pid fd offset count
      | .fadvise64 fd offset len advice => t.fadvise64Syscall pid fd offset len advice
      | .eventfd2 initval flags => t.eventfd2Syscall pid initval flags
      | .epollCreate1 flags => t.epollCreate1Syscall pid flags
      | .epollCtl epfd op fd event => t.epollCtlSyscall pid epfd op fd event
      | .epollPwait epfd events maxevents timeout sigmask sigsetsize =>
          t.epollPwaitSyscall pid epfd events maxevents timeout sigmask sigsetsize
      | .epollPwait2 epfd events maxevents timeout sigmask sigsetsize =>
          t.epollPwait2Syscall pid epfd events maxevents timeout sigmask sigsetsize
      | .ppoll fds nfds timeout sigmask sigsetsize =>
          t.ppollSyscall pid fds nfds timeout sigmask sigsetsize
      | .pselect6 nfds readfds writefds exceptfds timeout sigmask =>
          t.pselect6Syscall pid nfds readfds writefds exceptfds timeout sigmask
      | .statx dirfd pathPtr flags mask statxbuf =>
          t.statxSyscall pid dirfd pathPtr flags mask statxbuf
      | .memfdCreate namePtr flags => t.memfdCreateSyscall pid namePtr flags
      | .memfdSecret flags => t.memfdSecretSyscall pid flags
      | .flock fd operation => t.flockSyscall pid fd operation
      | .statfs pathPtr buf => t.statfsSyscall pid pathPtr buf
      | .fstatfs fd buf => t.fstatfsSyscall pid fd buf
      | .setxattr path name value size flags =>
          t.setxattrSyscall pid path name value size flags true
      | .lsetxattr path name value size flags =>
          t.setxattrSyscall pid path name value size flags false
      | .fsetxattr fd name value size flags =>
          t.fsetxattrSyscall pid fd name value size flags
      | .getxattr path name value size =>
          t.getxattrSyscall pid path name value size true
      | .lgetxattr path name value size =>
          t.getxattrSyscall pid path name value size false
      | .fgetxattr fd name value size =>
          t.fgetxattrSyscall pid fd name value size
      | .listxattr path list size =>
          t.listxattrSyscall pid path list size true
      | .llistxattr path list size =>
          t.listxattrSyscall pid path list size false
      | .flistxattr fd list size =>
          t.flistxattrSyscall pid fd list size
      | .removexattr path name =>
          t.removexattrSyscall pid path name true
      | .lremovexattr path name =>
          t.removexattrSyscall pid path name false
      | .fremovexattr fd name =>
          t.fremovexattrSyscall pid fd name
      | .socket domain typeArg protocol => t.socketSyscall pid domain typeArg protocol
      | .socketpair domain typeArg protocol svPtr =>
          t.socketpairSyscall pid domain typeArg protocol svPtr
      | .bind fd addr addrlen => t.bindSyscall pid fd addr addrlen
      | .listen fd backlog => t.listenSyscall pid fd backlog
      | .accept fd addr addrlen => t.accept4Syscall pid fd addr addrlen 0
      | .accept4 fd addr addrlen flags => t.accept4Syscall pid fd addr addrlen flags
      | .connect fd addr addrlen => t.connectSyscall pid fd addr addrlen
      | .sendto fd buf len flags addr addrlen =>
          t.sendtoSyscall pid fd buf len flags addr addrlen
      | .recvfrom fd buf len flags addr addrlen =>
          t.recvfromSyscall pid fd buf len flags addr addrlen
      | .sendmsg fd msg flags => t.sendmsgSyscall pid fd msg flags
      | .recvmsg fd msg flags => t.recvmsgSyscall pid fd msg flags
      | .sendmmsg fd msgvec vlen flags =>
          t.sendmmsgSyscall pid fd msgvec vlen flags
      | .recvmmsg fd msgvec vlen flags timeout =>
          t.recvmmsgSyscall pid fd msgvec vlen flags timeout
      | .getsockname fd addr addrlen => t.socknameSyscall pid fd addr addrlen false
      | .getpeername fd addr addrlen => t.socknameSyscall pid fd addr addrlen true
      | .setsockopt fd level optname optval optlen =>
          t.setsockoptSyscall pid fd level optname optval optlen
      | .getsockopt fd level optname optval optlen =>
          t.getsockoptSyscall pid fd level optname optval optlen
      | .shutdown fd how => t.shutdownSyscall pid fd how
      | .fcntl fd cmd arg => t.fcntlSyscall pid fd cmd arg
      | .ioctl fd request arg => t.ioctlSyscall pid fd request arg
      | .truncate pathPtr length => t.truncateSyscall pid pathPtr length
      | .ftruncate fd length => t.ftruncateSyscall pid fd length
      | .fallocate fd mode offset len =>
          t.fallocateSyscall pid fd mode offset len
      | .fsync fd => t.fsyncSyscall pid fd
      | .fdatasync fd => t.fsyncSyscall pid fd
      | .mmap addr len prot flags fd offset => t.mmapSyscall pid addr len prot flags fd offset
      | .munmap addr len => t.munmapSyscall pid addr len
      | .mincore addr len vec => t.mincoreSyscall pid addr len vec
      | .mremap oldAddr oldSize newSize flags newAddr =>
          t.mremapSyscall pid oldAddr oldSize newSize flags newAddr
      | .processMadvise pidfd iov iovcnt advice flags =>
          t.processMadviseSyscall pid pidfd iov iovcnt advice flags
      | .getrlimit resource rlim => t.getrlimitSyscall pid resource rlim
      | .setrlimit resource rlim => t.setrlimitSyscall pid resource rlim
      | .futexWaitv waiters nr flags timeout clockid =>
          t.futexWaitv pid waiters nr flags timeout clockid
      | .futexWake uaddr nrWake flags => t.futexWake2Syscall pid uaddr nrWake flags
      | .futexWait uaddr val mask flags timeout clockid =>
          t.futexWait2Syscall pid uaddr val mask flags timeout clockid
      | .futexRequeue waiters flags nrWake nrRequeue =>
          t.futexRequeue2Syscall pid waiters flags nrWake nrRequeue
      | .statmount req buf bufsize flags =>
          t.statmountSyscall pid req buf bufsize flags
      | .listmount req ids nrMntIds flags =>
          t.listmountSyscall pid req ids nrMntIds flags
      | .lsmGetSelfAttr attr ctx size flags =>
          t.lsmGetSelfAttrSyscall pid attr ctx size flags
      | .lsmSetSelfAttr attr ctx size flags =>
          t.lsmSetSelfAttrSyscall pid attr ctx size flags
      | .lsmListModules ids size flags =>
          t.lsmListModulesSyscall pid ids size flags
      | .processMrelease pidfd flags =>
          t.processMreleaseSyscall pid pidfd flags
      | .setMempolicyHomeNode start len homeNode flags =>
          t.setMempolicyHomeNodeSyscall pid start len homeNode flags
      | .cachestat fd rangePtr statPtr flags =>
          t.cachestatSyscall pid fd rangePtr statPtr flags
      | .mapShadowStack addr size flags =>
          t.mapShadowStackSyscall pid addr size flags
      | .mbind addr len mode nodemask maxnode flags =>
          t.mbindSyscall pid addr len mode nodemask maxnode flags
      | .getMempolicy modePtr nodemaskPtr maxnode addr flags =>
          t.getMempolicySyscall pid modePtr nodemaskPtr maxnode addr flags
      | .setMempolicy mode nodemask maxnode =>
          t.setMempolicySyscall pid mode nodemask maxnode
      | .landlockCreateRuleset attr size flags =>
          t.landlockCreateRulesetSyscall pid attr size flags
      | .landlockAddRule rulesetFd ruleType ruleAttr flags =>
          t.landlockAddRuleSyscall pid rulesetFd ruleType ruleAttr flags
      | .landlockRestrictSelf rulesetFd flags =>
          t.landlockRestrictSelfSyscall pid rulesetFd flags
      | .ioUringSetup entries params => t.ioUringSetupSyscall pid entries params
      | .ioUringEnter fd toSubmit minComplete flags sig sigsz =>
          t.ioUringEnterSyscall pid fd toSubmit minComplete flags sig sigsz
      | .ioUringRegister fd opcode arg nrArgs =>
          t.ioUringRegisterSyscall pid fd opcode arg nrArgs
      | .openTree dirfd pathPtr flags => t.openTreeSyscall pid dirfd pathPtr flags
      | .moveMount fromDfd fromPathPtr toDfd toPathPtr flags =>
          t.moveMountSyscall pid fromDfd fromPathPtr toDfd toPathPtr flags
      | .fsopen fsNamePtr flags => t.fsopenSyscall pid fsNamePtr flags
      | .fsconfig fd cmd keyPtr valuePtr aux =>
          t.fsconfigSyscall pid fd cmd keyPtr valuePtr aux
      | .fsmount fd flags msFlags => t.fsmountSyscall pid fd flags msFlags
      | .fspick dirfd pathPtr flags => t.fspickSyscall pid dirfd pathPtr flags
      | .mountSetattr dirfd pathPtr flags uattr usize =>
          t.mountSetattrSyscall pid dirfd pathPtr flags uattr usize
      | .msync addr len flags => t.msyncSyscall pid addr len flags
      | .madvise addr len advice => t.madviseSyscall pid addr len advice
      | .mlock addr len => t.mlockSyscall pid addr len
      | .munlock addr len => t.munlockSyscall pid addr len
      | .mlockall flags => t.mlockallSyscall pid flags
      | .munlockall => t.munlockallSyscall pid
      | .mlock2 addr len flags => t.mlock2Syscall pid addr len flags
      | .pipe2 fdsPtr flags => t.pipe2Syscall pid fdsPtr flags
      | .read fd buf count => t.readSyscall pid fd buf count
      | .write fd buf count => t.writeSyscall pid fd buf count
      | .prlimit64 targetPidArg resource newLimit oldLimit =>
          let targetPid := if targetPidArg == 0 then pid else targetPidArg
          if resource >= rlimitNlimits then (t, errnoValue einval)
          else
            match t.find? targetPid with
            | none => (t, errnoValue esrch)
            | some target =>
                let old := rlimitGet target.rlimits resource
                let mem0 := p.machine.cpu.mem
                if newLimit != 0 then
                  let newCur := mem0.read64 newLimit
                  let newMax := mem0.read64 (newLimit + 8)
                  if newCur > newMax then (t, errnoValue einval)
                  else
                    let mem1 :=
                      if oldLimit != 0 then rlimitWrite mem0 oldLimit old else mem0
                    let newLim : Rlimit := { cur := newCur, max := newMax }
                    let entries' := t.entries.map (fun e =>
                      if e.1 == targetPid && e.1 == pid then
                        (e.1, { target with
                          rlimits := rlimitSet target.rlimits resource newLim,
                          machine := { target.machine with
                            cpu := { target.machine.cpu with mem := mem1 } } })
                      else if e.1 == targetPid then
                        (e.1, { target with
                          rlimits := rlimitSet target.rlimits resource newLim })
                      else if e.1 == pid then
                        (e.1, { p with machine := { p.machine with
                          cpu := { p.machine.cpu with mem := mem1 } } })
                      else e)
                    ({ t with entries := entries' }, 0)
                else
                  let mem1 :=
                    if oldLimit != 0 then rlimitWrite mem0 oldLimit old else mem0
                  let entries' := t.entries.map (fun e =>
                    if e.1 == pid then
                      (e.1, { p with machine := { p.machine with
                        cpu := { p.machine.cpu with mem := mem1 } } })
                    else e)
                  ({ t with entries := entries' }, 0)
      | .getRobustList targetPidArg headPtr lenPtr =>
          let targetPid := if targetPidArg == 0 then pid else targetPidArg
          match t.find? targetPid with
          | none => (t, errnoValue esrch)
          | some target =>
              if headPtr == 0 || lenPtr == 0 then (t, errnoValue efault)
              else
                let mem := p.machine.cpu.mem.write64 headPtr target.robustListHead
                let mem := mem.write64 lenPtr target.robustListLen
                let caller' := { p with machine := { p.machine with
                  cpu := { p.machine.cpu with mem := mem } } }
                let entries' := t.entries.map (fun e =>
                  if e.1 == pid then (e.1, caller') else e)
                ({ t with entries := entries' }, 0)
      | .inotifyInit1 flags => t.inotifyInit1Syscall pid flags
      | .inotifyAddWatch fd pathPtr mask => t.inotifyAddWatchSyscall pid fd pathPtr mask
      | .inotifyRmWatch fd wd => t.inotifyRmWatchSyscall pid fd wd
      | .close fd => t.closeSyscall pid fd
      | .kill targetPid signo => t.killSignal pid targetPid signo
      | .uname buf => t.unameSyscall pid buf
      | .sethostname ptr len => t.setHostnameSyscall pid ptr len
      | .setdomainname ptr len => t.setDomainnameSyscall pid ptr len
      | .tkill tid signo => t.tkillSyscall tid signo
      | .tgkill tgid tid signo => t.tgkillSyscall tgid tid signo
      | .unknown nr a0 a1 a2 a3 a4 a5 =>
          if nr == sysMqOpen then t.mqOpenSyscall pid a0 a1 a2 a3
          else if nr == sysMqUnlink then t.mqUnlinkSyscall pid a0
          else if nr == sysMqTimedsend || nr == sysMqTimedsendTime64 then
            t.mqTimedsendSyscall pid a0 a1 a2 a3 a4 a5
          else if nr == sysMqTimedreceive || nr == sysMqTimedreceiveTime64 then
            t.mqTimedreceiveSyscall pid a0 a1 a2 a3 a4 a5
          else if nr == sysMqNotify then t.mqNotifySyscall pid a0 a1
          else if nr == sysMqGetsetattr then t.mqGetsetattrSyscall pid a0 a1 a2
          else if nr == sysPerfEventOpen then
            t.perfEventOpenSyscall pid a0 a1 a2 a3 a4
          else if nr == sysFanotifyInit then t.fanotifyInitSyscall pid a0 a1
          else if nr == sysFanotifyMark then
            t.fanotifyMarkSyscall pid a0 a1 a2 a3 a4
          else if nr == sysBpf then t.bpfSyscall pid a0 a1 a2
          else if nr == sysUserfaultfd then t.userfaultfdSyscall pid a0
          else if nr == sysMsgget then t.msgGetSyscall pid a0 a1
          else if nr == sysMsgctl then t.msgctlSyscall pid a0 a1 a2
          else if nr == sysMsgrcv then t.msgrcvSyscall pid a0 a1 a2 a3 a4
          else if nr == sysMsgsnd then t.msgsndSyscall pid a0 a1 a2 a3
          else if nr == sysSemget then t.semGetSyscall pid a0 a1 a2
          else if nr == sysSemctl then t.semctlSyscall pid a0 a1 a2 a3
          else if nr == sysSemtimedop || nr == sysSemtimedopTime64 then
            t.semtimedopSyscall pid a0 a1 a2
          else if nr == sysSemop then t.semtimedopSyscall pid a0 a1 a2
          else if nr == sysShmget then t.shmGetSyscall pid a0 a1 a2
          else if nr == sysShmctl then t.shmctlSyscall pid a0 a1 a2
          else if nr == sysShmat then t.shmatSyscall pid a0 a1 a2
          else if nr == sysShmdt then t.shmdtSyscall pid a0
          else if nr == sysChroot then t.chrootSyscall pid a0
          else if nr == sysPivotRoot then t.pivotRootSyscall pid a0 a1
          else if nr == sysSetns then t.setnsSyscall pid a0 a1
          else if nr == sysPtrace then t.ptraceSyscall pid a0 a1 a2 a3
          else if nr == sysSyslog then t.syslogSyscall pid a0 a1 a2
          else if nr == sysQuotactl then t.quotactlSyscall pid a0 a1 a2 a3
          else if nr == sysKexecLoad then
            t.kexecLoadSyscall pid a0 a1 a2 a3
          else if nr == sysKexecFileLoad then
            t.kexecFileLoadSyscall pid a0 a1 a2 a3 a4
          else if nr == sysInitModule then
            t.initModuleSyscall pid a0 a1 a2
          else if nr == sysFinitModule then
            t.finitModuleSyscall pid a0 a1 a2
          else if nr == sysDeleteModule then
            t.deleteModuleSyscall pid a0 a1
          else if nr == sysMovePages then
            t.movePagesSyscall pid a0 a1 a2 a3 a4 a5
          else if nr == sysAddKey then t.addKeySyscall pid a0 a1 a2 a3 a4
          else if nr == sysRequestKey then t.requestKeySyscall pid a0 a1 a2 a3
          else if nr == sysKeyctl then t.keyctlSyscall pid a0 a1 a2 a3 a4
          else if nr == sysNameToHandleAt then
            t.nameToHandleAtSyscall pid a0 a1 a2 a3 a4
          else if nr == sysOpenByHandleAt then
            t.openByHandleAtSyscall pid a0 a1 a2
          else if nr == sysAdjtimex then
            t.clockAdjtimeSyscall pid clockRealtime a0
          else if nr == sysMount then
            t.mountLegacySyscall pid a0 a1 a2 a3 a4
          else if nr == sysUmount2 then t.umount2Syscall pid a0 a1
          else if nr == sysLookupDcookie then t.lookupDcookieSyscall pid a1 a2
          else if nr == sysRestartSyscall then t.restartSyscall pid
          else if nr == sysKcmp then t.kcmpSyscall pid a0 a1 a2 a3 a4
          else if nr == sysClockAdjtime || nr == sysClockAdjtime64 then
            t.clockAdjtimeSyscall pid a0 a1
          else if nr == sysIoSetup then t.ioSetupSyscall pid a0 a1
          else if nr == sysIoDestroy then t.ioDestroySyscall a0
          else if nr == sysIoSubmit then t.ioSubmitSyscall pid a0 a1 a2
          else if nr == sysIoCancel then t.ioCancelSyscall pid a0 a1 a2
          else if nr == sysIoGetevents || nr == sysIoPgetevents ||
              nr == sysIoPgeteventsTime64 then
            t.ioGeteventsSyscall pid a0 a1 a2 a3 a4 a5
          else if nr == sysVhangup then t.vhangupSyscall pid
          else if nr == sysUnshare then t.unshareSyscall pid a0
          else if nr == sysReboot then t.rebootSyscall pid a0 a1 a2
          else if nr == sysSwapon then t.swaponSyscall pid a0 a1
          else if nr == sysSwapoff then t.swapoffSyscall pid a0
          else if nr == sysSeccomp then t.seccompSyscall pid a0 a1 a2
          else if nr == sysPkeyMprotect then t.pkeyMprotectSyscall pid a0 a1 a2 a3
          else if nr == sysPkeyAlloc then t.pkeyAllocSyscall pid a0 a1
          else if nr == sysPkeyFree then t.pkeyFreeSyscall pid a0
          else if nr == sysMknodat then t.mknodatSyscall pid a0 a1 a2 a3
          else if nr == sysLinkat then
            t.linkatSyscall pid a0 a1 a2 a3 a4
          else if nr == sysUtimensat || nr == sysUtimensatTime64 then
            t.utimensatSyscall pid a0 a1 a2 a3
          else if nr == sysAcct then t.acctSyscall pid a0
          else if nr == sysRemapFilePages then
            t.remapFilePagesSyscall pid a0 a1 a2 a3 a4
          else if nr == sysMigratePages then
            t.migratePagesSyscall pid a0 a1 a2 a3
          else if nr == sysNfsservctl || nr == sysArchSpecificSyscall then
            (t, errnoValue enosys)
          else if nr == sysIoprioSet then t.ioprioSetSyscall pid a0 a1 a2
          else if nr == sysIoprioGet then t.ioprioGetSyscall pid a0 a1
          else if nr == sysCapget then t.capgetSyscall pid a0 a1
          else if nr == sysCapset then t.capsetSyscall pid a0 a1
          else if nr == sysPersonality then t.personalitySyscall pid a0
          else
            let (p', r) := p.applySyscall sys
            let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
            ({ t with entries := entries' }, r)
      | _ =>
          let (p', r) := p.applySyscall sys
          let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
          ({ t with entries := entries' }, r)

end Arm64User.Machine
