-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64User.Linux.Abi

namespace Arm64User.Machine

open Arm64
open Arm64User.Linux

/-- A Linux file-descriptor target in the modeled per-process table. -/
inductive FdKind where
  | stdin
  | stdout
  | stderr
  | pipeRead (pipeId : UInt64)
  | pipeWrite (pipeId : UInt64)
  | file (fileId : UInt64)
  | eventfd (eventId : UInt64)
  | epoll (epollId : UInt64)
  | socket (socketId : UInt64)
  | signalfd (signalFdId : UInt64)
  | timerfd (timerId : UInt64)
  | inotify (inotifyId : UInt64)
  | pidfd (targetPid : UInt64)
  | ruleset (rulesetId : UInt64)
  | ioUring (ringId : UInt64)
  | fsContext (contextId : UInt64)
  | mount (mountId : UInt64)
  | mqueue (mqId : UInt64)
  | fanotify (instanceId : UInt64)
  | userfaultfd (contextId : UInt64)
  | bpf (objectId : UInt64)
  | perf (eventId : UInt64)
deriving DecidableEq, Repr, Inhabited

structure FdEntry where
  kind : FdKind := .stdin
  cloexec : Bool := false
deriving DecidableEq, Repr, Inhabited

abbrev FdTable := List (UInt64 × FdEntry)

def defaultFdTable : FdTable :=
  [(0, { kind := .stdin }), (1, { kind := .stdout }), (2, { kind := .stderr })]

namespace FdTable

def lookup (t : FdTable) (fd : UInt64) : Option FdEntry :=
  (List.find? (fun (e : UInt64 × FdEntry) => e.1 == fd) t).map (·.2)

def remove (t : FdTable) (fd : UInt64) : FdTable :=
  t.filter (fun e => e.1 != fd)

def setEntry (t : FdTable) (fd : UInt64) (entry : FdEntry) : FdTable :=
  (t.remove fd) ++ [(fd, entry)]

def has (t : FdTable) (fd : UInt64) : Bool :=
  (t.lookup fd).isSome

def lowestFreeFrom (t : FdTable) (minFd limit : Nat) : Option UInt64 :=
  let rec go (i : Nat) : Option UInt64 :=
    if i >= limit then none
    else if !t.has (UInt64.ofNat i) then some (UInt64.ofNat i)
    else go (i + 1)
  go minFd

def lowestFree (t : FdTable) (limit : Nat) : Option UInt64 :=
  t.lowestFreeFrom 0 limit

def alloc (t : FdTable) (limit : Nat) (kind : FdKind) (cloexec : Bool) :
    Option (UInt64 × FdTable) :=
  match t.lowestFree limit with
  | none => none
  | some fd => some (fd, t.setEntry fd { kind := kind, cloexec := cloexec })

def anyKind (t : FdTable) (pred : FdKind → Bool) : Bool :=
  t.any (fun e => pred e.2.kind)

end FdTable

/-- A modeled Linux eventfd counter description. -/
structure EventFdState where
  counter : UInt64 := 0
  semaphore : Bool := false
  nonblock : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- One epoll interest entry (target fd + requested event mask/data). -/
structure EpollInterest where
  targetFd : UInt64 := 0
  events : UInt32 := 0
  data : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

structure EpollState where
  interests : List EpollInterest := []
deriving DecidableEq, Repr, Inhabited

/-- A modeled Linux timerfd open description. -/
structure TimerFdState where
  clockId : UInt64 := 1
  nonblock : Bool := false
  intervalNs : UInt64 := 0
  nextExpiry : Option UInt64 := none
  expirations : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A modeled POSIX timer (timer_create/timer_settime/timer_gettime). -/
structure PosixTimerState where
  clockId : UInt64 := 1
  notify : UInt64 := 0
  signo : Nat := 0
  value : UInt64 := 0
  intervalNs : UInt64 := 0
  nextExpiry : Option UInt64 := none
  overrun : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A modeled Linux signalfd open description. -/
structure SignalFdState where
  mask : UInt64 := 0
  nonblock : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A modeled Linux stream socket endpoint (loopback / AF_UNIX). -/
structure SocketState where
  domain : UInt64 := 0
  localIp : UInt32 := 0x0100007F
  localPort : UInt32 := 0
  bound : Bool := false
  listening : Bool := false
  backlog : List UInt64 := []
  peerId : Option UInt64 := none
  recvQueue : List UInt8 := []
  nonblock : Bool := false
  readShutdown : Bool := false
  writeShutdown : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Data buffered in a modeled Linux pipe. -/
structure PipeState where
  buffer : List UInt8 := []
deriving DecidableEq, Repr, Inhabited

/-- One inotify watch descriptor attached to an inotify instance. -/
structure InotifyWatch where
  wd : UInt32 := 0
  path : String := ""
  mask : UInt32 := 0
deriving DecidableEq, Repr, Inhabited

/-- One queued inotify event (packed into the 16-byte header + name on read). -/
structure InotifyEvent where
  wd : UInt32 := 0
  mask : UInt32 := 0
  cookie : UInt32 := 0
  name : String := ""
deriving DecidableEq, Repr, Inhabited

/-- A modeled Linux inotify instance. -/
structure InotifyState where
  nonblock : Bool := false
  watches : List InotifyWatch := []
  events : List InotifyEvent := []
deriving DecidableEq, Repr, Inhabited

/-- An open regular-file description (shared by dup/fork file descriptors). -/
structure FileDesc where
  path : String := ""
  offset : Nat := 0
  readable : Bool := true
  writable : Bool := false
  isDir : Bool := false
  statusFlags : UInt64 := 0
  memfd : Bool := false
  allowSealing : Bool := false
  seals : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- A file-backed mmap region recorded for munmap/read coherence and MAP_SHARED
    writeback. -/
structure FileMapping where
  start : UInt64 := 0
  size : Nat := 0
  filePath : String := ""
  fileOffset : Nat := 0
  fileLen : Nat := 0
  shared : Bool := false
deriving DecidableEq, Repr, Inhabited

abbrev FileDescTable := List (UInt64 × FileDesc)

namespace FileDescTable

def lookup (t : FileDescTable) (fileId : UInt64) : Option FileDesc :=
  (List.find? (fun (e : UInt64 × FileDesc) => e.1 == fileId) t).map (·.2)

def setEntry (t : FileDescTable) (fileId : UInt64) (desc : FileDesc) : FileDescTable :=
  (t.filter (fun e => e.1 != fileId)) ++ [(fileId, desc)]

end FileDescTable

def fdWriteBytesAt (mem : Memory) (addr : UInt64) : List UInt8 → Memory
  | [] => mem
  | b :: bs => fdWriteBytesAt (mem.write8 addr b) (addr + 1) bs

def fdReadBytesAt (mem : Memory) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem.read8 addr :: fdReadBytesAt mem (addr + 1) n

def fdZeroBytesAt (mem : Memory) (addr : UInt64) : Nat → Memory
  | 0 => mem
  | n + 1 => fdZeroBytesAt (mem.write8 addr 0) (addr + 1) n

def stripTrailingSlash (path : String) : String :=
  if path.length > 1 && path.endsWith "/" then path.dropRight 1 else path

def pathBaseName (path : String) : String :=
  let parts := path.splitOn "/"
  match parts.reverse with
  | [] => ""
  | last :: _ => last

def pathParent (path : String) : String :=
  let p := stripTrailingSlash path
  let parts := p.splitOn "/"
  match parts.reverse with
  | [] => ""
  | _ :: restRev =>
      match restRev with
      | [] => ""
      | [""] => "/"
      | rev => String.intercalate "/" rev.reverse

/-- Normalize a path into the internal virtual-FS form (no leading slash,
    empty string is the root, `.` and `..` components collapsed). -/
def normalizePath (path : String) : String :=
  if path == "" then ""
  else
    let parts := path.splitOn "/"
    let rec go : List String → List String → List String
      | [], accRev => accRev.reverse
      | "" :: rest, accRev => go rest accRev
      | "." :: rest, accRev => go rest accRev
      | ".." :: rest, accRev =>
          match accRev with
          | [] => go rest []
          | _ :: xs => go rest xs
      | p :: rest, accRev => go rest (p :: accRev)
    let result := String.intercalate "/" (go parts [])
    if result == "" then "." else result

/-- Resolve a user path against a process working directory. Absolute paths
    start from the virtual root; relative paths join the cwd. -/
def resolvePathWithCwd (cwd : String) (path : String) : String :=
  if path == "" then ""
  else if path.startsWith "/" then normalizePath path
  else if cwd == "" || cwd == "." then normalizePath path
  else normalizePath (cwd ++ "/" ++ path)

def resolveSymlinkPath (symlinks : List (String × String)) (path : String) : String :=
  let rec go (fuel : Nat) (p : String) : String :=
    match fuel with
    | 0 => p
    | fuel + 1 =>
        match symlinks.find? (fun e => e.1 == p) with
        | none => p
        | some (_, target) =>
            if target.startsWith "/" then go fuel target
            else
              let parent := pathParent p
              if parent == "" then go fuel target
              else if parent == "/" then go fuel ("/" ++ target)
              else go fuel (parent ++ "/" ++ target)
  go 8 path

/-- Resolve a cwd-relative path, follow symlinks, and normalize the result. -/
def resolvePathFollow (cwd : String) (symlinks : List (String × String))
    (path : String) : String :=
  normalizePath (resolveSymlinkPath symlinks (resolvePathWithCwd cwd path))

/-- DAC permission check: root (fsuid 0) bypasses, otherwise select the
    owner/group/other triad from `perms` (12-bit chmod mode) and require
    all bits in `want`. All modeled files are owned by uid/gid 0. -/
def dacPermAllows (ownerUid ownerGid : UInt64) (perms : UInt32)
    (fsuid fsgid : UInt64) (groups : List UInt64) (want : UInt32) : Bool :=
  if fsuid == 0 then true
  else
    let bits : UInt32 :=
      if fsuid == ownerUid then (perms >>> 6) &&& 7
      else if fsgid == ownerGid || groups.contains ownerGid then (perms >>> 3) &&& 7
      else perms &&& 7
    (bits &&& want) == want

def writeDirent64 (mem : Memory) (addr ino off : UInt64) (reclen : Nat)
    (dtype : UInt8) (name : String) : Memory :=
  let m := mem.write64 addr ino
  let m := m.write64 (addr + 8) off
  let m := m.write8 (addr + 16) (UInt8.ofNat (reclen &&& 0xFF))
  let m := m.write8 (addr + 17) (UInt8.ofNat ((reclen >>> 8) &&& 0xFF))
  let m := m.write8 (addr + 18) dtype
  let nameBytes := name.toUTF8.toList ++ [0]
  let m := fdWriteBytesAt m (addr + UInt64.ofNat dirent64NameOffset) nameBytes
  let used := dirent64NameOffset + nameBytes.length
  fdZeroBytesAt m (addr + UInt64.ofNat used) (reclen - used)

end Arm64User.Machine
