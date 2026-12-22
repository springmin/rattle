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

def lowestFree (t : FdTable) (limit : Nat) : Option UInt64 :=
  let rec go (i : Nat) : Option UInt64 :=
    if i >= limit then none
    else if !t.has (UInt64.ofNat i) then some (UInt64.ofNat i)
    else go (i + 1)
  go 0

def alloc (t : FdTable) (limit : Nat) (kind : FdKind) (cloexec : Bool) :
    Option (UInt64 × FdTable) :=
  match t.lowestFree limit with
  | none => none
  | some fd => some (fd, t.setEntry fd { kind := kind, cloexec := cloexec })

def anyKind (t : FdTable) (pred : FdKind → Bool) : Bool :=
  t.any (fun e => pred e.2.kind)

end FdTable

/-- Data buffered in a modeled Linux pipe. -/
structure PipeState where
  buffer : List UInt8 := []
deriving DecidableEq, Repr, Inhabited

/-- An open regular-file description (shared by dup/fork file descriptors). -/
structure FileDesc where
  path : String := ""
  offset : Nat := 0
  readable : Bool := true
  writable : Bool := false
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

end Arm64User.Machine
