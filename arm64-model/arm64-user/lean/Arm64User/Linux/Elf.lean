-- SPDX-License-Identifier: Apache-2.0
import Arm64

namespace Arm64User.Elf

open Arm64

structure Segment where
  vaddr : UInt64
  memsz : UInt64
  flags : UInt32
deriving DecidableEq, Repr, Inhabited

structure Image where
  entry : UInt64
  sp : UInt64
  mem : Memory
  segments : List Segment := []

private def getU16 (b : ByteArray) (o : Nat) : UInt16 :=
  (b.get! o).toUInt16 ||| ((b.get! (o + 1)).toUInt16 <<< 8)

private def getU32 (b : ByteArray) (o : Nat) : UInt32 :=
  (b.get! o).toUInt32
    ||| ((b.get! (o + 1)).toUInt32 <<< 8)
    ||| ((b.get! (o + 2)).toUInt32 <<< 16)
    ||| ((b.get! (o + 3)).toUInt32 <<< 24)

private def getU64 (b : ByteArray) (o : Nat) : UInt64 :=
  (b.get! o).toUInt64
    ||| ((b.get! (o + 1)).toUInt64 <<< 8)
    ||| ((b.get! (o + 2)).toUInt64 <<< 16)
    ||| ((b.get! (o + 3)).toUInt64 <<< 24)
    ||| ((b.get! (o + 4)).toUInt64 <<< 32)
    ||| ((b.get! (o + 5)).toUInt64 <<< 40)
    ||| ((b.get! (o + 6)).toUInt64 <<< 48)
    ||| ((b.get! (o + 7)).toUInt64 <<< 56)

private def copyBytes (data : ByteArray) (off : Nat) (vaddr : UInt64) :
    Nat → Memory → Memory
  | 0, mem => mem
  | n + 1, mem =>
      copyBytes data off vaddr n
        (mem.write8 (vaddr + UInt64.ofNat n) (data.get! (off + n)))

private def loadOne (data : ByteArray) (phoff entsize : Nat) (i : Nat)
    (mem : Memory) : Except String (Memory × List Segment) :=
  let off := phoff + i * entsize
  if off + 56 > data.size then
    .error s!"ELF program header {i} is out of bounds"
  else
    let typ := getU32 data off
    if typ != 1 then .ok (mem, [])
    else
      let flags := getU32 data (off + 4)
      let offset := (getU64 data (off + 8)).toNat
      let vaddr := getU64 data (off + 16)
      let filesz := (getU64 data (off + 32)).toNat
      let memsz := getU64 data (off + 40)
      if offset + filesz > data.size then
        .error s!"ELF segment {i} exceeds file size"
      else
        .ok (copyBytes data offset vaddr filesz mem,
          [{ vaddr := vaddr, memsz := memsz, flags := flags }])

private def loadSegments (data : ByteArray) (phoff entsize : Nat) :
    Nat → Memory → List Segment → Except String (Memory × List Segment)
  | 0, mem, segs => .ok (mem, segs)
  | n + 1, mem, segs => do
      let (mem', segs') ← loadOne data phoff entsize n mem
      loadSegments data phoff entsize n mem' (segs ++ segs')

/-- Load a static PIE-free AArch64 ELF64 executable into sparse byte memory. -/
def load (data : ByteArray) : Except String Image :=
  if data.size < 64 then .error "ELF file is too small"
  else if data.get! 0 != 0x7F || data.get! 1 != 0x45 || data.get! 2 != 0x4C || data.get! 3 != 0x46 then
    .error "not an ELF file"
  else if data.get! 4 != 2 then .error "not ELF64"
  else if data.get! 5 != 1 then .error "not little-endian ELF"
  else if getU16 data 18 != 183 then .error "not an AArch64 ELF (e_machine != 183)"
  else
    let entry := getU64 data 24
    let phoff := (getU64 data 32).toNat
    let phentsize := (getU16 data 54).toNat
    let phnum := (getU16 data 56).toNat
    if phentsize < 56 then .error "invalid ELF phentsize"
    else do
      let (mem, segments) ← loadSegments data phoff phentsize phnum Memory.zero []
      .ok { entry := entry, sp := 0x7FFF_F000, mem := mem, segments := segments }

end Arm64User.Elf
