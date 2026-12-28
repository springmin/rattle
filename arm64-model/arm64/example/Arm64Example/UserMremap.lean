-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! mremap(216): in-place shrink/same-size behavior, no-move grow ENOMEM,
    moving grow/copy with old unmap, MREMAP_FIXED, MREMAP_DONTUNMAP and
    address/size/flag validation. -/

def mremapDecodeState (nr oldAddr oldSize newSize flags newAddr : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) oldAddr
      |>.set (x 1) oldSize
      |>.set (x 2) newSize
      |>.set (x 3) flags
      |>.set (x 4) newAddr }

def mremapConstCheck : Bool :=
  sysMremap == 216 && mremapMaymove == 1 && mremapFixed == 2 &&
  mremapDontunmap == 4 && mremapSupportedFlagsMask == 7 &&
  mremapMaxSize == 16777216 &&
  decodeSyscall (mremapDecodeState 216 0x10000000 4096 8192 1 0) ==
    .mremap 0x10000000 4096 8192 1 0

theorem mremap_constants_and_decode : mremapConstCheck = true := by
  native_decide

def mremapInitMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x10000000 "hello".toUTF8.toList
  let m := fdWriteBytesAt m 0x10001000 "XXXX".toUTF8.toList
  let m := fdWriteBytesAt m 0x10002000 "XXXX".toUTF8.toList
  m

def mremapSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mremapInitMem } } }
  t1

private def mremapMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def mremapBytes (t : ProcessTable) (addr : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => (mremapMemOf t).read8 (addr + UInt64.ofNat i))

private def mremapMmapNext (t : ProcessTable) : UInt64 :=
  match t.find? 1 with
  | some p => p.mmapNext
  | none => 0

def mremapCheck : Bool :=
  -- In-place shrink clears the unmapped tail and keeps a following canary.
  let t := mremapSetup
  let (tShrink, rShrink) := t.applySyscall 1
    (.mremap 0x10000000 8192 4096 0 0)
  let shrinkOk := rShrink == 0x10000000 &&
    mremapBytes tShrink 0x10000000 5 == "hello".toUTF8.toList &&
    mremapBytes tShrink 0x10001000 4 == [0, 0, 0, 0] &&
    mremapBytes tShrink 0x10002000 4 == "XXXX".toUTF8.toList
  -- Same-size no-move succeeds at the same address.
  let (tSame, rSame) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 0 0)
  let sameOk := rSame == 0x10000000 &&
    mremapBytes tSame 0x10000000 5 == "hello".toUTF8.toList
  -- Growing without MREMAP_MAYMOVE returns ENOMEM.
  let (_, rGrowNoMove) := t.applySyscall 1
    (.mremap 0x10000000 4096 8192 0 0)
  -- Moving grow copies data, zero-extends, clears old range and advances mmapNext.
  let (tMove, rMove) := t.applySyscall 1
    (.mremap 0x10000000 4096 8192 mremapMaymove 0)
  let moveOk := rMove == 0x20000000 &&
    mremapBytes tMove 0x20000000 5 == "hello".toUTF8.toList &&
    mremapBytes tMove 0x20001000 4 == [0, 0, 0, 0] &&
    mremapBytes tMove 0x10000000 5 == [0, 0, 0, 0, 0] &&
    mremapMmapNext tMove == 0x20002000
  -- MREMAP_FIXED moves to the requested address without touching mmapNext.
  let (tFixed, rFixed) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 (mremapMaymove ||| mremapFixed) 0x30000000)
  let fixedOk := rFixed == 0x30000000 &&
    mremapBytes tFixed 0x30000000 5 == "hello".toUTF8.toList &&
    mremapBytes tFixed 0x10000000 5 == [0, 0, 0, 0, 0] &&
    mremapMmapNext tFixed == 0x30001000
  -- MREMAP_DONTUNMAP copies to a new mapping and leaves the old range zero-filled.
  let (tNoUnmap, rNoUnmap) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 (mremapMaymove ||| mremapDontunmap) 0)
  let noUnmapOk := rNoUnmap == 0x20000000 &&
    mremapBytes tNoUnmap 0x10000000 5 == [0, 0, 0, 0, 0] &&
    mremapBytes tNoUnmap 0x20000000 5 == "hello".toUTF8.toList
  -- Validation errors.
  let (_, rBadAlign) := t.applySyscall 1
    (.mremap 0x10000001 4096 4096 0 0)
  let (_, rOldZero) := t.applySyscall 1
    (.mremap 0x10000000 0 4096 0 0)
  let (_, rNewZero) := t.applySyscall 1
    (.mremap 0x10000000 4096 0 0 0)
  let (_, rBadFlags) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 8 0)
  let (_, rFixedNoMove) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 mremapFixed 0x30000000)
  let (_, rFixedBadAddr) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 (mremapMaymove ||| mremapFixed) 0x30000001)
  let (_, rFixedZeroAddr) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 (mremapMaymove ||| mremapFixed) 0)
  let (_, rDontNoMove) := t.applySyscall 1
    (.mremap 0x10000000 4096 4096 mremapDontunmap 0)
  let (_, rDontMismatch) := t.applySyscall 1
    (.mremap 0x10000000 4096 8192 (mremapMaymove ||| mremapDontunmap) 0)
  let (_, rHuge) := t.applySyscall 1
    (.mremap 0x10000000 (mremapMaxSize + 1) 4096 0 0)
  let (_, rBadPid) := t.applySyscall 99
    (.mremap 0x10000000 4096 4096 mremapMaymove 0)
  shrinkOk && sameOk && rGrowNoMove == errnoValue enomem && moveOk &&
  fixedOk && noUnmapOk &&
  rBadAlign == errnoValue einval && rOldZero == errnoValue einval &&
  rNewZero == errnoValue einval && rBadFlags == errnoValue einval &&
  rFixedNoMove == errnoValue einval && rFixedBadAddr == errnoValue einval &&
  rFixedZeroAddr == errnoValue einval && rDontNoMove == errnoValue einval &&
  rDontMismatch == errnoValue einval && rHuge == errnoValue enomem &&
  rBadPid == errnoValue esrch

theorem mremap_semantics : mremapCheck = true := by
  native_decide
