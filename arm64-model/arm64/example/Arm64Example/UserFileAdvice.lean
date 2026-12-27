-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! readahead(213), fadvise64(223) and sync_file_range(84): advisory file
    I/O validation across readable/writable regular files and non-seekable
    descriptors, advice/flag validation and signed offset/length checks. -/

def faDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def faConstCheck : Bool :=
  sysReadahead == 213 && sysFadvise64 == 223 && sysSyncFileRange == 84 &&
  syncFileRangeWaitBefore == 1 && syncFileRangeWrite == 2 &&
  syncFileRangeWaitAfter == 4 && syncFileRangeSupportedFlagsMask == 7 &&
  fadvNormal == 0 && fadvRandom == 1 && fadvSequential == 2 &&
  fadvWillneed == 3 && fadvDontneed == 4 && fadvNoreuse == 5 &&
  decodeSyscall (faDecodeState 213 3 0 10 0) == .readahead 3 0 10 &&
  decodeSyscall (faDecodeState 223 3 0 10 5) == .fadvise64 3 0 10 5 &&
  decodeSyscall (faDecodeState 84 3 0 10 7) == .syncFileRange 3 0 10 7

theorem file_advice_constants_and_decode : faConstCheck = true := by
  native_decide

def faPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def faSetup : ProcessTable :=
  let m := faPutCStr Memory.zero 0x6000 "advice.txt"
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  { t1 with filesystem := [("advice.txt", [97, 98, 99, 100, 101])] }

private def faMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def faCheck : Bool :=
  let t := faSetup
  let (tRw, fdRw) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (tRo, fdRo) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tWo, fdWo) := t.applySyscall 1 (.openat atFdcwd 0x6000 oWronly 0)
  let (tPipe, rPipe) := t.applySyscall 1 (.pipe2 0x6400 0)
  let pipeR := ((faMemOf tPipe).read32 0x6400).toUInt64
  -- readahead: readable regular files succeed; write-only is EBADF; others EINVAL.
  let (_, rRaRw) := tRw.applySyscall 1 (.readahead fdRw 0 10)
  let (_, rRaRo) := tRo.applySyscall 1 (.readahead fdRo 0 10)
  let (_, rRaWo) := tWo.applySyscall 1 (.readahead fdWo 0 10)
  let (_, rRaPipe) := tPipe.applySyscall 1 (.readahead pipeR 0 10)
  let (_, rRaBadFd) := tRw.applySyscall 1 (.readahead 99 0 10)
  let (_, rRaNegOff) := tRw.applySyscall 1
    (.readahead fdRw 0xFFFFFFFFFFFFFFFF 10)
  -- fadvise64: all advices accepted, invalid advice/negative len EINVAL,
  -- non-files ESPIPE and negative offset accepted.
  let (_, rFaNorm) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvNormal)
  let (_, rFaRand) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvRandom)
  let (_, rFaSeq) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvSequential)
  let (_, rFaWill) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvWillneed)
  let (_, rFaDont) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvDontneed)
  let (_, rFaNoReuse) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 fadvNoreuse)
  let (_, rFaBadAdv) := tRw.applySyscall 1 (.fadvise64 fdRw 0 10 6)
  let (_, rFaRo) := tRo.applySyscall 1 (.fadvise64 fdRo 0 10 fadvNormal)
  let (_, rFaWo) := tWo.applySyscall 1 (.fadvise64 fdWo 0 10 fadvNormal)
  let (_, rFaPipe) := tPipe.applySyscall 1 (.fadvise64 pipeR 0 10 fadvNormal)
  let (_, rFaNegOff) := tRw.applySyscall 1
    (.fadvise64 fdRw 0xFFFFFFFFFFFFFFFF 10 fadvNormal)
  let (_, rFaNegLen) := tRw.applySyscall 1
    (.fadvise64 fdRw 0 0xFFFFFFFFFFFFFFFF fadvNormal)
  let (_, rFaBadFd) := tRw.applySyscall 1 (.fadvise64 99 0 10 fadvNormal)
  -- sync_file_range: supported flags succeed, invalid flags/signed range EINVAL,
  -- non-files ESPIPE.
  let (_, rSfr0) := tRw.applySyscall 1 (.syncFileRange fdRw 0 10 0)
  let (_, rSfr7) := tRw.applySyscall 1
    (.syncFileRange fdRw 0 10 (syncFileRangeWaitBefore ||| syncFileRangeWrite ||| syncFileRangeWaitAfter))
  let (_, rSfrBadFlags) := tRw.applySyscall 1 (.syncFileRange fdRw 0 10 8)
  let (_, rSfrRo) := tRo.applySyscall 1 (.syncFileRange fdRo 0 10 0)
  let (_, rSfrWo) := tWo.applySyscall 1 (.syncFileRange fdWo 0 10 0)
  let (_, rSfrPipe) := tPipe.applySyscall 1 (.syncFileRange pipeR 0 10 0)
  let (_, rSfrNegOff) := tRw.applySyscall 1
    (.syncFileRange fdRw 0xFFFFFFFFFFFFFFFF 10 0)
  let (_, rSfrNegLen) := tRw.applySyscall 1
    (.syncFileRange fdRw 0 0xFFFFFFFFFFFFFFFF 0)
  let (_, rSfrBadFd) := tRw.applySyscall 1 (.syncFileRange 99 0 10 0)
  rPipe == 0 && pipeR != 0 &&
  rRaRw == 0 && rRaRo == 0 && rRaWo == errnoValue ebadf &&
  rRaPipe == errnoValue einval && rRaBadFd == errnoValue ebadf &&
  rRaNegOff == 0 &&
  rFaNorm == 0 && rFaRand == 0 && rFaSeq == 0 && rFaWill == 0 &&
  rFaDont == 0 && rFaNoReuse == 0 && rFaBadAdv == errnoValue einval &&
  rFaRo == 0 && rFaWo == 0 && rFaPipe == errnoValue espipe &&
  rFaNegOff == 0 && rFaNegLen == errnoValue einval &&
  rFaBadFd == errnoValue ebadf &&
  rSfr0 == 0 && rSfr7 == 0 && rSfrBadFlags == errnoValue einval &&
  rSfrRo == 0 && rSfrWo == 0 && rSfrPipe == errnoValue espipe &&
  rSfrNegOff == errnoValue einval && rSfrNegLen == errnoValue einval &&
  rSfrBadFd == errnoValue ebadf

theorem readahead_fadvise_sync_file_range : faCheck = true := by
  native_decide
