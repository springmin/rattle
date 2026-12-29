-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Process control core: namespace unshadowing via unshare(97), protection
    keys pkey_mprotect/alloc/free(288-290), seccomp strict/filter state(277),
    reboot command validation(142), swapon/swapoff(224/225) and vhangup(58).
    These syscall numbers decode through `Syscall.unknown` with all six args. -/

def pcDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def pcDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (pcDecodeState nr a0 a1 a2 a3 a4 a5)

def pcConstCheck : Bool :=
  sysVhangup == 58 && sysUnshare == 97 && sysReboot == 142 &&
  sysSwapon == 224 && sysSwapoff == 225 && sysSeccomp == 277 &&
  sysPkeyMprotect == 288 && sysPkeyAlloc == 289 && sysPkeyFree == 290 &&
  unshareSupportedNsMask == 0x7E020080 &&
  seccompSetModeStrict == 0 && seccompSetModeFilter == 1 &&
  seccompFilterFlagsMask == 63 && pkeyAccessMask == 3 && pkeyMax == 15 &&
  rebootMagic1 == 0xFEE1DEAD && rebootMagic2 == 672274793 &&
  rebootMagic2Valid rebootMagic2A && rebootMagic2Valid rebootMagic2B &&
  rebootMagic2Valid rebootMagic2C &&
  rebootCommandValid rebootCmdRestart && rebootCommandValid rebootCmdKexec &&
  swapSupportedFlagsMask == 0x7FFFF && enospc == 28 &&
  pcDecode 58 0 0 0 0 0 0 == .unknown 58 0 0 0 0 0 0 &&
  pcDecode 97 1 0 0 0 0 0 == .unknown 97 1 0 0 0 0 0 &&
  pcDecode 142 0xFEE1DEAD 672274793 19088743 0 0 0 ==
    .unknown 142 0xFEE1DEAD 672274793 19088743 0 0 0 &&
  pcDecode 224 0x3000 0x8000 0 0 0 0 ==
    .unknown 224 0x3000 0x8000 0 0 0 0 &&
  pcDecode 225 0x3000 0 0 0 0 0 == .unknown 225 0x3000 0 0 0 0 0 &&
  pcDecode 277 0 0 0x4000 0 0 0 == .unknown 277 0 0 0x4000 0 0 0 &&
  pcDecode 288 0x2000 0x1000 3 1 0 0 ==
    .unknown 288 0x2000 0x1000 3 1 0 0 &&
  pcDecode 289 0 0 0 0 0 0 == .unknown 289 0 0 0 0 0 0 &&
  pcDecode 290 1 0 0 0 0 0 == .unknown 290 1 0 0 0 0 0

theorem process_control_constants_and_decode : pcConstCheck = true := by
  native_decide

def pcPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def pcMemory : Memory :=
  let m := pcPutCStr Memory.zero 0x3000 "swapfile"
  let m := pcPutCStr m 0x3100 "missing"
  pcPutCStr m 0x3200 "dir"

def pcCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := pcMemory } } }
  let (tRoot, _) := ({} : ProcessTable).spawn
    { euid := 1000, machine := { cpu := { mem := pcMemory } } }
  let (tNnp, _) := ({} : ProcessTable).spawn
    { noNewPrivs := 1, machine := { cpu := { mem := pcMemory } } }
  -- unshare namespace mask update and validation.
  let nsFlags := cloneNewNs ||| cloneNewUts ||| cloneNewTime
  let (tNs, rNs) := t0.applySyscall 1
    (.unknown sysUnshare nsFlags 0 0 0 0 0)
  let nsOk := rNs == 0 &&
    (match tNs.find? 1 with
     | some p => p.nsMask == nsFlags
     | none => false)
  let (_, rNsBad) := t0.applySyscall 1 (.unknown sysUnshare 1 0 0 0 0 0)
  let (_, rNsZero) := t0.applySyscall 1 (.unknown sysUnshare 0 0 0 0 0 0)
  let nsErrors := rNsBad == errnoValue einval && rNsZero == 0
  -- pkey allocation/free/state and pkey_mprotect validation.
  let (tPk1, rPk1) := t0.applySyscall 1
    (.unknown sysPkeyAlloc 0 0 0 0 0 0)
  let pk1Ok := rPk1 == 1 &&
    (match tPk1.find? 1 with
     | some p => p.pkeyMask == 2
     | none => false)
  let (tPk2, rPk2) := tPk1.applySyscall 1
    (.unknown sysPkeyAlloc 0 0 0 0 0 0)
  let pk2Ok := rPk2 == 2 &&
    (match tPk2.find? 1 with
     | some p => p.pkeyMask == 6
     | none => false)
  let (tPkFree, rPkFree) := tPk2.applySyscall 1
    (.unknown sysPkeyFree 2 0 0 0 0 0)
  let pkFreeOk := rPkFree == 0 &&
    (match tPkFree.find? 1 with
     | some p => p.pkeyMask == 2
     | none => false)
  let (_, rPkFreeAgain) := tPkFree.applySyscall 1
    (.unknown sysPkeyFree 2 0 0 0 0 0)
  let (_, rPkFreeZero) := tPkFree.applySyscall 1
    (.unknown sysPkeyFree 0 0 0 0 0 0)
  let (_, rPkBadFlags) := t0.applySyscall 1
    (.unknown sysPkeyAlloc 1 0 0 0 0 0)
  let (_, rPkBadRights) := t0.applySyscall 1
    (.unknown sysPkeyAlloc 0 4 0 0 0 0)
  let pkErrors := rPkFreeAgain == errnoValue einval &&
    rPkFreeZero == errnoValue einval &&
    rPkBadFlags == errnoValue einval &&
    rPkBadRights == errnoValue einval
  let (_, rMprotOk) := tPk1.applySyscall 1
    (.unknown sysPkeyMprotect 0x2000 0x1000 3 1 0 0)
  let (_, rMprotDefault) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0x2000 0x1000 3 0 0 0)
  let (_, rMprotUnalloc) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0x2000 0x1000 3 1 0 0)
  let (_, rMprotBadAddr) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0x2001 0x1000 3 0 0 0)
  let (_, rMprotZeroLen) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0x2000 0 3 0 0 0)
  let (_, rMprotBadProt) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0x2000 0x1000 8 0 0 0)
  let (_, rMprotOverflow) := t0.applySyscall 1
    (.unknown sysPkeyMprotect 0xFFFFFFFFFFFFF000 0x2000 3 0 0 0)
  let mprotErrors := rMprotOk == 0 && rMprotDefault == 0 &&
    rMprotUnalloc == errnoValue einval &&
    rMprotBadAddr == errnoValue einval &&
    rMprotZeroLen == errnoValue einval &&
    rMprotBadProt == errnoValue einval &&
    rMprotOverflow == errnoValue enomem
  -- seccomp strict/filter transitions and validation.
  let (tStrict, rStrict) := t0.applySyscall 1
    (.unknown sysSeccomp seccompSetModeStrict 0 0 0 0 0)
  let strictOk := rStrict == 0 &&
    (match tStrict.find? 1 with
     | some p => p.seccompMode == 1 && p.seccompFlags == 0
     | none => false)
  let (_, rStrictAgain) := tStrict.applySyscall 1
    (.unknown sysSeccomp seccompSetModeStrict 0 0 0 0 0)
  let (_, rStrictFlags) := t0.applySyscall 1
    (.unknown sysSeccomp seccompSetModeStrict 1 0 0 0 0)
  let (_, rStrictArgs) := t0.applySyscall 1
    (.unknown sysSeccomp seccompSetModeStrict 0 0x4000 0 0 0)
  let (_, rSeccompUnknown) := t0.applySyscall 1
    (.unknown sysSeccomp 9 0 0 0 0 0)
  let (_, rFilterNnp) := t0.applySyscall 1
    (.unknown sysSeccomp seccompSetModeFilter 0 0x4000 0 0 0)
  let (_, rFilterBadFlags) := tNnp.applySyscall 1
    (.unknown sysSeccomp seccompSetModeFilter 64 0x4000 0 0 0)
  let (_, rFilterNull) := t0.applySyscall 1
    (.unknown sysSeccomp seccompSetModeFilter 0 0 0 0 0)
  let (tFilter, rFilter) := tNnp.applySyscall 1
    (.unknown sysSeccomp seccompSetModeFilter 1 0x4000 0 0 0)
  let filterOk := rFilter == 0 &&
    (match tFilter.find? 1 with
     | some p => p.seccompMode == 2 && p.seccompFlags == 1
     | none => false)
  let (tNnpStrict, _) := tNnp.applySyscall 1
    (.unknown sysSeccomp seccompSetModeStrict 0 0 0 0 0)
  let (_, rFilterAfterStrict) := tNnpStrict.applySyscall 1
    (.unknown sysSeccomp seccompSetModeFilter 0 0x4000 0 0 0)
  let seccompErrors := rStrictAgain == errnoValue einval &&
    rStrictFlags == errnoValue einval &&
    rStrictArgs == errnoValue einval &&
    rSeccompUnknown == errnoValue einval &&
    rFilterNnp == errnoValue eperm &&
    rFilterBadFlags == errnoValue einval &&
    rFilterNull == errnoValue efault &&
    rFilterAfterStrict == errnoValue einval
  -- reboot command validation and CAD/reboot command state.
  let (tReboot, rReboot) := t0.applySyscall 1
    (.unknown sysReboot rebootMagic1 rebootMagic2 rebootCmdRestart 0 0 0)
  let rebootOk := rReboot == 0 && tReboot.rebootCmd == rebootCmdRestart
  let (tCadOff, rCadOff) := t0.applySyscall 1
    (.unknown sysReboot rebootMagic1 rebootMagic2A rebootCmdCadOff 0 0 0)
  let cadOffOk := rCadOff == 0 && !tCadOff.cadEnabled
  let (tCadOn, rCadOn) := tCadOff.applySyscall 1
    (.unknown sysReboot rebootMagic1 rebootMagic2B rebootCmdCadOn 0 0 0)
  let cadOnOk := rCadOn == 0 && tCadOn.cadEnabled
  let (_, rRebootBadMagic1) := t0.applySyscall 1
    (.unknown sysReboot 0 rebootMagic2 rebootCmdRestart 0 0 0)
  let (_, rRebootBadMagic2) := t0.applySyscall 1
    (.unknown sysReboot rebootMagic1 1 rebootCmdRestart 0 0 0)
  let (_, rRebootBadCmd) := t0.applySyscall 1
    (.unknown sysReboot rebootMagic1 rebootMagic2 0x1234 0 0 0)
  let (_, rRebootPerm) := tRoot.applySyscall 1
    (.unknown sysReboot rebootMagic1 rebootMagic2 rebootCmdRestart 0 0 0)
  let rebootErrors := rRebootBadMagic1 == errnoValue einval &&
    rRebootBadMagic2 == errnoValue einval &&
    rRebootBadCmd == errnoValue einval &&
    rRebootPerm == errnoValue eperm
  -- vhangup privilege check.
  let (_, rVhRoot) := t0.applySyscall 1 (.unknown sysVhangup 0 0 0 0 0 0)
  let (_, rVhUser) := tRoot.applySyscall 1 (.unknown sysVhangup 0 0 0 0 0 0)
  let vhangupOk := rVhRoot == 0 && rVhUser == errnoValue eperm
  -- swapon/swapoff swap-file state, flags and permissions.
  let tFs := { t0 with filesystem := [("swapfile", [])], directories := ["dir"] }
  let tFsRoot := { tRoot with filesystem := [("swapfile", [])], directories := ["dir"] }
  let swapFlags := swapFlagPrefer ||| 4
  let (tSwap, rSwap) := tFs.applySyscall 1
    (.unknown sysSwapon 0x3000 swapFlags 0 0 0 0)
  let swapOk := rSwap == 0 && tSwap.swaps == [("swapfile", swapFlags)]
  let (_, rSwapAgain) := tSwap.applySyscall 1
    (.unknown sysSwapon 0x3000 swapFlags 0 0 0 0)
  let (_, rSwapBadFlags) := tFs.applySyscall 1
    (.unknown sysSwapon 0x3000 0x80000 0 0 0 0)
  let (_, rSwapBadPrio) := tFs.applySyscall 1
    (.unknown sysSwapon 0x3000 4 0 0 0 0)
  let (_, rSwapMissing) := tFs.applySyscall 1
    (.unknown sysSwapon 0x3100 0 0 0 0 0)
  let (_, rSwapDir) := tFs.applySyscall 1
    (.unknown sysSwapon 0x3200 0 0 0 0 0)
  let (_, rSwapNull) := tFs.applySyscall 1
    (.unknown sysSwapon 0 0 0 0 0 0)
  let (_, rSwapPerm) := tFsRoot.applySyscall 1
    (.unknown sysSwapon 0x3000 0 0 0 0 0)
  let swapErrors := rSwapAgain == errnoValue ebusy &&
    rSwapBadFlags == errnoValue einval &&
    rSwapBadPrio == errnoValue einval &&
    rSwapMissing == errnoValue enoent &&
    rSwapDir == errnoValue einval &&
    rSwapNull == errnoValue efault &&
    rSwapPerm == errnoValue eperm
  let (tSwapOff, rSwapOff) := tSwap.applySyscall 1
    (.unknown sysSwapoff 0x3000 0 0 0 0 0)
  let swapOffOk := rSwapOff == 0 && tSwapOff.swaps == []
  let (_, rSwapOffAgain) := tSwapOff.applySyscall 1
    (.unknown sysSwapoff 0x3000 0 0 0 0 0)
  let (_, rSwapOffNull) := tFs.applySyscall 1
    (.unknown sysSwapoff 0 0 0 0 0 0)
  let (_, rSwapOffPerm) := tFsRoot.applySyscall 1
    (.unknown sysSwapoff 0x3000 0 0 0 0 0)
  let swapOffErrors := rSwapOffAgain == errnoValue einval &&
    rSwapOffNull == errnoValue efault &&
    rSwapOffPerm == errnoValue eperm
  nsOk && nsErrors && pk1Ok && pk2Ok && pkFreeOk && pkErrors &&
  mprotErrors && strictOk && filterOk && seccompErrors &&
  rebootOk && cadOffOk && cadOnOk && rebootErrors && vhangupOk &&
  swapOk && swapErrors && swapOffOk && swapOffErrors

theorem process_control_core_semantics : pcCheck = true := by
  native_decide
