-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! ioctl(29) common file-descriptor requests: FIONREAD available-byte
    reporting for files/pipes/sockets, FIOCLEX/FIONCLEX close-on-exec
    updates, FIONBIO nonblocking toggling across file/eventfd descriptor
    state, and EFAULT/EBADF/ENOTTY validation. -/

def ioDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def ioConstCheck : Bool :=
  sysIoctl == 29 && ioctlFionread == 0x541B && ioctlFionbio == 0x5421 &&
  ioctlFioclex == 0x5451 && ioctlFionclex == 0x5450 && enotty == 25 &&
  decodeSyscall (ioDecodeState 29 3 ioctlFionread 0x7000) ==
    .ioctl 3 ioctlFionread 0x7000

theorem ioctl_constants_and_decode : ioConstCheck = true := by
  native_decide

def ioPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def ioProcMem : Memory :=
  let m := Memory.zero
  let m := ioPutCStr m 0x6000 "ioctl.txt"
  let m := fdWriteBytesAt m 0x6100 [88, 89, 90]
  m.write32 0x7010 1

def ioSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := ioProcMem } } }
  { t1 with filesystem := [("ioctl.txt", [97, 98, 99, 100, 101, 102])] }

private def ioMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def ioOffset? (t : ProcessTable) : Option Nat :=
  (t.openFiles.lookup 1).map (fun d => d.offset)

def ioCheck : Bool :=
  let t := ioSetup
  let (tOpen, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (tRead, rRead) := tOpen.applySyscall 1 (.read fd 0x6200 2)
  let (tFion, rFion) := tRead.applySyscall 1 (.ioctl fd ioctlFionread 0x7000)
  let fionOk :=
    rRead == 2 && rFion == 0 && (ioMemOf tFion).read32 0x7000 == 4 &&
    ioOffset? tFion == some 2
  let (tSeek, rSeek) := tFion.applySyscall 1 (.lseek fd 0 seekSet)
  let (tFion2, rFion2) := tSeek.applySyscall 1 (.ioctl fd ioctlFionread 0x7000)
  let fion2Ok :=
    rSeek == 0 && rFion2 == 0 && (ioMemOf tFion2).read32 0x7000 == 6
  let (tClo, rClo) := tOpen.applySyscall 1 (.ioctl fd ioctlFioclex 0)
  let (_, rCloGet) := tClo.applySyscall 1 (.fcntl fd fGetFd 0)
  let (tNclo, rNclo) := tClo.applySyscall 1 (.ioctl fd ioctlFionclex 0)
  let (_, rNcloGet) := tNclo.applySyscall 1 (.fcntl fd fGetFd 0)
  let cloOk :=
    rClo == 0 && rCloGet == fdCloexec && rNclo == 0 && rNcloGet == 0
  -- FIONBIO toggles O_NONBLOCK while preserving O_APPEND.
  let (tApp, fdApp) := tOpen.applySyscall 1
    (.openat atFdcwd 0x6000 (oRdwr ||| oAppend) 0)
  let (tBio, rBio) := tApp.applySyscall 1 (.ioctl fdApp ioctlFionbio 0x7010)
  let (_, rBioFl) := tBio.applySyscall 1 (.fcntl fdApp fGetFl 0)
  let (tBio0, rBio0) := tBio.applySyscall 1 (.ioctl fdApp ioctlFionbio 0x7030)
  let (_, rBioFl0) := tBio0.applySyscall 1 (.fcntl fdApp fGetFl 0)
  let bioOk :=
    rBio == 0 && rBioFl == (oRdwr ||| oAppend ||| oNonblock) &&
    rBio0 == 0 && rBioFl0 == (oRdwr ||| oAppend)
  -- Error paths: unknown request ENOTTY, invalid fd EBADF, NULL arg EFAULT.
  let (_, rUnk) := tOpen.applySyscall 1 (.ioctl fd 0x1234 0x7000)
  let (_, rBadFd) := tOpen.applySyscall 1 (.ioctl 99 ioctlFionread 0x7000)
  let (_, rNullRead) := tOpen.applySyscall 1 (.ioctl fd ioctlFionread 0)
  let (_, rNullBio) := tOpen.applySyscall 1 (.ioctl fd ioctlFionbio 0)
  let errsOk :=
    rUnk == errnoValue enotty && rBadFd == errnoValue ebadf &&
    rNullRead == errnoValue efault && rNullBio == errnoValue efault
  -- Pipe readable byte count.
  let (tPipe, rPipe) := tOpen.applySyscall 1 (.pipe2 0x7100 0)
  let pipeR := ((ioMemOf tPipe).read32 0x7100).toUInt64
  let pipeW := ((ioMemOf tPipe).read32 0x7104).toUInt64
  let (tPipeW, rPipeW) := tPipe.applySyscall 1 (.write pipeW 0x6100 3)
  let (tPipeI, rPipeI) := tPipeW.applySyscall 1
    (.ioctl pipeR ioctlFionread 0x7000)
  let pipeOk :=
    rPipe == 0 && pipeR != 0 && pipeW != 0 && rPipeW == 3 &&
    rPipeI == 0 && (ioMemOf tPipeI).read32 0x7000 == 3
  -- Socket peer receive-queue byte count.
  let (tSock, rSock) := tOpen.applySyscall 1
    (.socketpair afUnix sockStream 0 0x7120)
  let skA := ((ioMemOf tSock).read32 0x7120).toUInt64
  let skB := ((ioMemOf tSock).read32 0x7124).toUInt64
  let (tSockW, rSockW) := tSock.applySyscall 1 (.write skA 0x6100 2)
  let (tSockI, rSockI) := tSockW.applySyscall 1
    (.ioctl skB ioctlFionread 0x7000)
  let sockOk :=
    rSock == 0 && skA != 0 && skB != 0 && rSockW == 2 &&
    rSockI == 0 && (ioMemOf tSockI).read32 0x7000 == 2
  -- FIONBIO updates eventfd nonblocking state and FIONREAD is ENOTTY there.
  let (tEfd, fdEfd) := tOpen.applySyscall 1 (.eventfd2 0 0)
  let (tEfdBio, rEfdBio) := tEfd.applySyscall 1
    (.ioctl fdEfd ioctlFionbio 0x7010)
  let (_, rEfdFl) := tEfdBio.applySyscall 1 (.fcntl fdEfd fGetFl 0)
  let (_, rEfdRead) := tEfd.applySyscall 1
    (.ioctl fdEfd ioctlFionread 0x7000)
  let efdOk :=
    rEfdBio == 0 && rEfdFl == (oRdwr ||| oNonblock) &&
    rEfdRead == errnoValue enotty
  fd == 3 && fionOk && fion2Ok && cloOk && bioOk && errsOk &&
  pipeOk && sockOk && efdOk

theorem ioctl_common_requests : ioCheck = true := by
  native_decide
