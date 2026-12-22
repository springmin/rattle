-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! renameat(38)/renameat2(276): file overwrite, RENAME_NOREPLACE, directory
    subtree moves with open-file path updates, symlink moves, type/emptiness
    checks, descendant rejection, RENAME_EXCHANGE and flag validation. -/

def rnDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def rnConstCheck : Bool :=
  sysRenameat == 38 && sysRenameat2 == 276 &&
  renameNoreplace == 1 && renameExchange == 2 && renameWhiteout == 4 &&
  renameSupportedFlagsMask == 3 &&
  decodeSyscall (rnDecodeState 38 atFdcwd 0x6000 atFdcwd 0x6020 0) ==
    .renameat atFdcwd 0x6000 atFdcwd 0x6020 &&
  decodeSyscall (rnDecodeState 276 atFdcwd 0x6040 atFdcwd 0x6060 renameExchange) ==
    .renameat2 atFdcwd 0x6040 atFdcwd 0x6060 renameExchange

theorem rename_constants_and_decode : rnConstCheck = true := by
  native_decide

def rnPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def rnMem : Memory :=
  let m := Memory.zero
  let m := rnPutCStr m 0x6000 "a.txt"
  let m := rnPutCStr m 0x6020 "b.txt"
  let m := rnPutCStr m 0x6040 "x"
  let m := rnPutCStr m 0x6060 "y"
  let m := rnPutCStr m 0x6080 "dir"
  let m := rnPutCStr m 0x60A0 "moved"
  let m := rnPutCStr m 0x60C0 "dir/f"
  let m := rnPutCStr m 0x60E0 "moved/f"
  let m := rnPutCStr m 0x6100 "moved/sub/loop"
  let m := rnPutCStr m 0x6120 "dir/l"
  let m := rnPutCStr m 0x6140 "moved/l"
  let m := rnPutCStr m 0x6160 "newlink"
  let m := rnPutCStr m 0x6180 "newf"
  let m := rnPutCStr m 0x61A0 "dir/sub"
  let m := rnPutCStr m 0x61C0 "moved/sub"
  let m := rnPutCStr m 0x61E0 "full"
  let m := rnPutCStr m 0x6200 "empty"
  rnPutCStr m 0x6220 "missing"

def rnSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := rnMem } } }
  { t1 with
      filesystem := [
        ("a.txt", [1, 2]), ("b.txt", [3]), ("x", [10]), ("y", [20]),
        ("dir/f", [30]), ("dir/sub/g", [31]), ("full/z", [9])],
      directories := ["dir", "dir/sub", "full", "empty"],
      symlinks := [("dir/l", "f")],
      openFiles := [(1, { path := "dir/f", readable := true, writable := true })] }

def rnCheck : Bool :=
  let t := rnSetup
  let (_, rNull) := t.applySyscall 1 (.renameat atFdcwd 0 atFdcwd 0x6020)
  let (_, rMissing) := t.applySyscall 1 (.renameat atFdcwd 0x6220 atFdcwd 0x6020)
  let (_, rBadFlags) := t.applySyscall 1
    (.renameat2 atFdcwd 0x6040 atFdcwd 0x6060 8)
  let (_, rBothFlags) := t.applySyscall 1
    (.renameat2 atFdcwd 0x6040 atFdcwd 0x6060
      (renameNoreplace ||| renameExchange))
  let (_, rNoReplace) := t.applySyscall 1
    (.renameat2 atFdcwd 0x6000 atFdcwd 0x6020 renameNoreplace)
  let (tOverwrite, rOverwrite) := t.applySyscall 1
    (.renameat atFdcwd 0x6000 atFdcwd 0x6020)
  let (tExchange, rExchange) := tOverwrite.applySyscall 1
    (.renameat2 atFdcwd 0x6040 atFdcwd 0x6060 renameExchange)
  let (tDirMove, rDirMove) := tExchange.applySyscall 1
    (.renameat atFdcwd 0x6080 atFdcwd 0x60A0)
  let (_, rIntoSelf) := tDirMove.applySyscall 1
    (.renameat atFdcwd 0x60A0 atFdcwd 0x6100)
  let (tSymlink, rSymlink) := tDirMove.applySyscall 1
    (.renameat atFdcwd 0x6140 atFdcwd 0x6160)
  let (tFileMove, rFileMove) := tSymlink.applySyscall 1
    (.renameat atFdcwd 0x60E0 atFdcwd 0x6180)
  let (_, rFileOverDir) := tFileMove.applySyscall 1
    (.renameat atFdcwd 0x6180 atFdcwd 0x60A0)
  let (_, rDirOverFile) := tFileMove.applySyscall 1
    (.renameat atFdcwd 0x60A0 atFdcwd 0x6180)
  let (_, rDirOverNonempty) := tFileMove.applySyscall 1
    (.renameat atFdcwd 0x61C0 atFdcwd 0x61E0)
  let (tFinal, rDirOverEmpty) := tFileMove.applySyscall 1
    (.renameat atFdcwd 0x61C0 atFdcwd 0x6200)
  rNull == errnoValue efault && rMissing == errnoValue enoent &&
  rBadFlags == errnoValue einval &&
  rBothFlags == errnoValue einval &&
  rNoReplace == errnoValue eexist &&
  rOverwrite == 0 && tOverwrite.fsFind? "a.txt" == none &&
  tOverwrite.fsFind? "b.txt" == some ([1, 2] : List UInt8) &&
  rExchange == 0 &&
  tExchange.fsFind? "x" == some ([20] : List UInt8) &&
  tExchange.fsFind? "y" == some ([10] : List UInt8) &&
  rDirMove == 0 &&
  tDirMove.fsFind? "dir/f" == none &&
  tDirMove.fsFind? "moved/f" == some ([30] : List UInt8) &&
  tDirMove.fsFind? "moved/sub/g" == some ([31] : List UInt8) &&
  tDirMove.directories.contains "moved" &&
  tDirMove.directories.contains "moved/sub" &&
  !tDirMove.directories.contains "dir" &&
  tDirMove.symlinks.find? (fun e => e.1 == "moved/l") == some ("moved/l", "f") &&
  ((tDirMove.openFiles.lookup 1).map (fun d => d.path) == some "moved/f") &&
  rIntoSelf == errnoValue einval &&
  rSymlink == 0 &&
  tSymlink.symlinks.find? (fun e => e.1 == "moved/l") == none &&
  tSymlink.symlinks.find? (fun e => e.1 == "newlink") == some ("newlink", "f") &&
  rFileMove == 0 &&
  tFileMove.fsFind? "moved/f" == none &&
  tFileMove.fsFind? "newf" == some ([30] : List UInt8) &&
  ((tFileMove.openFiles.lookup 1).map (fun d => d.path) == some "newf") &&
  rFileOverDir == errnoValue eisdir &&
  rDirOverFile == errnoValue enotdir &&
  rDirOverNonempty == errnoValue enotempty &&
  rDirOverEmpty == 0 &&
  tFinal.fsFind? "moved/sub" == none &&
  tFinal.fsFind? "empty/g" == some ([31] : List UInt8) &&
  tFinal.directories.contains "moved" &&
  tFinal.directories.contains "empty" &&
  tFinal.directories.contains "full" &&
  !tFinal.directories.contains "moved/sub" &&
  !tFinal.directories.contains "dir"

theorem renameat_renameat2_filesystem_semantics : rnCheck = true := by
  native_decide
