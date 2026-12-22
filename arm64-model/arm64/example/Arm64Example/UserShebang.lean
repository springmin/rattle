-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux shebang parsing, argv rewriting and recursive path-based execve
    (ELF + script interpreter) in the Arm64User model. -/

def shebangParseCheck : Bool :=
  parseShebangBytes "#!/bin/interp -v -q \nbody".toUTF8 ==
    some ("/bin/interp", some "-v -q") &&
  parseShebangBytes "#! /bin/x\n".toUTF8 == some ("/bin/x", none) &&
  parseShebangBytes "#!/bin/x arg1 arg2\r\n".toUTF8 ==
    some ("/bin/x", some "arg1 arg2") &&
  parseShebangBytes "#!   \n".toUTF8 == none &&
  parseShebangBytes "#!/bin/x".toUTF8 == some ("/bin/x", none) &&
  parseShebangBytes "not a script".toUTF8 == none &&
  parseShebangBytes
    (ByteArray.mk (("#!/".toUTF8.toList ++ List.replicate 300 (97 : UInt8)).toArray)) == none

theorem shebang_parse_rules : shebangParseCheck = true := by
  native_decide

def shebangArgvCheck : Bool :=
  shebangArgv "/bin/interp" (some "-v -q") "script.sh" ["orig", "a1", "a2"] ==
    ["/bin/interp", "-v -q", "script.sh", "a1", "a2"] &&
  shebangArgv "/bin/interp" none "script.sh" ["orig", "a1"] ==
    ["/bin/interp", "script.sh", "a1"] &&
  shebangArgv "/bin/interp" (some "-x") "script.sh" [] ==
    ["/bin/interp", "-x", "script.sh"]

theorem shebang_argv_rewrite : shebangArgvCheck = true := by
  native_decide

def shebangConstCheck : Bool :=
  shebangMaxLine == 256 && shebangRecursionLimit == 4 && eloop == 40

theorem shebang_constants : shebangConstCheck = true := by
  native_decide

def lePut (arr : Array UInt8) (off v n : Nat) : Array UInt8 := Id.run do
  let mut a := arr
  for i in [:n] do
    a := a.set! (off + i) (UInt8.ofNat ((v / (2 ^ (8 * i))) % 256))
  return a

def tinyElfBytes : ByteArray := Id.run do
  let mut a := (List.replicate 120 (0 : UInt8)).toArray
  a := a.set! 0 0x7f
  a := a.set! 1 0x45
  a := a.set! 2 0x4c
  a := a.set! 3 0x46
  a := a.set! 4 2
  a := a.set! 5 1
  a := a.set! 6 1
  a := lePut a 16 2 2
  a := lePut a 18 183 2
  a := lePut a 20 1 4
  a := lePut a 24 0x400000 8
  a := lePut a 32 64 8
  a := lePut a 52 64 2
  a := lePut a 54 56 2
  a := lePut a 56 1 2
  a := lePut a 64 1 4
  a := lePut a 68 5 4
  a := lePut a 72 0 8
  a := lePut a 80 0x400000 8
  a := lePut a 88 0 8
  a := lePut a 96 0 8
  a := lePut a 104 0x1000 8
  a := lePut a 112 0x1000 8
  return ByteArray.mk a

def shebangTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := Memory.zero } } }
  { t with filesystem := [
      ("script.sh", "#!/bin/interp -v -q \nbody".toUTF8.toList),
      ("/bin/interp", tinyElfBytes.toList),
      ("missing_interp.sh", "#!/no/such/interp\n".toUTF8.toList),
      ("bad.sh", "#!   \nbody".toUTF8.toList),
      ("notelf", "plain data".toUTF8.toList),
      ("loopA", "#!loopB\n".toUTF8.toList),
      ("loopB", "#!loopA\n".toUTF8.toList) ] }

def shebangExecCheck : Bool :=
  match shebangTable.execvePath 1 "script.sh" ["script.sh", "a1", "a2"] ["E=1"] with
  | .error _ => false
  | .ok t' =>
      match t'.find? 1 with
      | none => false
      | some p =>
          let mem := p.machine.cpu.mem
          let sp := p.machine.cpu.sp
          let argv0 := mem.read64 (sp + 8)
          let argv1 := mem.read64 (sp + 16)
          let argv2 := mem.read64 (sp + 24)
          let argv3 := mem.read64 (sp + 32)
          let argv4 := mem.read64 (sp + 40)
          let argvNull := mem.read64 (sp + 48)
          let envp0 := mem.read64 (sp + 56)
          let envpNull := mem.read64 (sp + 64)
          p.machine.cpu.pc == 0x400000 &&
          (sp &&& 0xF) == 0 &&
          mem.read64 sp == 5 &&
          argvNull == 0 && envpNull == 0 &&
          addressOfString mem sp "/bin/interp" == some argv0 &&
          addressOfString mem sp "-v -q" == some argv1 &&
          addressOfString mem sp "script.sh" == some argv2 &&
          addressOfString mem sp "a1" == some argv3 &&
          addressOfString mem sp "a2" == some argv4 &&
          addressOfString mem sp "E=1" == some envp0

theorem shebang_execve_path_argv_envp :
    shebangExecCheck = true := by
  native_decide

def shebangExecErrorsCheck : Bool :=
  (match shebangTable.execvePath 1 "missing.sh" ["x"] [] with
   | .error e => e == enoent
   | .ok _ => false) &&
  (match shebangTable.execvePath 1 "bad.sh" ["x"] [] with
   | .error e => e == enoexec
   | .ok _ => false) &&
  (match shebangTable.execvePath 1 "notelf" ["x"] [] with
   | .error e => e == enoexec
   | .ok _ => false) &&
  (match shebangTable.execvePath 1 "missing_interp.sh" ["x"] [] with
   | .error e => e == enoent
   | .ok _ => false) &&
  (match shebangTable.execvePath 1 "loopA" ["x"] [] with
   | .error e => e == eloop
   | .ok _ => false) &&
  (match shebangTable.execvePath 99 "script.sh" ["x"] [] with
   | .error e => e == esrch
   | .ok _ => false)

theorem shebang_execve_path_errors : shebangExecErrorsCheck = true := by
  native_decide
