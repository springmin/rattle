-- SPDX-License-Identifier: Apache-2.0
namespace Arm64User.Linux

abbrev shebangMaxLine : Nat := 256
abbrev shebangRecursionLimit : Nat := 4

/-- Parse a Linux `#!interpreter [optional-arg]` line from the beginning of a
    file. Returns none when the file does not start with `#!`, the line exceeds
    the 256-byte Linux buffer, or the interpreter path is empty. -/
def parseShebangBytes (bytes : ByteArray) : Option (String × Option String) := Id.run do
  if bytes.size < 2 || bytes.get! 0 != 0x23 || bytes.get! 1 != 0x21 then
    return none
  let limit := min bytes.size shebangMaxLine
  let mut nl : Option Nat := none
  let mut i := 2
  while i < limit && nl.isNone do
    if bytes.get! i == 0x0A then nl := some i
    i := i + 1
  if nl.isNone && bytes.size > shebangMaxLine then return none
  let lineEnd := match nl with
    | some idx => idx
    | none => bytes.size
  let isWs (b : UInt8) : Bool := b == 0x20 || b == 0x09
  let mut start := 2
  while start < lineEnd && isWs (bytes.get! start) do start := start + 1
  let mut endTok := start
  while endTok < lineEnd && !isWs (bytes.get! endTok) do endTok := endTok + 1
  if endTok <= start then return none
  let mut arr : Array UInt8 := Array.mkEmpty (endTok - start)
  for j in List.range (endTok - start) do
    arr := arr.push (bytes.get! (start + j))
  let interp := String.fromUTF8! (ByteArray.mk arr)
  let mut argStart := endTok
  while argStart < lineEnd && isWs (bytes.get! argStart) do argStart := argStart + 1
  let mut argEnd := lineEnd
  let isArgTrail (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0D
  while argEnd > argStart && isArgTrail (bytes.get! (argEnd - 1)) do argEnd := argEnd - 1
  let opt : Option String :=
    if argEnd > argStart then
      let arr2 := (List.range (argEnd - argStart)).map
        (fun j => bytes.get! (argStart + j))
      some (String.fromUTF8! (ByteArray.mk arr2.toArray))
    else none
  return some (interp, opt)

/-- Linux shebang argv transformation: replace argv[0] with the interpreter,
    insert the optional argument (if any), then the script path and the original
    argv[1..]. -/
def shebangArgv (interpreter : String) (optArg : Option String)
    (scriptPath : String) (argv : List String) : List String :=
  [interpreter] ++ optArg.toList ++ [scriptPath] ++ argv.drop 1

end Arm64User.Linux
