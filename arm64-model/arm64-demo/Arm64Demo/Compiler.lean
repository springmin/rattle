-- SPDX-License-Identifier: Apache-2.0
import Arm64

namespace Arm64Demo

inductive BinOp where
  | add | sub | mul | band | bor | bxor
deriving DecidableEq, Repr, Inhabited

inductive UnOp where
  | neg
deriving DecidableEq, Repr, Inhabited

inductive Expr where
  | const (n : Int)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (l r : Expr)
deriving DecidableEq, Repr, Inhabited

def eval : Expr → Int
  | .const n => n
  | .un .neg e => -eval e
  | .bin .add l r => eval l + eval r
  | .bin .sub l r => eval l - eval r
  | .bin .mul l r => eval l * eval r
  | .bin .band l r => Int.ofNat ((eval l).toNat &&& (eval r).toNat)
  | .bin .bor l r => Int.ofNat ((eval l).toNat ||| (eval r).toNat)
  | .bin .bxor l r => Int.ofNat ((eval l).toNat ^^^ (eval r).toNat)

def parseTokens (stack : List Expr) : List String → Option Expr
  | [] => match stack with | [e] => some e | _ => none
  | tok :: rest =>
      if tok == "neg" then
        match stack with
        | e :: st => parseTokens (.un .neg e :: st) rest
        | _ => none
      else if tok == "add" then
        match stack with
        | r :: l :: st => parseTokens (.bin .add l r :: st) rest
        | _ => none
      else if tok == "sub" then
        match stack with
        | r :: l :: st => parseTokens (.bin .sub l r :: st) rest
        | _ => none
      else if tok == "mul" then
        match stack with
        | r :: l :: st => parseTokens (.bin .mul l r :: st) rest
        | _ => none
      else if tok == "and" then
        match stack with
        | r :: l :: st => parseTokens (.bin .band l r :: st) rest
        | _ => none
      else if tok == "or" then
        match stack with
        | r :: l :: st => parseTokens (.bin .bor l r :: st) rest
        | _ => none
      else if tok == "xor" then
        match stack with
        | r :: l :: st => parseTokens (.bin .bxor l r :: st) rest
        | _ => none
      else
        match tok.toInt? with
        | some n => parseTokens (.const n :: stack) rest
        | none => none

def parse (args : List String) : Option Expr :=
  parseTokens [] args

private def loadImm (dst : Arm64.Reg) (n : Int) : List Arm64.Instr :=
  let bits := UInt64.ofInt n
  let chunk (hw : Nat) : UInt32 :=
    ((bits >>> UInt64.ofNat (16 * hw)) &&& 0xFFFF).toUInt32
  [ .movz dst (chunk 0) 0,
    .movk dst (chunk 1) 1,
    .movk dst (chunk 2) 2,
    .movk dst (chunk 3) 3 ]

/-- Compile expression to A64 instructions leaving the result on the top of stack. -/
def compile : Expr → List Arm64.Instr
  | .const n =>
      loadImm (Arm64.x 0) n ++
        [ .subImm Arm64.sp Arm64.sp 16 false,
          .str64 (Arm64.x 0) Arm64.sp 0 ]
  | .un .neg e =>
      compile e ++
        [ .ldr64 (Arm64.x 0) Arm64.sp 0,
          .subReg (Arm64.x 0) Arm64.xzr (Arm64.x 0) 0,
          .str64 (Arm64.x 0) Arm64.sp 0 ]
  | .bin op l r =>
      compile l ++ compile r ++
        [ .ldr64 (Arm64.x 0) Arm64.sp 2,
          .ldr64 (Arm64.x 1) Arm64.sp 0,
          .addImm Arm64.sp Arm64.sp 32 false,
          (match op with
           | .add => .addReg (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) 0
           | .sub => .subReg (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) 0
           | .mul => .madd (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) Arm64.xzr
           | .band => .andReg (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) .lsl 0
           | .bor => .orrReg (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) .lsl 0
           | .bxor => .eorReg (Arm64.x 0) (Arm64.x 0) (Arm64.x 1) .lsl 0),
          .subImm Arm64.sp Arm64.sp 16 false,
          .str64 (Arm64.x 0) Arm64.sp 0 ]

def program (e : Expr) : List Arm64.Instr :=
  compile e ++
    [ .ldr64 (Arm64.x 0) Arm64.sp 0,
      .addImm Arm64.sp Arm64.sp 16 false,
      .movz (Arm64.x 8) 94 0,   -- exit_group
      .svc 0 ]

private def putU8 (a : Array UInt8) (o v : Nat) : Array UInt8 :=
  a.set! o (UInt8.ofNat (v % 256))

private def putU16 (a : Array UInt8) (o v : Nat) : Array UInt8 :=
  putU8 (putU8 a o v) (o + 1) (v / 256)

private def putU32 (a : Array UInt8) (o v : Nat) : Array UInt8 :=
  putU16 (putU16 a o v) (o + 2) (v / 65536)

private def putU64 (a : Array UInt8) (o v : Nat) : Array UInt8 :=
  putU32 (putU32 a o v) (o + 4) (v / 4294967296)

private def codeBytes (code : List Arm64.Instr) : List UInt8 :=
  code.flatMap fun i =>
    let w := Arm64.encode i
    [ UInt8.ofNat (w &&& 0xFF).toNat,
      UInt8.ofNat ((w >>> 8) &&& 0xFF).toNat,
      UInt8.ofNat ((w >>> 16) &&& 0xFF).toNat,
      UInt8.ofNat ((w >>> 24) &&& 0xFF).toNat ]

/-- Emit a minimal static ELF64 AArch64 executable whose exit status is `eval e` mod 256. -/
def buildElf (e : Expr) : ByteArray :=
  let code := codeBytes (program e)
  let codeArr : Array UInt8 := code.toArray
  let total := 0x100 + codeArr.size
  Id.run do
    let mut a : Array UInt8 := Array.replicate total 0
    a := putU8 a 0 0x7F
    a := putU8 a 1 0x45
    a := putU8 a 2 0x4C
    a := putU8 a 3 0x46
    a := putU8 a 4 2        -- ELFCLASS64
    a := putU8 a 5 1        -- little endian
    a := putU8 a 6 1
    a := putU16 a 16 2      -- ET_EXEC
    a := putU16 a 18 183    -- EM_AARCH64
    a := putU32 a 20 1
    a := putU64 a 24 0x400000
    a := putU64 a 32 64     -- e_phoff
    a := putU16 a 52 64     -- e_ehsize
    a := putU16 a 54 56     -- e_phentsize
    a := putU16 a 56 1      -- e_phnum
    -- PT_LOAD program header at offset 64
    a := putU32 a 64 1      -- PT_LOAD
    a := putU32 a 68 5      -- PF_R | PF_X
    a := putU64 a 72 0x100  -- p_offset
    a := putU64 a 80 0x400000
    a := putU64 a 88 0x400000
    a := putU64 a 96 codeArr.size
    a := putU64 a 104 codeArr.size
    a := putU64 a 112 0x1000
    for i in [:codeArr.size] do
      a := a.set! (0x100 + i) codeArr[i]!
    return ByteArray.mk a

end Arm64Demo
