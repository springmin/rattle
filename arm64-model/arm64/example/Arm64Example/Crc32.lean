-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AArch64 CRC32/CRC32C instructions (B/H/W/X and Castagnoli variants):
    encode/decode, reflected polynomial execution, width handling and
    zero-extension of the 32-bit result. -/

def crcEncodeDecodeCheck : Bool :=
  encode (.vFp (.crc32 .crc32b (x 0) (x 1) (x 2))) == (0x1AC24020 : UInt32) &&
  encode (.vFp (.crc32 .crc32h (x 0) (x 1) (x 2))) == (0x1AC24420 : UInt32) &&
  encode (.vFp (.crc32 .crc32w (x 0) (x 1) (x 2))) == (0x1AC24820 : UInt32) &&
  encode (.vFp (.crc32 .crc32x (x 0) (x 1) (x 2))) == (0x9AC24C20 : UInt32) &&
  encode (.vFp (.crc32 .crc32cb (x 0) (x 1) (x 2))) == (0x1AC25020 : UInt32) &&
  encode (.vFp (.crc32 .crc32ch (x 0) (x 1) (x 2))) == (0x1AC25420 : UInt32) &&
  encode (.vFp (.crc32 .crc32cw (x 0) (x 1) (x 2))) == (0x1AC25820 : UInt32) &&
  encode (.vFp (.crc32 .crc32cx (x 0) (x 1) (x 2))) == (0x9AC25C20 : UInt32) &&
  decode? (0x1AC24020 : UInt32) == some (.vFp (.crc32 .crc32b (x 0) (x 1) (x 2))) &&
  decode? (0x1AC24420 : UInt32) == some (.vFp (.crc32 .crc32h (x 0) (x 1) (x 2))) &&
  decode? (0x1AC24820 : UInt32) == some (.vFp (.crc32 .crc32w (x 0) (x 1) (x 2))) &&
  decode? (0x9AC24C20 : UInt32) == some (.vFp (.crc32 .crc32x (x 0) (x 1) (x 2))) &&
  decode? (0x1AC25020 : UInt32) == some (.vFp (.crc32 .crc32cb (x 0) (x 1) (x 2))) &&
  decode? (0x1AC25420 : UInt32) == some (.vFp (.crc32 .crc32ch (x 0) (x 1) (x 2))) &&
  decode? (0x1AC25820 : UInt32) == some (.vFp (.crc32 .crc32cw (x 0) (x 1) (x 2))) &&
  decode? (0x9AC25C20 : UInt32) == some (.vFp (.crc32 .crc32cx (x 0) (x 1) (x 2))) &&
  decode? (encode (.vFp (.crc32 .crc32w (x 9) (x 10) (x 11)))) ==
    some (.vFp (.crc32 .crc32w (x 9) (x 10) (x 11))) &&
  decode? (encode (.vFp (.crc32 .crc32cx (x 9) (x 10) (x 11)))) ==
    some (.vFp (.crc32 .crc32cx (x 9) (x 10) (x 11)))

theorem crc32_encode_decode_roundtrip : crcEncodeDecodeCheck = true := by
  native_decide

def crcExec (kind : Crc32Kind) (rn rm : UInt64) : UInt64 :=
  let i : Instr := .vFp (.crc32 kind (x 0) (x 1) (x 2))
  let s : State :=
    { pc := 0x1000
      mem := (Memory.zero).write32 0x1000 (encode i)
      regs := (RegFile.zero.set (x 1) rn).set (x 2) rm }
  match step s with
  | .running s' => s'.getReg (x 0)
  | _ => 0xFFFFFFFFFFFFFFFF

def crcExecCheck : Bool :=
  crcExec .crc32b 0 0x61 == 0x3AB551CE &&
  crcExec .crc32b 0x12345678 0x61 == 0x64799C96 &&
  crcExec .crc32h 0 0x1234 == 0x489382BF &&
  crcExec .crc32w 0 0x12345678 == 0x8E2958CE &&
  crcExec .crc32x 0 0x0123456789ABCDEF == 0x21193D2E &&
  crcExec .crc32cb 0 0x61 == 0x93AD1061 &&
  crcExec .crc32cb 0x12345678 0x61 == 0x68FE28F5 &&
  crcExec .crc32ch 0 0x1234 == 0xFFA1C4C7 &&
  crcExec .crc32cw 0 0x12345678 == 0xFA745634 &&
  crcExec .crc32cx 0 0x0123456789ABCDEF == 0xE9986AA9 &&
  -- Upper 32 bits of Wn/Wm are ignored for the 32-bit forms.
  crcExec .crc32b 0xFFFF000000000000 0xFFFF000000000061 == 0x3AB551CE

theorem crc32_execution_semantics : crcExecCheck = true := by
  native_decide

def crcChainBytes (kind : Crc32Kind) (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun crc b => crcExec kind crc b.toUInt64) 0

def crcChainCheck : Bool :=
  crcChainBytes .crc32b "123456789".toUTF8.toList == 0x2DFD2D88 &&
  crcChainBytes .crc32cb "123456789".toUTF8.toList == 0x58E3FA20

theorem crc32_multibyte_stream : crcChainCheck = true := by
  native_decide
