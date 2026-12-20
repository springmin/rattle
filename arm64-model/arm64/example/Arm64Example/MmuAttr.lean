-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

theorem mair_device_vs_normal :
    classifyMairByte 0x00 = .device ∧
    classifyMairByte 0x04 = .device ∧
    classifyMairByte 0xFF = .normal ∧
    classifyMairByte 0x44 = .normal := by decide

theorem classify_desc_indices :
    -- AttrIndx=1 in descriptor (bits 4:2), MAIR byte1 = 0x00 device or 0xFF normal.
    classifyMemAttr (0x000000000000FF00 : UInt64) ((0x403 : UInt64) ||| ((1 : UInt64) <<< 2)) = .normal ∧
    classifyMemAttr (0x0000000000000000 : UInt64) ((0x403 : UInt64) ||| ((1 : UInt64) <<< 2)) = .device := by
  decide

#eval classifyMemAttr (0xFF00 : UInt64) ((0x403 : UInt64) ||| ((1 : UInt64) <<< 2))
