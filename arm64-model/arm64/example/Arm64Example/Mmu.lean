-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- Build a tiny 4 KiB page-table tree mapping VA 0x1000 -> PA 0x8000. -/
def pageTableExample : Memory :=
  let l0 := (0x1000 : UInt64)
  let l1 := (0x2000 : UInt64)
  let l2 := (0x3000 : UInt64)
  let l3 := (0x4000 : UInt64)
  let mem := Memory.zero.write64 l0 ((l1 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l1 ((l2 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l2 ((l3 &&& 0x0000FFFFFFFFF000) ||| 3)
  -- VA 0x1000: L3 index 1, leaf descriptor PA 0x8000 + AF + valid.
  mem.write64 (l3 + 8) ((0x8000 : UInt64) ||| 0x400 ||| 3)

theorem translate_4k_page :
    translate4k 0x1000 pageTableExample 0x1000 = .ok 0x8000 0x403 := by
  decide +kernel

theorem translate_unmapped_faults :
    translate4k 0x1000 pageTableExample 0x9000 = .fault .invalidDescriptor := by
  decide +kernel

theorem translate_4k_offset :
    (match translate4k 0x1000 pageTableExample 0x1234 with
     | .ok pa _ => pa
     | .fault _ => 0) = 0x8234 := by
  decide +kernel

theorem mmu_enabled_bit :
    mmuEnabled 1 = true ∧ mmuEnabled 0 = false := by decide

#eval translate4k 0x1000 pageTableExample 0x1000
