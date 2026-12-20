-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- 16 KiB granule mapping VA 0x4000 -> PA 0x8000 (4 levels: root at 0x10000). -/
def pt16k : Memory :=
  let l0 : UInt64 := 0x10000
  let l1 : UInt64 := 0x14000
  let l2 : UInt64 := 0x18000
  let l3 : UInt64 := 0x1C000
  -- VA 0x4000: indices at shifts 47,36,25,14 are all 0 except L3 index 1
  let mem := Memory.zero.write64 l0 ((l1 &&& 0x0000FFFFFFFFC000) ||| 3)
  let mem := mem.write64 l1 ((l2 &&& 0x0000FFFFFFFFC000) ||| 3)
  let mem := mem.write64 l2 ((l3 &&& 0x0000FFFFFFFFC000) ||| 3)
  mem.write64 (l3 + 8) ((0x8000 : UInt64) ||| 0x400 ||| 3)

/-- 64 KiB granule mapping VA 0x10000 -> PA 0x20000 (3 levels: root at 0x40000). -/
def pt64k : Memory :=
  let l1 : UInt64 := 0x40000
  let l2 : UInt64 := 0x50000
  let l3 : UInt64 := 0x60000
  -- VA 0x10000: L3 index 1 at shift 16
  let mem := Memory.zero.write64 l1 ((l2 &&& 0x0000FFFFFFFFFFF0) ||| 3)
  let mem := mem.write64 l2 ((l3 &&& 0x0000FFFFFFFFFFF0) ||| 3)
  mem.write64 (l3 + 8) ((0x20000 : UInt64) ||| 0x400 ||| 3)

theorem translate_16k_page :
    translateAccess .g16k 0x10000 pt16k 0x4000 .read .kernel = .ok 0x8000 0x403 := by
  decide +kernel

theorem translate_16k_offset :
    (match translateAccess .g16k 0x10000 pt16k 0x4123 .read .kernel with
     | .ok pa _ => pa
     | .fault _ => 0) = 0x8123 := by decide

theorem translate_64k_page :
    translateAccess .g64k 0x40000 pt64k 0x10000 .read .kernel = .ok 0x20000 0x403 := by
  decide +kernel

theorem translate_64k_offset :
    (match translateAccess .g64k 0x40000 pt64k 0x1ABCD .write .kernel with
     | .ok pa _ => pa
     | .fault _ => 0) = 0x2ABCD := by decide

theorem translate_16k_unmapped :
    translateAccess .g16k 0x10000 pt16k 0x8000 .read .kernel = .fault .invalidDescriptor := by
  decide +kernel

/-- Permission tests on the 4 KiB example descriptor (AP=00, UXN=1). -/
theorem user_read_requires_ap1 :
    checkPermission 0x403 .read .user = false := by decide

theorem kernel_read_allowed :
    checkPermission 0x403 .read .kernel = true := by decide

theorem kernel_write_allowed :
    checkPermission 0x403 .write .kernel = true := by decide

theorem execute_denied_by_uxn :
    checkPermission ((0x403 : UInt64) ||| ((1 : UInt64) <<< 54)) .execute .user = false := by decide

theorem user_write_requires_ap1_and_ap2_clear :
    checkPermission ((0x403 : UInt64) ||| ((1 : UInt64) <<< 6)) .write .user = true ∧
    checkPermission ((0x403 : UInt64) ||| ((1 : UInt64) <<< 6) ||| ((1 : UInt64) <<< 7)) .write .user = false := by
  decide

theorem translate_user_permission_fault :
    translateAccess .g4k 0x1000
      (let mem := Memory.zero.write64 0x1000 0x2003
       let mem := mem.write64 0x2000 0x3003
       let mem := mem.write64 0x3000 0x4003
       mem.write64 0x4008 0x8403)
      0x1000 .read .user = .fault .permission := by
  decide +kernel

#eval translateAccess .g16k 0x10000 pt16k 0x4000 .read .kernel
#eval translateAccess .g64k 0x40000 pt64k 0x10000 .read .kernel
