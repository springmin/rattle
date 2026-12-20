-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State

namespace Arm64.Proofs

open Arm64

theorem read8_write8_same (m : Memory) (a : UInt64) (v : UInt8) :
    (m.write8 a v).read8 a = v := by
  unfold Memory.write8 Memory.read8
  simp

theorem read8_write8_ne (m : Memory) (a b : UInt64) (v : UInt8) (h : b ≠ a) :
    (m.write8 a v).read8 b = m.read8 b := by
  unfold Memory.write8 Memory.read8
  simp [h]

theorem read8_zero (a : UInt64) : Memory.zero.read8 a = 0 := by
  rfl

end Arm64.Proofs
