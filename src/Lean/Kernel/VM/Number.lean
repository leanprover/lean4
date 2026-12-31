/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

/-! Bounds on the size of kernel numerals. -/

namespace Lean.Kernel.VM

-- An upper bound, including the word used for small naturals.
@[inline] def numBytes (a : Nat) : Nat :=
  if a < 2^63 then 8 else (a.log2 / 64 + 1) * 8

namespace Number

theorem bytes_log2 (n : Nat) : numBytes n = (n.log2 / 64 + 1) * 8 := by
  unfold numBytes
  split
  · rename_i h
    by_cases hn : n = 0
    · simp [hn]
    · have := (Nat.log2_lt hn).2 h
      omega
  · rfl

theorem numBytes_mono {a b : Nat} (h : a ≤ b) : numBytes a ≤ numBytes b := by
  rw [bytes_log2, bytes_log2]
  by_cases ha : a = 0
  · simp [ha]; omega
  · have := (Nat.le_log2 (n := b) (k := a.log2) (by omega)).2
      (Nat.le_trans (Nat.log2_self_le ha) h)
    omega

-- An offset no larger than the original number can add at most one limb.
theorem numBytes_add {n k : Nat} (h : k ≤ n) : numBytes (n+k) ≤ numBytes n + 8 := by
  rw [bytes_log2, bytes_log2]
  by_cases hn : n+k = 0
  · simp [hn, Nat.log2_zero]
  · have hb : (n+k).log2 < n.log2+1+1 := by
      rw [Nat.log2_lt hn, Nat.pow_succ]
      have := Nat.lt_log2_self (n := n)
      omega
    omega

end Number
end Lean.Kernel.VM
