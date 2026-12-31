module
import Lean

/-!
Check the arithmetic used by `lower_loose_bvars` and `lift_loose_bvars` in
`src/kernel/expr.cpp`. The same cutoff argument applies to `instantiate_core`
in `src/kernel/instantiate.cpp`.

The model relies on the kernel rejecting loose bound variable ranges that do not
fit in 20 bits (#8554, #8560) and checking the starting index before narrowing
it (#16279). It models the skip test using `UInt32` so that the induction must
establish that the cutoff is exact before using the result of the comparison.
-/

namespace ShiftLooseBVarsBounds

private theorem addExact (a b : Nat) (h : a + b < 2^32) :
    (UInt32.ofNat a + UInt32.ofNat b).toNat = a + b := by
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (show a < 2^32 by omega), Nat.mod_eq_of_lt (show b < 2^32 by omega),
      Nat.mod_eq_of_lt h]

/--
`Reach s offset` models an invocation of the skip callback in `replace_rec_fn`,
including one that stops the traversal. We only visit a child if the parent
passed the test against its range `r`. Entering a binder body adds one to
`offset`. All other edges leave it unchanged.
-/
inductive Reach (s : Nat) : Nat → Prop where
  | root (hs : s < 2^20) : Reach s 0
  | child {offset r step : Nat} (parent : Reach s offset)
      (rangeBound : r < 2^20)
      (descend : (UInt32.ofNat s + UInt32.ofNat offset).toNat < r)
      (stepBound : step ≤ 1) : Reach s (offset + step)

theorem bound {s offset : Nat} (h : Reach s offset) : s + offset < 2^20 := by
  induction h with
  | root hs => omega
  | child parent rangeBound descend stepBound ih =>
    rw [addExact _ _ (by omega)] at descend
    omega

theorem cutoffExact {s offset : Nat} (h : Reach s offset) :
    (UInt32.ofNat s + UInt32.ofNat offset).toNat = s + offset := by
  have := bound h
  exact addExact _ _ (by omega)

theorem offsetIncrementExact {s offset : Nat} (h : Reach s offset) :
    (UInt32.ofNat offset + 1).toNat = offset + 1 := by
  have := bound h
  exact addExact offset 1 (by omega)

/-- The unsigned overflow test `s + offset < s` is always false. -/
theorem overflowTestFalse {s offset : Nat} (h : Reach s offset) :
    ¬ (UInt32.ofNat s + UInt32.ofNat offset).toNat < s := by
  rw [cutoffExact h]
  omega

/-- The sum fits in 32 bits. The kernel still checks its range when constructing the variable. -/
theorem liftExact {i d : Nat} (hi : i + 1 < 2^20) (hd : d < 2^20) :
    (UInt32.ofNat i + UInt32.ofNat d).toNat = i + d :=
  addExact _ _ (by omega)

/-- For `#i` the range is `i + 1`. If the traversal reaches this variable, `i ≥ s + offset ≥ d`. -/
theorem lowerExact {s offset i d : Nat} (h : Reach s offset) (hi : i + 1 < 2^20)
    (hd : d ≤ s) (eligible : (UInt32.ofNat s + UInt32.ofNat offset).toNat < i + 1) :
    d ≤ i ∧ (UInt32.ofNat i - UInt32.ofNat d).toNat = i - d := by
  rw [cutoffExact h] at eligible
  have hi' : (UInt32.ofNat i).toNat = i := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hd' : (UInt32.ofNat d).toNat = d := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have le : UInt32.ofNat d ≤ UInt32.ofNat i := by
    rw [UInt32.le_iff_toNat_le, hd', hi']
    omega
  exact ⟨by omega, by rw [UInt32.toNat_sub_of_le _ _ le, hi', hd']⟩

end ShiftLooseBVarsBounds
