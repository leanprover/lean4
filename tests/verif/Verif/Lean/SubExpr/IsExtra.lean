module

import all Lean.SubExpr
import all Lean.PrettyPrinter.Delaborator.SubExpr

open Lean SubExpr PrettyPrinter.Delaborator.SubExpr

/-! # Lemmas about numbers and `isExtra` -/

theorem two_pow_double (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by
  rw [Nat.pow_mul]

/-- The number `p` is in the block `[4 ^ k, 2 * 4 ^ k)` for some `k`
iff it is not zero and its `log2` is even. -/
theorem block_iff_log2 (p : Nat) :
    (∃ k, 4 ^ k ≤ p ∧ p < 2 * 4 ^ k) ↔ p ≠ 0 ∧ p.log2 % 2 = 0 := by
  have key (k : Nat) : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    simp only [Nat.pow_succ, two_pow_double]
    omega
  constructor
  · rintro ⟨k, hl, hu⟩
    have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide)
    have hp : p ≠ 0 := by omega
    have : p.log2 = 2 * k := by
      rw [Nat.log2_eq_iff hp, key, two_pow_double]
      exact ⟨hl, hu⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩
    refine ⟨p.log2 / 2, ?_⟩
    have hlog : p.log2 = 2 * (p.log2 / 2) := by omega
    have := (Nat.log2_eq_iff hp).mp hlog
    rw [key, two_pow_double] at this
    exact this

/-- `Pos.isExtra p` holds iff `p` is in the block `[2 * 4 ^ k, 4 ^ (k + 1))` for some `k`. -/
theorem isExtra_iff_pow (p : Nat) :
    Pos.isExtra p = true ↔ ∃ k, 2 * 4 ^ k ≤ p ∧ p < 4 ^ (k + 1) := by
  have key (k : Nat) : 2 ^ (2 * k + 1) = 2 * 4 ^ k ∧ 2 ^ (2 * k + 1 + 1) = 4 ^ (k + 1) := by
    simp only [Nat.pow_succ, two_pow_double]
    omega
  simp only [Pos.isExtra, Pos.asNat, id, beq_iff_eq]
  constructor
  · intro h
    have hp : p ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨p.log2 / 2, ?_⟩
    have hlog : p.log2 = 2 * (p.log2 / 2) + 1 := by omega
    have := (Nat.log2_eq_iff hp).mp hlog
    rw [(key _).1, (key _).2] at this
    exact this
  · rintro ⟨k, hl, hu⟩
    have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide)
    have hp : p ≠ 0 := by omega
    have : p.log2 = 2 * k + 1 := by
      rw [Nat.log2_eq_iff hp, (key k).1, (key k).2]
      exact ⟨hl, hu⟩
    omega

/-! # Correctness of `HoleIterator` -/

/-- The `HoleIterator` that has already produced `n` positions. -/
def iter : Nat → HoleIterator
  | 0 => {}
  | n + 1 => (iter n).next

/-- Inside a block, a step adds 1 to the current position. -/
theorem iter_add (n j c t : Nat) (h : iter n = ⟨c, t⟩) (hj : c + j < t) :
    iter (n + j) = ⟨c + j, t⟩ := by
  induction j with
  | zero => simpa
  | succ => grind [iter, HoleIterator.next]

/-- The iterator gets to the start of each block `[2 * 4 ^ k, 4 ^ (k + 1))`. -/
theorem iter_block (k : Nat) : ∃ n, iter n = ⟨2 * 4 ^ k, 4 ^ (k + 1)⟩ := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide)
    have e : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ ..
    have e' : 4 ^ (k + 1 + 1) = 4 ^ (k + 1) * 4 := Nat.pow_succ ..
    have last := iter_add n (4 ^ (k + 1) - 1 - 2 * 4 ^ k) _ _ hn (by omega)
    refine ⟨n + (4 ^ (k + 1) - 1 - 2 * 4 ^ k) + 1, ?_⟩
    show (iter (n + (4 ^ (k + 1) - 1 - 2 * 4 ^ k))).next = _
    rw [last]
    have hc : 2 * 4 ^ k + (4 ^ (k + 1) - 1 - 2 * 4 ^ k) + 1 = 4 ^ (k + 1) := by omega
    simp only [HoleIterator.next, hc, beq_self_eq_true, ite_true, Pos.maxChildren]
    congr 1
    omega

/-- Each state of the iterator is inside a block. -/
theorem iter_inv (n : Nat) :
    ∃ k, (iter n).top = 4 ^ (k + 1) ∧ 2 * 4 ^ k ≤ (iter n).curr ∧ (iter n).curr < 4 ^ (k + 1) := by
  induction n with
  | zero => exact ⟨0, rfl, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k, ht, hl, hu⟩ := ih
    have e : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ ..
    have e' : 4 ^ (k + 1 + 1) = 4 ^ (k + 1) * 4 := Nat.pow_succ ..
    show ∃ k, (iter n).next.top = 4 ^ (k + 1) ∧ 2 * 4 ^ k ≤ (iter n).next.curr ∧
      (iter n).next.curr < 4 ^ (k + 1)
    by_cases hc : (iter n).curr + 1 = (iter n).top
    · refine ⟨k + 1, ?_, ?_, ?_⟩ <;> simp only [HoleIterator.next, hc, beq_self_eq_true, ite_true,
        Pos.maxChildren] <;> omega
    · refine ⟨k, ?_, ?_, ?_⟩ <;> simp only [HoleIterator.next, beq_iff_eq, hc, ite_false] <;> omega

/-- `isExtra p` is true exactly when `p` is the position of a `HoleIterator`
after some number of calls of `HoleIterator.next`. -/
theorem isExtra_iff_iter (p : Nat) : Pos.isExtra p = true ↔ ∃ n, (iter n).toPos = p := by
  rw [isExtra_iff_pow]
  constructor
  · rintro ⟨k, hl, hu⟩
    obtain ⟨n, hn⟩ := iter_block k
    refine ⟨n + (p - 2 * 4 ^ k), ?_⟩
    rw [iter_add n (p - 2 * 4 ^ k) _ _ hn (by omega)]
    show 2 * 4 ^ k + (p - 2 * 4 ^ k) = p
    omega
  · rintro ⟨n, rfl⟩
    obtain ⟨k, _, hl, hu⟩ := iter_inv n
    exact ⟨k, hl, hu⟩

/-! # Mutual exclusion of `Pos.push/Pos.root` and `Pos.isExtra` -/

/-- `push` in terms of `Nat`. The result for a coordinate that is not valid is `root`. -/
theorem push_eq (p : Pos) (c : Nat) :
    (p.push c).asNat = if 4 ≤ c then 1 else p.asNat * 4 + c := rfl

/-- A sequence of `push`es keeps the position in the blocks `[4 ^ k, 2 * 4 ^ k)`. -/
theorem foldl_push_block (l : List Nat) (q : Pos)
    (h : ∃ k, 4 ^ k ≤ q.asNat ∧ q.asNat < 2 * 4 ^ k) :
    ∃ k, 4 ^ k ≤ (l.foldl Pos.push q).asNat ∧ (l.foldl Pos.push q).asNat < 2 * 4 ^ k := by
  induction l generalizing q with
  | nil => exact h
  | cons c l ih =>
    refine ih _ ?_
    obtain ⟨k, hl, hu⟩ := h
    rw [push_eq]
    split
    · exact ⟨0, by decide, by decide⟩
    · have e : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ ..
      exact ⟨k + 1, by omega, by omega⟩

/-- Each position in a block `[4 ^ k, 2 * 4 ^ k)`
is the result of a sequence of `push`es to `root`. -/
theorem exists_foldl_push (k : Nat) (p : Pos) (hl : 4 ^ k ≤ p.asNat)
    (hu : p.asNat < 2 * 4 ^ k) :
    ∃ l : List Nat, l.foldl Pos.push Pos.root = p := by
  induction k generalizing p with
  | zero =>
    refine ⟨[], ?_⟩
    show (1 : Nat) = p.asNat
    omega
  | succ k ih =>
    have e : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ ..
    obtain ⟨l, h⟩ := ih (p.asNat / 4 : Nat) (show 4 ^ k ≤ p.asNat / 4 by omega)
      (show p.asNat / 4 < 2 * 4 ^ k by omega)
    refine ⟨l ++ [p.asNat % 4], ?_⟩
    rw [List.foldl_append, h]
    show (if 4 ≤ p.asNat % 4 then 1 else p.asNat / 4 * 4 + p.asNat % 4) = p.asNat
    split <;> omega

/-- The results of the sequences of `push`es to `root`
are exactly the positions in the blocks `[4 ^ k, 2 * 4 ^ k)`. -/
theorem exists_foldl_push_iff (p : Pos) :
    (∃ l : List Nat, l.foldl Pos.push Pos.root = p) ↔
      p.asNat ≠ 0 ∧ p.asNat.log2 % 2 = 0 := by
  rw [← block_iff_log2]
  constructor
  · rintro ⟨l, rfl⟩
    exact foldl_push_block l Pos.root ⟨0, by decide, by decide⟩
  · rintro ⟨k, hl, hu⟩
    exact exists_foldl_push k p hl hu

/-- `isExtra p` is true exactly when `p` is not 0
and no sequence of `push`es to `root` gives `p`. -/
theorem isExtra_iff_ne_push (p : Pos) :
    p.isExtra = true ↔ p.asNat ≠ 0 ∧ ∀ l : List Nat, l.foldl Pos.push Pos.root ≠ p := by
  have hreach := exists_foldl_push_iff p
  have hextra : p.isExtra = true ↔ p.asNat.log2 % 2 = 1 := by
    simp only [Pos.isExtra, beq_iff_eq]
  rw [hextra]
  constructor
  · intro h
    have hp : p.asNat ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    exact ⟨hp, fun l hl => by have := hreach.mp ⟨l, hl⟩; omega⟩
  · rintro ⟨hp, h⟩
    have : ¬ p.asNat.log2 % 2 = 0 := fun h0 =>
      have ⟨l, hl⟩ := hreach.mpr ⟨hp, h0⟩
      h l hl
    omega
