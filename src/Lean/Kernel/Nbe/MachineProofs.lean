/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.Machine
import Init.Data.UInt.Lemmas

/-!
The optimized evaluator and the soundness proof share these properties of the abstract machine.
`lookup_save` describes cache collisions and `eval_le` bounds the remaining fuel.
-/

namespace Lean.Kernel.Nbe.Machine

theorem baseLevels_eq {us vs : List Level} (hu : baseLevels us) (hv : baseLevels vs)
    (h : us.length = vs.length) : us = vs := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all
  | cons u us ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      cases u <;> try contradiction
      cases v <;> try contradiction
      exact congrArg (Level.zero :: ·) (ih hu hv (Nat.succ.inj h))

theorem same_eq {e f : Expr} {n : Nat} (h : small n e) (hf : small n f)
    (g : same e f) : e = f := by
  induction n generalizing e f with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case app a b =>
      cases f <;> try contradiction
      simp only [small, same, Bool.and_eq_true] at h hf g
      rw [ih h.1 hf.1 g.1, ih h.2 hf.2 g.2]
    case const =>
      cases f <;> try contradiction
      simp only [same, Bool.and_eq_true, beq_iff_eq] at g
      rw [g.1, baseLevels_eq (by exact h) (by exact hf) g.2]
    case lit l =>
      cases l <;> cases f <;> try contradiction
      all_goals
        rename_i r
        cases r <;> try contradiction
        simp only [same, beq_iff_eq] at g
        rw [g]

instance : LawfulBEq ClosedArg where
  eq_of_beq := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ he
    cases same_eq ha hb he
    rfl
  rfl := by intro a; exact same_refl a.ok

instance : LawfulBEq TreeArg where
  eq_of_beq := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact fun h => Quotient.sound ((sameTree_iff a b).mp h)
  rfl := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => exact (sameTree_iff a a).mpr ⟨rfl, rfl⟩

instance : LawfulBEq CallTerm where
  eq_of_beq := by
    intro x y he
    induction x generalizing y <;> cases y <;> try contradiction
    · exact congrArg CallTerm.ref (beq_iff_eq.mp he)
    · exact congrArg CallTerm.var (beq_iff_eq.mp he)
    · rename_i _ _ ihf ihx _ _
      obtain ⟨hf, hx⟩ := Bool.and_eq_true _ _ |>.mp he
      rw [ihf hf, ihx hx]
    · rename_i _ ih _
      exact congrArg CallTerm.lam (ih he)
    · obtain ⟨hn, hu⟩ := Bool.and_eq_true _ _ |>.mp he
      rw [beq_iff_eq.mp hn, beq_iff_eq.mp hu]
    · exact congrArg CallTerm.nat (beq_iff_eq.mp he)
    · exact congrArg CallTerm.closed (beq_iff_eq.mp he)
    · exact congrArg CallTerm.tree (beq_iff_eq.mp he)
  rfl := by
    intro x
    induction x with
    | ref i | var i | nat i | closed i | tree i => exact beq_self_eq_true i
    | app f x ihf ihx => exact Bool.and_eq_true _ _ |>.mpr ⟨ihf, ihx⟩
    | lam _ ih => exact ih
    | const n k => exact Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true n, beq_self_eq_true k⟩

theorem beq_key (x y : Key) : (x == y) = x.same y := by
  cases x <;> cases y <;> rfl

instance : LawfulBEq Key where
  eq_of_beq := by
    intro x y he
    induction x generalizing y <;> cases y <;> try contradiction
    · exact congrArg Key.fresh (beq_iff_eq.mp he)
    · exact congrArg Key.recent (beq_iff_eq.mp he)
    · rename_i e h f hf
      cases same_eq h hf he
      rfl
    · rename_i e h x ih f hf y
      change (matchesExpr e f h && x.same y) = true at he
      obtain ⟨he, hy⟩ := Bool.and_eq_true _ _ |>.mp he
      cases same_eq h hf he
      cases ih (y := y) ((beq_key _ _).trans hy)
      rfl
    · exact congrArg Key.projected (beq_iff_eq.mp he)
  rfl := by
    intro x
    induction x with
    | fresh i | recent i => exact beq_self_eq_true i
    | fixed e h => exact same_refl h
    | projected t => exact beq_self_eq_true t
    | app f h x ih =>
      change (matchesExpr f f h && x.same x) = true
      rw [← beq_key]
      exact Bool.and_eq_true _ _ |>.mpr ⟨same_refl h, ih⟩

attribute [local instance 5] instDecidableEqOfLawfulBEq

theorem local?_eq {α : Type} (locals : Array α) (i : Nat) :
    local? locals i = if i < locals.size then locals[locals.size - 1 - i]? else none := by
  unfold local?
  split
  · rw [Array.getElem?_eq_getElem (by omega)]
  · rfl

theorem slot_lt {size : Nat} (key : Key) (h : 0 < size) : slot size key < size := by
  cases key with
  | fresh k =>
    have hw : window size < size - reservedSlots size := by
      unfold window reservedSlots
      unfold recentSlots initialSlots fixedSlots
      split <;> omega
    have hd : 0 < dynamicSlots size := Nat.sub_pos_of_lt hw
    have hm := Nat.mod_lt k hd
    by_cases hk : k < dynamicSlots size <;>
      simp only [slot, hk, ↓reduceIte] <;> split <;> unfold dynamicSlots at * <;> omega
  | recent k =>
    have hm := UInt32.toNat_mod_lt k.toUInt32 (by decide : 0 < recentSlots)
    simp only [slot]
    split
    · have hp : 0 < size - reservedSlots size := by unfold reservedSlots; omega
      have := Nat.mod_lt k hp
      omega
    · rename_i hw
      unfold window at hw
      split at hw
      · unfold reservedSlots; unfold recentSlots initialSlots at *; omega
      · contradiction
  | app | projected =>
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < max 1 (applicationSlots size)))
      (by unfold applicationSlots reservedSlots; omega)
  | fixed e _ =>
    simp only [slot, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i h
      have := Nat.mod_lt e.hash.toUInt32.toNat h.2
      unfold reservedSlots at *
      omega
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < max 1 (applicationSlots size)))
        (by unfold applicationSlots reservedSlots; omega)

theorem Value.get_box (size : Nat) (k i : Key) (v : Value) (h : ¬direct size i v) :
    (box i v).get size k = if k = i then some v else none := by
  cases i with
  | fresh j =>
    by_cases he : k = .fresh j <;> simp [box, get, he, h]
  | _ => simp [box, get]

theorem direct_inj (size : Nat) (i j : Key) (v : Value) (hi : direct size i v)
    (hj : direct size j v) (he : slot size i = slot size j) : i = j := by
  cases v <;> try contradiction
  all_goals
    cases i <;> cases j <;> try contradiction
    simp only [direct, decide_eq_true_eq] at hi hj
    simp only [slot, ite_eq_left hi, ite_eq_left hj] at he
    congr 1
    split at he <;> split at he <;> omega

theorem Value.get_entry (size : Nat) (k i : Key) (v : Value)
    (he : slot size i = slot size k) :
    (entry size i v).get size k = if k = i then some v else none := by
  unfold entry
  split
  · rename_i hi
    have hk : direct size k v = true ↔ k = i :=
      ⟨fun h => (direct_inj size i k v hi h he).symm, fun h => h ▸ hi⟩
    cases v <;> try contradiction
    all_goals simp only [get, hk]
  · rename_i h
    exact get_box size k i v h

theorem Value.entry_get {size : Nat} {key : Key} {entry v : Value}
    (h : entry.get size key = some v) : entry = Value.entry size key v := by
  cases entry <;> simp only [get, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  case saved i w =>
    split at h <;> try contradiction
    rename_i hp
    cases h
    rw [Value.entry, ite_eq_right (by simp [hp.2]), hp.1]
    rfl
  case recent | fixed | app | projected =>
    split at h <;> try contradiction
    cases h
    subst key
    cases v <;> rfl
  all_goals first | contradiction | split at h <;> simp_all [Value.entry]

theorem lookup_empty (key : Key) (size : Nat) :
    lookup (Array.replicate size .empty) key = none := by
  cases size with
  | zero =>
    simp [lookup]
  | succ size =>
    have h := slot_lt key (Nat.succ_pos size)
    simp [lookup, h]
    rfl

-- Collisions can evict a result but cannot return it for a different binding.
theorem lookup_save (cache : Cache) (key : Key) (v : Value) (other : Key) (h : key ≠ .fresh 0)
    (hs : 0 < cache.size) :
    lookup (save cache key v) other =
      if key = other then some v
      else if slot cache.size key = slot cache.size other then none
      else lookup cache other := by
  have hi := slot_lt key hs
  simp only [save, lookup, beq_iff_eq, h, ↓reduceIte, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds, hi]
  split
  · rename_i he
    change (Value.entry cache.size key v).get cache.size other = _
    rw [Value.get_entry _ _ _ _ he]
    simp only [eq_comm]
  · rename_i hm
    have hne : key ≠ other := fun he => hm (congrArg (slot cache.size) he)
    rw [ite_eq_right hne]

theorem eval_le (ctx : Context) {n : Nat} {a : Action} {v : Value} {r : Nat}
    {cache cache' : Heap ctx}
    {checks : Checks} (h : eval ctx n a cache checks = some (v, r, cache')) : r ≤ n := by
  induction n using Nat.strongRecOn generalizing a cache with
  | ind n ih =>
    cases n with
    | zero => simp [eval] at h
    | succ n =>
      cases a with
      | stuck => simp [eval] at h
      | reduce op slow =>
        rw [eval] at h
        have le := Nat.sub_le n (Graph.invoke ctx op cache.memo n (checks n)).cost
        exact Nat.le_succ_of_le (Nat.le_trans (ih _ (Nat.lt_succ_of_le le) h) le)
      | done w =>
        simp [eval] at h
        exact h.2.1 ▸ Nat.le_succ _
      | eval c args | delay c k =>
        rw [eval] at h
        exact Nat.le_succ_of_le (ih n (Nat.lt_succ_self _) h)
      | force c k =>
        rw [eval] at h
        dsimp only at h
        split at h
        · contradiction
        · split at h
          · rename_i _ _ left _ _ hle
            exact Nat.le_trans (ih left (Nat.lt_succ_of_le hle) h) (Nat.le_succ_of_le hle)
          · contradiction

end Lean.Kernel.Nbe.Machine
