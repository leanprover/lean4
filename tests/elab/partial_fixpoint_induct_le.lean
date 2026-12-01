/-!
Tests the hypothesis `g ⊑ f` in the fixpoint induction principles (`fixpoint_induct`,
`mutual_fixpoint_induct`, `partial_correctness`, `mutual_partial_correctness`) of definitions by
`partial_fixpoint`: the induction step may assume that the approximation lies below the defined
function, so facts already proved about the function can be used inside a step.
-/

open Lean.Order

namespace Single

def next (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def steps (n : Nat) : Option Nat :=
  if n ≤ 1 then some 0 else do
    let r ← steps (next n)
    return r + 1
partial_fixpoint

/--
info: Single.steps.fixpoint_induct (motive : (Nat → Option Nat) → Prop) (adm : admissible motive)
  (h :
    ∀ (steps' : Nat → Option Nat),
      steps' ⊑ steps →
        motive steps' →
          motive fun n =>
            if n ≤ 1 then some 0
            else do
              let r ← steps' (next n)
              pure (r + 1)) :
  motive steps
-/
#guard_msgs in
#check steps.fixpoint_induct

/--
info: Single.steps.partial_correctness (motive : Nat → Nat → Prop)
  (h :
    ∀ (steps' : Nat → Option Nat),
      (∀ (n r : Nat), steps' n = some r → steps n = some r) →
        (∀ (n r : Nat), steps' n = some r → motive n r) →
          ∀ (n r : Nat),
            (if n ≤ 1 then some 0
                else do
                  let r ← steps' (next n)
                  pure (r + 1)) =
                some r →
              motive n r)
  (n r✝ : Nat) : steps n = some r✝ → motive n r✝
-/
#guard_msgs in
#check steps.partial_correctness

theorem steps_eq_zero_iff : steps n = some r → (r = 0 ↔ n ≤ 1) := by
  apply steps.partial_correctness
  intro g _ ih n r h
  split at h
  · simp_all
  · simp only [bind, Option.bind] at h
    split at h
    · contradiction
    · cases h; simp_all

-- The step cites `steps_eq_zero_iff` at the recursive call, which is possible because the
-- approximation's result agrees with `steps`.
theorem steps_two_le : steps n = some r → 2 ≤ r → 1 < next n := by
  apply steps.partial_correctness
  intro g hle _ih n r h hr
  split at h
  · cases h; omega
  · simp only [bind, Option.bind] at h
    split at h
    · contradiction
    · rename_i r' hr'
      cases h
      have : ¬ next n ≤ 1 := fun h => by
        have := (steps_eq_zero_iff (hle _ _ hr')).mpr h
        omega
      omega

-- A statement about the function itself, proved without strengthening the motive.
theorem steps_pred : steps n = some r → r = 0 ∨ ∃ m, steps m = some (r - 1) := by
  apply steps.partial_correctness
  intro g hle _ih n r h
  split at h
  · simp_all
  · simp only [bind, Option.bind] at h
    split at h
    · contradiction
    · rename_i r' hr'
      cases h
      exact .inr ⟨_, hle _ _ hr'⟩

-- The general principle, with a motive that is not of the partial correctness shape
theorem steps_le : steps ⊑ fun n => if n ≤ 1 then some 0 else (steps (next n)).map (· + 1) := by
  apply steps.fixpoint_induct (motive := fun g => g ⊑ fun n => if n ≤ 1 then some 0 else (steps (next n)).map (· + 1))
  · exact admissible_rel_left _
  · intro g hle _ n
    dsimp only
    split
    · exact PartialOrder.rel_refl
    · simp only [bind, Option.bind, Option.map]
      cases h : g (next n) with
      | none => exact FlatOrder.rel.bot
      | some v => rw [Option.eq_some_of_rel (hle _) h]; exact PartialOrder.rel_refl

end Single

namespace Mutual

mutual
def isEven (n : Nat) : Option Bool :=
  if n = 0 then some true else isOdd (n - 1)
partial_fixpoint
def isOdd (n : Nat) : Option Bool :=
  if n = 0 then some false else isEven (n - 1)
partial_fixpoint
end

/--
info: Mutual.isEven.mutual_fixpoint_induct (motive_1 motive_2 : (Nat → Option Bool) → Prop) (adm_1 : admissible motive_1)
  (adm_2 : admissible motive_2)
  (h_1 :
    ∀ (isOdd' : Nat → Option Bool),
      isOdd' ⊑ isOdd → motive_2 isOdd' → motive_1 fun n => if n = 0 then some true else isOdd' (n - 1))
  (h_2 :
    ∀ (isEven' : Nat → Option Bool),
      isEven' ⊑ isEven → motive_1 isEven' → motive_2 fun n => if n = 0 then some false else isEven' (n - 1)) :
  motive_1 isEven ∧ motive_2 isOdd
-/
#guard_msgs in
#check isEven.mutual_fixpoint_induct

/--
info: Mutual.isEven.fixpoint_induct (motive_1 motive_2 : (Nat → Option Bool) → Prop) (adm_1 : admissible motive_1)
  (adm_2 : admissible motive_2)
  (h_1 :
    ∀ (isOdd' : Nat → Option Bool),
      isOdd' ⊑ isOdd → motive_2 isOdd' → motive_1 fun n => if n = 0 then some true else isOdd' (n - 1))
  (h_2 :
    ∀ (isEven' : Nat → Option Bool),
      isEven' ⊑ isEven → motive_1 isEven' → motive_2 fun n => if n = 0 then some false else isEven' (n - 1)) :
  motive_1 isEven
-/
#guard_msgs in
#check isEven.fixpoint_induct

/--
info: Mutual.isOdd.fixpoint_induct (motive_1 motive_2 : (Nat → Option Bool) → Prop) (adm_1 : admissible motive_1)
  (adm_2 : admissible motive_2)
  (h_1 :
    ∀ (isOdd' : Nat → Option Bool),
      isOdd' ⊑ isOdd → motive_2 isOdd' → motive_1 fun n => if n = 0 then some true else isOdd' (n - 1))
  (h_2 :
    ∀ (isEven' : Nat → Option Bool),
      isEven' ⊑ isEven → motive_1 isEven' → motive_2 fun n => if n = 0 then some false else isEven' (n - 1)) :
  motive_2 isOdd
-/
#guard_msgs in
#check isOdd.fixpoint_induct

/--
info: Mutual.isEven.mutual_partial_correctness (motive_1 motive_2 : Nat → Bool → Prop)
  (h_1 :
    ∀ (isOdd' : Nat → Option Bool),
      (∀ (n : Nat) (r : Bool), isOdd' n = some r → isOdd n = some r) →
        (∀ (n : Nat) (r : Bool), isOdd' n = some r → motive_2 n r) →
          ∀ (n : Nat) (r : Bool), (if n = 0 then some true else isOdd' (n - 1)) = some r → motive_1 n r)
  (h_2 :
    ∀ (isEven' : Nat → Option Bool),
      (∀ (n : Nat) (r : Bool), isEven' n = some r → isEven n = some r) →
        (∀ (n : Nat) (r : Bool), isEven' n = some r → motive_1 n r) →
          ∀ (n : Nat) (r : Bool), (if n = 0 then some false else isEven' (n - 1)) = some r → motive_2 n r) :
  (∀ (n : Nat) (r : Bool), isEven n = some r → motive_1 n r) ∧ ∀ (n : Nat) (r : Bool), isOdd n = some r → motive_2 n r
-/
#guard_msgs in
#check isEven.mutual_partial_correctness

/--
info: Mutual.isEven.partial_correctness (motive_1 motive_2 : Nat → Bool → Prop)
  (h_1 :
    ∀ (isOdd' : Nat → Option Bool),
      (∀ (n : Nat) (r : Bool), isOdd' n = some r → isOdd n = some r) →
        (∀ (n : Nat) (r : Bool), isOdd' n = some r → motive_2 n r) →
          ∀ (n : Nat) (r : Bool), (if n = 0 then some true else isOdd' (n - 1)) = some r → motive_1 n r)
  (h_2 :
    ∀ (isEven' : Nat → Option Bool),
      (∀ (n : Nat) (r : Bool), isEven' n = some r → isEven n = some r) →
        (∀ (n : Nat) (r : Bool), isEven' n = some r → motive_1 n r) →
          ∀ (n : Nat) (r : Bool), (if n = 0 then some false else isEven' (n - 1)) = some r → motive_2 n r)
  (n : Nat) (r✝ : Bool) : isEven n = some r✝ → motive_1 n r✝
-/
#guard_msgs in
#check isEven.partial_correctness

/-- error: Unknown constant `Mutual.isOdd.partial_correctness` -/
#guard_msgs in
#check isOdd.partial_correctness

-- The steps use only the agreement of the approximations with the functions, not the IH.
theorem isEven_isOdd_succ :
    (∀ n r, isEven n = some r → isOdd (n + 1) = some r) ∧
    (∀ n r, isOdd n = some r → isEven (n + 1) = some r) := by
  apply isEven.mutual_partial_correctness
  · intro g hle _ih n r h
    rw [isOdd]
    split at h
    · simp_all [isEven]
    · simp only [Nat.add_one_sub_one, Nat.add_one_ne_zero, ↓reduceIte, isEven, *]
      exact hle _ _ h
  · intro g hle _ih n r h
    rw [isEven]
    split at h
    · simp_all [isOdd]
    · simp only [Nat.add_one_sub_one, Nat.add_one_ne_zero, ↓reduceIte, isOdd, *]
      exact hle _ _ h

end Mutual

namespace General

-- A tail-recursive function, using a flat order on `Nat`
def search (p : Nat → Bool) (n : Nat) : Nat :=
  if p n then n else search p (n + 1)
partial_fixpoint

/--
info: General.search.fixpoint_induct (p : Nat → Bool) (motive : (Nat → Nat) → Prop) (adm : admissible motive)
  (h :
    ∀ (search' : Nat → Nat),
      search' ⊑ search p → motive search' → motive fun n => if p n = true then n else search' (n + 1)) :
  motive (search p)
-/
#guard_msgs in
#check search.fixpoint_induct

end General

namespace FixedParams

-- Fixed parameters after varying ones, and more than one varying parameter
mutual
def a (m n : Nat) (b : Bool) : Option Nat :=
  if b then a m (n + 1) b else c m m (n + m) b
partial_fixpoint
def c (m k n : Nat) (b : Bool) : Option Nat :=
  if b then c m k n b else a m k b
partial_fixpoint
end

/--
info: FixedParams.a.mutual_partial_correctness (m : Nat) (b : Bool) (motive_1 : Nat → Nat → Prop)
  (motive_2 : Nat → Nat → Nat → Prop)
  (h_1 :
    ∀ (a' : Nat → Option Nat) (c' : Nat → Nat → Option Nat),
      (∀ (n r : Nat), a' n = some r → a m n b = some r) →
        (∀ (k n r : Nat), c' k n = some r → c m k n b = some r) →
          (∀ (n r : Nat), a' n = some r → motive_1 n r) →
            (∀ (k n r : Nat), c' k n = some r → motive_2 k n r) →
              ∀ (n r : Nat), (if b = true then a' (n + 1) else c' m (n + m)) = some r → motive_1 n r)
  (h_2 :
    ∀ (a' : Nat → Option Nat) (c' : Nat → Nat → Option Nat),
      (∀ (n r : Nat), a' n = some r → a m n b = some r) →
        (∀ (k n r : Nat), c' k n = some r → c m k n b = some r) →
          (∀ (n r : Nat), a' n = some r → motive_1 n r) →
            (∀ (k n r : Nat), c' k n = some r → motive_2 k n r) →
              ∀ (k n r : Nat), (if b = true then c' k n else a' k) = some r → motive_2 k n r) :
  (∀ (n r : Nat), a m n b = some r → motive_1 n r) ∧ ∀ (k n r : Nat), c m k n b = some r → motive_2 k n r
-/
#guard_msgs in
#check a.mutual_partial_correctness

theorem a_c (m : Nat) (b : Bool) :
    (∀ n r, a m n b = some r → b = false → c m m (n + m) b = some r) ∧
    (∀ k n r, c m k n b = some r → b = false → a m k b = some r) := by
  apply a.mutual_partial_correctness m b
  · intro _ _ _ hc _ _ n r h hb
    subst hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact hc _ _ _ h
  · intro _ _ ha _ _ _ k n r h hb
    subst hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ha _ _ h

end FixedParams
