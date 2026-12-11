/-!
Tests that `PProd` and `PSigma` live in `Sort (max u v)` rather than `Sort (max 1 u v)`, and that
`structure` declarations can be universe polymorphic across `Prop` and `Type _` when
`bootstrap.inductiveCheckResultingUniverse` is disabled.
-/

/-- info: PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v) -/
#guard_msgs in #check PProd

/-- info: PSigma.{u, v} {α : Sort u} (β : α → Sort v) : Sort (max u v) -/
#guard_msgs in #check PSigma

example (p q : Prop) : Prop := PProd p q
example (p : Prop) (q : p → Prop) : Prop := PSigma q
example (α : Type) (β : Type) : Type := PProd α β

/-! Projections out of propositional `PProd`/`PSigma` -/

example (p q : Prop) (h : p ×' q) : p := h.1
example (p q : Prop) (h : p ×' q) : q := h.2
example (p : Prop) (q : p → Prop) (h : (x : p) ×' q x) : q h.1 := h.2

/-! Propositional `PProd`/`PSigma` still have large elimination and eta. -/

example (p q : Prop) (h : p ×' q) : Nat := h.casesOn fun _ _ => 0
example (p q : Prop) (h : p ×' q) : h = ⟨h.1, h.2⟩ := rfl
example (p : Prop) (q : p → Prop) (h : (x : p) ×' q x) : h = ⟨h.1, h.2⟩ := rfl

/-! Sort-polymorphic `structure`s are accepted, even if they don't have eta, and their universe is inferred. -/

--Note: no eta here
structure S1 (α : Sort u) (β : Sort v) : Sort (max u v) where
  f : α → True
  b : β

structure S0 (α : Sort u) (β : Sort v) where
  a : α
  b : β

/-- info: S0.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v) -/
#guard_msgs in
#check S0

/-! ... but accepted when the check is disabled, with projections and large elimination. -/

structure S2 (α : Sort u) (β : Sort v) : Sort (max u v) where
  a : α
  b : β

/-- info: S2.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v) -/
#guard_msgs in #check S2

example (p q : Prop) (h : S2 p q) : q := h.b
example (p q : Prop) (h : S2 p q) : Nat := h.casesOn fun _ _ => 0
example (p q : Prop) (h : S2 p q) : h = ⟨h.a, h.b⟩ := rfl

/-! Structural recursion (via `.below`, built from `PProd`) with a `Prop`-valued motive. -/

theorem Nat.foo_le : (n : Nat) → 0 ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ_of_le (Nat.foo_le n)

/-!
Well-founded recursion packs arguments with `PSigma`. When the trailing arguments are proofs, the
packed tail is itself a proof, which may get abstracted into an auxiliary lemma. This must not
affect termination inference, the unfolding equation, or the shape of the induction principle.
-/

def wfProp (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100) : Nat :=
  if hs : n < 100 then wfProp (n + 1) (by omega) (by omega) else n
termination_by 100 - n

/--
info: wfProp.induct (motive : (n : Nat) → 0 < n → n ≤ 100 → Prop)
  (case1 : ∀ (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100) (h : n < 100), motive (n + 1) ⋯ ⋯ → motive n h1 h2)
  (case2 : ∀ (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100), ¬n < 100 → motive n h1 h2) (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100) :
  motive n h1 h2
-/
#guard_msgs in #check wfProp.induct

/--
info: wfProp.eq_def (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100) : wfProp n h1 h2 = if hs : n < 100 then wfProp (n + 1) ⋯ ⋯ else n
-/
#guard_msgs in #check wfProp.eq_def

theorem wfProp_eq (n : Nat) (h1 : 0 < n) (h2 : n ≤ 100) : wfProp n h1 h2 = 100 := by
  induction n, h1, h2 using wfProp.induct with
  | case1 n h1 h2 h ih => rw [wfProp, dite_eq_left h, ih]
  | case2 n h1 h2 h => rw [wfProp, dite_eq_right h]; omega

/-- Termination inferred by `GuessLex`, with an auto-param proof argument. -/
def wfGuess (b : Nat) (i : Nat) (hs : i % 3 = 0) (_ : 0 ≤ i := by omega) : Nat :=
  if h : i < 100 then wfGuess b (i + 3) (by omega) else b

/-- The unfolding equation of the above also needs `PSigma.casesOn` on proofs to reduce. -/
theorem wfGuess_unfold (b i : Nat) (hs : i % 3 = 0) (hl : 0 ≤ i) :
    wfGuess b i hs hl = if h : i < 100 then wfGuess b (i + 3) (by omega) else b := by
  rw [wfGuess]

/-! Mutual structural recursion over a `Prop`-valued motive packs with `PProd`/`And`. -/

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

mutual
theorem Even.ge : Even n → 0 ≤ n
  | .zero => Nat.le_refl 0
  | .succ h => Nat.le_succ_of_le h.ge
theorem Odd.ge : Odd n → 0 ≤ n
  | .succ h => Nat.le_succ_of_le h.ge
end
