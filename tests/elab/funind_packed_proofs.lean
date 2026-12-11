/-!
Functional induction for well-founded recursion whose trailing arguments are all proofs. Since
`PSigma` is sort-polymorphic, the packed tail `⟨h, h'⟩` is itself a proof. It should neither show up
as an extra hypothesis nor leave a `PSigma.casesOn` on an auxiliary lemma in the induction
hypothesis.
-/

def f (n i : Nat) (h : i ≤ n) (h' : 0 ≤ i) : Nat :=
  if hi : i < n then f n (i+1) (by omega) (by omega) else 0
termination_by n - i

/--
info: f.induct (n : Nat) (motive : (i : Nat) → i ≤ n → 0 ≤ i → Prop)
  (case1 : ∀ (i : Nat) (h : i ≤ n) (h' : 0 ≤ i) (h_1 : i < n), motive (i + 1) ⋯ ⋯ → motive i h h')
  (case2 : ∀ (i : Nat) (h : i ≤ n) (h' : 0 ≤ i), ¬i < n → motive i h h') (i : Nat) (h : i ≤ n) (h' : 0 ≤ i) :
  motive i h h'
-/
#guard_msgs in
#check f.induct

theorem f_eq_zero (n i : Nat) (h : i ≤ n) (h' : 0 ≤ i) : f n i h h' = 0 := by
  fun_induction f with
  | case1 i h h' hlt ih => exact ih
  | case2 i h h' hlt => rfl
