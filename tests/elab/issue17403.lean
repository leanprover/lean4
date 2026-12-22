/-!
Regression test for #17403: deriving the functional induction principle of a function defined
by well-founded recursion must not unfold auxiliary termination proofs that abstract over the
recursive call. Here the `if` condition contains a recursive call, so the proofs mentioning `h` do,
and unfolded they are much larger as trees than as DAGs.
-/

open Classical in
noncomputable def s (t : Int) : Nat :=
  if t ≤ 0 then 1
  else if h : ∃ t', ∃ _ : t' < t, t' + s t' = t then
    have := h.choose_spec.1
    1 + s h.choose
  else 0
  termination_by t.toNat

/--
info: s.induct (motive : Int → Prop) (case1 : ∀ (x : Int), x ≤ 0 → motive x)
  (case2 :
    ∀ (x : Int) (h : ¬x ≤ 0) (h_1 : ∃ t' x_1, t' + ↑(s t') = x),
      h_1.choose < x → (∀ (t' : Int), t' < x → motive t') → motive ⋯.choose → motive x)
  (case3 : ∀ (x : Int), ¬x ≤ 0 → (¬∃ t' x_1, t' + ↑(s t') = x) → (∀ (t' : Int), t' < x → motive t') → motive x)
  (t : Int) : motive t
-/
#guard_msgs in
#check s.induct
