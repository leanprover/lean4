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

/-!
Such proofs are not traversed, so recursive calls that occur only inside a proof do not give rise
to induction hypotheses.
-/

def g1 (n : Nat) : {m : Nat // m ≤ n} :=
  if h : n = 0 then ⟨0, by omega⟩
  else ⟨n - 1, by have := (g1 (n - 1)).2; omega⟩
termination_by n

/--
info: g1.induct (motive : Nat → Prop) (case1 : motive 0) (case2 : ∀ (x : Nat), ¬x = 0 → motive x) (n : Nat) : motive n
-/
#guard_msgs in
#check g1.induct

/-! If the call also occurs outside the proof, there is an induction hypothesis for it. -/

def g2 (n : Nat) : {m : Nat // m ≤ n} :=
  if h : n = 0 then ⟨0, by omega⟩
  else ⟨(g2 (n - 1)).1, by have := (g2 (n - 1)).2; omega⟩
termination_by n

/--
info: g2.induct (motive : Nat → Prop) (case1 : motive 0) (case2 : ∀ (x : Nat), ¬x = 0 → motive (x - 1) → motive x) (n : Nat) :
  motive n
-/
#guard_msgs in
#check g2.induct

/-!
Nested recursion: the termination proof of the outer call mentions the inner call, so it is
abstracted over the recursive call. Both calls still give induction hypotheses.
-/

def g3 : (n : Nat) → {m : Nat // m ≤ n}
  | 0 => ⟨0, Nat.le_refl 0⟩
  | n + 1 =>
    ⟨(g3 (g3 n).1).1, Nat.le_succ_of_le (Nat.le_trans (g3 (g3 n).1).2 (g3 n).2)⟩
termination_by n => n
decreasing_by
  all_goals first
    | omega
    | rename_i ih; exact Nat.lt_succ_of_le (ih n (by simp_wf)).2

/--
info: g3.induct (motive : Nat → Prop) (case1 : motive 0) (case2 : ∀ (n : Nat), motive n → motive (g3 n).val → motive n.succ)
  (n : Nat) : motive n
-/
#guard_msgs in
#check g3.induct
