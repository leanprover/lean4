/-! Tests `refine` in `sym =>` mode: the holes of the term become `sym` goals. -/

set_option sym.debug true

-- named and anonymous holes
theorem r1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sym =>
    refine ⟨?left, ?_⟩
    finish
    finish

-- holes under binders: the new goals have the binders in their local context
theorem r2 : ∀ a b : Nat, a + b = b + a ∧ a ≤ a + b := by
  sym =>
    refine fun a b => ⟨?_, ?_⟩
    finish
    finish

-- holes in `match` alternatives
theorem r3 : ∀ n : Nat, n = 0 ∨ 0 < n := by
  sym =>
    refine fun n => match n with | 0 => ?zero | k + 1 => ?succ
    · apply Or.inl
      finish
    · apply Or.inr
      finish

-- a term without holes closes the goal
theorem r4 (p : Prop) (hp : p) : p := by
  sym =>
    refine hp

-- unsolved `_` is an error, as with `refine`
/--
error: don't know how to synthesize placeholder for argument `right`
context:
p q : Prop
hp : p
hq : q
⊢ q
-/
#guard_msgs in
theorem r5 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sym =>
    refine ⟨hp, _⟩
    finish

-- only available in `sym =>` mode
/-- error: tactic is only available in `sym =>` mode -/
#guard_msgs in
theorem r6 (p : Prop) (hp : p) : p := by
  grind =>
    refine hp
