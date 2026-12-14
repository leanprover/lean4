module

import Lean
public import Lean.Elab.Term.TermElabM

/-!
Regression tests for `sym => apply`, which caches only declaration-name rules. Reusing tactic syntax must
respect the current local hypotheses, and distinct macro-generated terms must not collide merely
because they have the same synthetic source position. Elaboration can depend on options and on
metavariables in local declarations even when the resulting proof is closed. The comments identify
the invalid reuse exposed by each regression. Compound terms are elaborated on every application.
-/

-- A syntax-only key reuses `h : p` on the second goal, where `apply h` must resolve to `h : q`.
example (p q : Prop) : (p → p) ∧ (q → q) := by
  sym =>
    apply And.intro
    all_goals
      intro h
      apply h

-- Even with equal types, the cached first `h` is absent from the second goal's local context.
-- Reusing that free variable gives an unknown-free-variable error.
example (p : Prop) : (p → p) ∧ (p → p) := by
  sym =>
    apply And.intro
    all_goals
      intro h
      apply h

-- Control: both goals inherit the same `h`.
example (p : Prop) (h : p) : p ∧ p := by
  sym =>
    apply And.intro
    all_goals apply h

-- Control: the closed compound term has the same elaboration in both goals.
example : (True ∨ True) ∧ (True ∨ True) := by
  sym =>
    apply And.intro
    all_goals
      apply (Or.inl : True → True ∨ True)
      exact trivial

elab "cache_test_proof" : term => do
  Lean.logInfo "elaborating cache_test_proof"
  return Lean.mkConst ``True.intro

-- Even a term elaborating to a global constant is elaborated separately for each goal.
/--
info: elaborating cache_test_proof
---
info: elaborating cache_test_proof
-/
#guard_msgs in
example : True ∧ True := by
  sym =>
    apply And.intro
    all_goals apply cache_test_proof

elab "cache_test_term " t:term : term => do
  Lean.logInfo "elaborating cache_test_term"
  Lean.Elab.Term.elabTerm t none

-- Compound terms referring to an inherited hypothesis are also elaborated for each goal.
/--
info: elaborating cache_test_term
---
info: elaborating cache_test_term
-/
#guard_msgs in
example (p : Prop) (h : p) : p ∧ p := by
  sym =>
    apply And.intro
    all_goals apply (cache_test_term h)

-- Controls: each universe works when the term is elaborated independently.
example : (0 : Nat) = 0 := by
  sym => apply (@Eq.refl)

-- The same term also works independently at the larger universe.
example : Nat = Nat := by
  sym => apply (@Eq.refl)

-- Caching the elaborated term's universe metavariable specializes it to the first equality.
-- The second equality needs a different universe, so reusing that specialized rule fails.
example : ((0 : Nat) = 0) ∧ (Nat = Nat) := by
  sym =>
    apply And.intro
    all_goals apply (@Eq.refl)

-- Control: the declaration-name cache stores a universe-polymorphic rule.
example : ((0 : Nat) = 0) ∧ (Nat = Nat) := by
  sym =>
    apply And.intro
    all_goals apply Eq.refl

macro "two_apply" : grind =>
  `(grind| (apply (Or.inl : _ → True ∨ True); apply (fun (_ : 1 = 1) => trivial : 1 = 1 → True)))

-- A source-position key confuses these distinct macro-generated terms. The second application
-- then tries the cached `Or.inl` rule on `True` and fails.
example : True ∨ True := by
  sym =>
    two_apply
    exact rfl

elab "option_sensitive_proof" : term => do
  if (← Lean.getOptions).getBool `pp.universes false then
    return ← Lean.Meta.mkEqRefl (Lean.mkNatLit 0)
  else
    return Lean.mkConst ``True.intro

-- Both applications receive the same syntax object under different options.
macro "apply_under_two_options " t:term : grind =>
  `(grind| (set_option pp.universes false in apply $t; set_option pp.universes true in apply $t))

-- Omitting options from the key reuses `True.intro` for the equality goal, although elaborating
-- the same syntax under the second options object produces a reflexivity proof.
example : True ∧ ((0 : Nat) = 0) := by
  sym =>
    apply And.intro
    apply_under_two_options option_sensitive_proof

theorem withHyp (p : Prop) (_ : p → p ∧ ((0 : Nat) = 0)) : True := trivial

-- Initially `h : ?p`; the first elaboration selects `True.intro`, and applying it assigns ?p := True.
-- The second elaboration must select the equality proof. Reusing the closed `True.intro` fails.
-- Syntax, local-context, and options identities are unchanged, and the cached rule has no
-- metavariables: inspecting only the rule misses this dependency on a local declaration's type.
example : True := by
  sym =>
    apply withHyp
    intro h
    apply And.intro
    all_goals apply (by first
      | guard_hyp h :ₛ True; exact (rfl : (0 : Nat) = 0)
      | exact True.intro)

-- Control: separate syntax forces elaboration to inspect `h` again after ?p is assigned.
example : True := by
  sym =>
    apply withHyp
    intro h
    apply And.intro
    · apply (by first
        | guard_hyp h :ₛ True; exact (rfl : (0 : Nat) = 0)
        | exact True.intro)
    · apply (by first
        | guard_hyp h :ₛ True; exact (rfl : (0 : Nat) = 0)
        | exact True.intro)

theorem withLet (n : Nat) (_ : have x := n; x = 0 ∧ True) : True := trivial

-- Here the local type is the fixed type `Nat`, but the value of `x` is initially ?n.
-- The first elaboration selects the equality proof, whose application assigns ?n := 0.
-- Elaborating again then selects `True.intro`; reusing the closed equality proof fails on `True`.
-- Checking local declaration types alone misses this dependency on a local declaration's value.
example : True := by
  sym =>
    apply withLet
    intro x
    apply And.intro
    all_goals apply (by first
      | guard_hyp x :=ₛ 0; exact True.intro
      | exact (rfl : (0 : Nat) = 0))

-- Control: separate syntax reads the updated value of `x` on the second goal.
example : True := by
  sym =>
    apply withLet
    intro x
    apply And.intro
    · apply (by first
        | guard_hyp x :=ₛ 0; exact True.intro
        | exact (rfl : (0 : Nat) = 0))
    · apply (by first
        | guard_hyp x :=ₛ 0; exact True.intro
        | exact (rfl : (0 : Nat) = 0))
