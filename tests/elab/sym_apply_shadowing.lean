module

import Lean

/-!
Tests that `sym => apply` resolves local hypotheses before global declarations with the same name,
while respecting qualified names and macro hygiene and retaining polymorphic constant applications.
-/

namespace SymApplyShadowing

theorem shadowed : True := trivial

example (p : Prop) (shadowed : p) : p := by
  sym => apply shadowed

example (p q : Prop) (shadowed : p → q) (hp : p) : q := by
  sym =>
    apply shadowed
    exact hp

example (shadowed : ∀ {α : Type}, (a : α) → a = a) : (0 : Nat) = 0 := by
  sym => apply shadowed

-- Qualification still selects the global declaration.
example (p : Prop) (shadowed : p) : True := by
  sym => apply SymApplyShadowing.shadowed

-- A quotation's reference to the global declaration is not captured by a local hypothesis.
macro "apply_global_shadowed" : grind => `(grind| apply shadowed)

example (p : Prop) (shadowed : p) : True := by
  sym => apply_global_shadowed

-- An antiquoted identifier retains its local resolution.
macro "apply_local_shadowed " h:ident : grind => `(grind| apply $h)

example (p : Prop) (shadowed : p) : p := by
  sym => apply_local_shadowed shadowed

-- Repeated constant applications retain the declaration-name path.
example : (True ∧ True) ∧ True := by
  sym => repeat (first (apply And.intro) (apply True.intro))

-- Each application of a cached declaration instantiates its universes independently.
example : ((0 : Nat) = 0) ∧ (Nat = Nat) := by
  sym =>
    apply And.intro
    all_goals apply Eq.refl

end SymApplyShadowing
