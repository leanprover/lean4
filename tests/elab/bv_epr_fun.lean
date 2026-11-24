import Std.Tactic.BVDecide

/-!
Tests for the detection of functions between sorts in `bv_decide +epr`.
-/

set_option trace.Meta.Tactic.bv.epr true

-- Functions are detected in nested terms and below quantifiers, `unused` is not part of the
-- problem as no fact mentions it.
/--
error: EPR functions are not supported yet: [f, g]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(1, β)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (1, β)
  [Meta.Tactic.bv.epr] function g over [(1, β)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: ¬P (f (g b))
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P (f x)
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → β) (g : β → α) (unused : α → α) (P : β → Prop)
    (h1 : ∀ x, P (f x)) (h2 : ¬P (f (g b))) : False := by
  bv_normalize +epr
  sorry

-- A function application is only part of the fragment if its result sort has an element.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] predicate Q over [(0, α)]
  [Meta.Tactic.bv.epr] ground fact: Q a
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (f : α → β) (P : β → Prop) (Q : α → Prop) (h1 : P (f a)) (h2 : Q a) :
    False := by
  bv_normalize +epr
  sorry

-- Functions can be applied to and compared with elements of their sorts.
/--
error: EPR functions are not supported yet: [f]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a, b]
  [Meta.Tactic.bv.epr] function f over [(0, α), (0, α)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: ¬f b a = b
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), f x a = x
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a b : α) (f : α → α → α) (h1 : ∀ x, f x a = x) (h2 : f b a ≠ b) : False := by
  bv_normalize +epr
  sorry
