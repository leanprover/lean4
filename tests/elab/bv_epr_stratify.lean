import Std.Tactic.BVDecide

/-!
Tests for the stratification check of `bv_decide +epr`: the functions of an EPR problem may not
form cycles between its sorts.
-/

set_option trace.Meta.Tactic.bv.epr true

-- A function from a sort to itself is a cycle.
/--
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, α)]:
  f over [(0, α)] to (0, α) in [¬P (f a), ∀ (x : α), P x → P (f x)]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] ground fact: ¬P (f a)
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P x → P (f x)
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a : α) (f : α → α) (P : α → Prop) (h1 : ∀ x, P x → P (f x)) (h2 : P a)
    (h3 : ¬P (f a)) : False := by
  bv_normalize +epr
  sorry

-- Every cyclic component is reported.
/--
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, β)]:
  g over [(0, β)] to (0, β) in [∀ (x : α) (y : β), P x y → P (f x) (g y)]
functions form a cycle between the sorts [(1, α)]:
  f over [(1, α)] to (1, α) in [∀ (x : α) (y : β), P x y → P (f x) (g y)]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : β with elements [b]
  [Meta.Tactic.bv.epr] sort 1 : α with elements [a]
  [Meta.Tactic.bv.epr] predicate P over [(1, α), (0, β)]
  [Meta.Tactic.bv.epr] function f over [(1, α)] to (1, α)
  [Meta.Tactic.bv.epr] function g over [(0, β)] to (0, β)
  [Meta.Tactic.bv.epr] ground fact: P a b
  [Meta.Tactic.bv.epr] quantified fact [1, 0] : ∀ (x : α) (y : β), P x y → P (f x) (g y)
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → α) (g : β → β) (P : α → β → Prop)
    (h1 : ∀ x y, P x y → P (f x) (g y)) (h2 : P a b) : False := by
  bv_normalize +epr
  sorry

-- Sort inference splits `α` into the classes of `a` and `b`, which breaks the cycle of `f`.
/--
error: EPR functions are not supported yet: [f]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : α with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] predicate Q over [(1, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (1, α)
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] ground fact: ¬Q b
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P x → Q (f x)
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a b : α) (f : α → α) (P Q : α → Prop) (h1 : ∀ x, P x → Q (f x)) (h2 : P a)
    (h3 : ¬Q b) : False := by
  bv_normalize +epr
  sorry
