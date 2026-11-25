import Std.Tactic.BVDecide

/-!
Tests for functions between sorts in `bv_decide +epr`: their detection and how they connect sorts
during sort inference.
-/

set_option trace.Meta.Tactic.bv.epr true

-- Functions are detected in nested terms and below quantifiers, `unused` is not part of the
-- problem as no fact mentions it.
/--
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, β), (1, α)]:
  f over [(1, α)] to (0, β) in [¬P (f (g b)), ∀ (x : α), P (f x)]
  g over [(0, β)] to (1, α) in [¬P (f (g b))]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : β with elements [b]
  [Meta.Tactic.bv.epr] sort 1 : α with elements [a]
  [Meta.Tactic.bv.epr] predicate P over [(0, β)]
  [Meta.Tactic.bv.epr] function f over [(1, α)] to (0, β)
  [Meta.Tactic.bv.epr] function g over [(0, β)] to (1, α)
  [Meta.Tactic.bv.epr] ground fact: ¬P (f (g b))
  [Meta.Tactic.bv.epr] quantified fact [1] : ∀ (x : α), P (f x)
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
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, α)]:
  f over [(0, α), (0, α)] to (0, α) in [¬f b a = b, ∀ (x : α), f x a = x]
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

-- `f` connects the classes of `a` and `b` without merging them, so `α` is split into two sorts.
/--
error: EPR functions are not supported yet: [f]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 5 : α with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] predicate Q over [(5, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (5, α)
  [Meta.Tactic.bv.epr] ground fact: f a = b
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] ground fact: Q b
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a b : α) (f : α → α) (P Q : α → Prop) (h1 : f a = b) (h2 : P a) (h3 : Q b) :
    False := by
  bv_normalize +epr
  sorry

-- A naked quantified variable in a positive equality with a function application prevents
-- splitting.
/--
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, α)]:
  f over [(0, α)] to (0, α) in [∀ (x : α), f x = x]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a, b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] predicate Q over [(0, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] ground fact: Q b
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), f x = x
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a b : α) (f : α → α) (P Q : α → Prop) (h1 : ∀ x, f x = x) (h2 : P a)
    (h3 : Q b) : False := by
  bv_normalize +epr
  sorry
