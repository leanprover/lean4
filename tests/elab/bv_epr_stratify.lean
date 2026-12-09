import Std.Tactic.BVDecide

/-!
Tests for the stratification of `bv_decide +epr`: the functions of an EPR problem may not form
cycles between its sorts. With `-eprRepairStratification` such problems are rejected, otherwise facts
are dropped until the problem is stratified.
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
  bv_normalize +epr -eprRepairStratification
  sorry

-- Every cyclic component is reported.
/--
error: EPR problem is not stratified
functions form a cycle between the sorts [(0, α)]:
  f over [(0, α)] to (0, α) in [∀ (x : α) (y : β), P x y → P (f x) (g y)]
functions form a cycle between the sorts [(1, β)]:
  g over [(1, β)] to (1, β) in [∀ (x : α) (y : β), P x y → P (f x) (g y)]
---
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α), (1, β)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (0, α)
  [Meta.Tactic.bv.epr] function g over [(1, β)] to (1, β)
  [Meta.Tactic.bv.epr] ground fact: P a b
  [Meta.Tactic.bv.epr] quantified fact [0, 1] : ∀ (x : α) (y : β), P x y → P (f x) (g y)
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → α) (g : β → β) (P : α → β → Prop)
    (h1 : ∀ x y, P x y → P (f x) (g y)) (h2 : P a b) : False := by
  bv_normalize +epr -eprRepairStratification
  sorry

-- Sort inference splits `α` into the classes of `a` and `b`, which breaks the cycle of `f`.
/--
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

-- The fact with the self-loop is dropped.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] ground fact: ¬P (f a)
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P x → P (f x)
[Meta.Tactic.bv.epr] Cutting functions [f] to stratify the problem
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ¬P (f a)
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (x : α), P x → P (f x)
-/
#guard_msgs (error, trace, drop warning) in
example (α : Type) (a : α) (f : α → α) (P : α → Prop) (h1 : ∀ x, P x → P (f x)) (h2 : P a)
    (h3 : ¬P (f a)) : False := by
  bv_normalize +epr
  sorry

-- `f` occurs in more facts than `g`, so the edge of `g` is cut.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(1, β)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (1, β)
  [Meta.Tactic.bv.epr] function g over [(1, β)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: ¬P (f (g b))
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P (f x)
[Meta.Tactic.bv.epr] Cutting functions [g] to stratify the problem
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ¬P (f (g b))
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → β) (g : β → α) (P : β → Prop)
    (h1 : ∀ x, P (f x)) (h2 : ¬P (f (g b))) : False := by
  bv_normalize +epr
  sorry

-- Functions with a self-loop are always cut, so their other edges do not make the heuristic cut `h`.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] predicate Q over [(1, β)]
  [Meta.Tactic.bv.epr] function f over [(0, α), (1, β)] to (0, α)
  [Meta.Tactic.bv.epr] function h over [(0, α)] to (1, β)
  [Meta.Tactic.bv.epr] ground fact: ¬Q (h a)
  [Meta.Tactic.bv.epr] quantified fact [0, 1] : ∀ (x : α) (y : β), P (f x y)
  [Meta.Tactic.bv.epr] quantified fact [0, 1] : ∀ (x : α) (y : β), ¬P (f x y) ∨ Q y
  [Meta.Tactic.bv.epr] quantified fact [1] : ∀ (y : β), P (f a y)
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), Q (h x)
[Meta.Tactic.bv.epr] Cutting functions [f] to stratify the problem
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (x : α) (y : β), P (f x y)
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (x : α) (y : β), ¬P (f x y) ∨ Q y
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (y : β), P (f a y)
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → β → α) (h : α → β) (P : α → Prop) (Q : β → Prop)
    (h1 : ∀ x y, P (f x y)) (h2 : ∀ x y, ¬P (f x y) ∨ Q y) (h3 : ∀ y, P (f a y))
    (h4 : ∀ x, Q (h x)) (h5 : ¬Q (h a)) : False := by
  bv_normalize +epr
  sorry

set_option trace.Meta.Tactic.bv.epr false in
example (α β : Type) (a : α) (b : β) (f : α → β → α) (h : α → β) (P : α → Prop) (Q : β → Prop)
    (h1 : ∀ x y, P (f x y)) (h2 : ∀ x y, ¬P (f x y) ∨ Q y) (h3 : ∀ y, P (f a y))
    (h4 : ∀ x, Q (h x)) (h5 : ¬Q (h a)) : False := by
  epr

-- The edges of every cyclic component are cut.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] predicate P over [(0, α), (1, β)]
  [Meta.Tactic.bv.epr] predicate Q over [(0, α)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (0, α)
  [Meta.Tactic.bv.epr] function g over [(1, β)] to (1, β)
  [Meta.Tactic.bv.epr] ground fact: P a b
  [Meta.Tactic.bv.epr] ground fact: Q a
  [Meta.Tactic.bv.epr] quantified fact [0, 1] : ∀ (x : α) (y : β), P x y → P (f x) (g y)
[Meta.Tactic.bv.epr] Cutting functions [f, g] to stratify the problem
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (x : α) (y : β), P x y → P (f x) (g y)
-/
#guard_msgs (error, trace, drop warning) in
example (α β : Type) (a : α) (b : β) (f : α → α) (g : β → β) (P : α → β → Prop) (Q : α → Prop)
    (h1 : ∀ x y, P x y → P (f x) (g y)) (h2 : P a b) (h3 : Q a) : False := by
  bv_normalize +epr
  sorry

-- The heuristic only cuts the edge from `γ` back to `α` and keeps the rest of the cycle.
/--
trace: [Meta.Tactic.bv.epr] ✅️ Detected EPR problem
  [Meta.Tactic.bv.epr] sort 0 : α with elements [a]
  [Meta.Tactic.bv.epr] sort 1 : β with elements [b]
  [Meta.Tactic.bv.epr] sort 2 : γ with elements [c]
  [Meta.Tactic.bv.epr] predicate P over [(0, α)]
  [Meta.Tactic.bv.epr] predicate Q over [(1, β)]
  [Meta.Tactic.bv.epr] predicate R over [(2, γ)]
  [Meta.Tactic.bv.epr] function f over [(0, α)] to (1, β)
  [Meta.Tactic.bv.epr] function g over [(1, β)] to (2, γ)
  [Meta.Tactic.bv.epr] function h over [(2, γ)] to (0, α)
  [Meta.Tactic.bv.epr] ground fact: P a
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), P x → Q (f x)
  [Meta.Tactic.bv.epr] quantified fact [1] : ∀ (x : β), Q x → R (g x)
  [Meta.Tactic.bv.epr] quantified fact [2] : ∀ (x : γ), R x → P (h x)
  [Meta.Tactic.bv.epr] quantified fact [0] : ∀ (x : α), ¬R (g (f x))
[Meta.Tactic.bv.epr] Cutting functions [h] to stratify the problem
[Meta.Tactic.bv.epr] Discarding fact to stratify the problem: ∀ (x : γ), R x → P (h x)
-/
#guard_msgs (error, trace, drop warning) in
example (α β γ : Type) (a : α) (b : β) (c : γ) (f : α → β) (g : β → γ) (h : γ → α)
    (P : α → Prop) (Q : β → Prop) (R : γ → Prop) (h1 : ∀ x, P x → Q (f x))
    (h2 : ∀ x, Q x → R (g x)) (h3 : ∀ x, R x → P (h x)) (h4 : ∀ x, ¬R (g (f x))) (h5 : P a) :
    False := by
  bv_normalize +epr
  sorry

-- After dropping the facts that cause the cycle the remaining problem is solved.
set_option trace.Meta.Tactic.bv.epr false in
#guard_msgs (drop warning) in
example (α : Type) (a : α) (f : α → α) (P : α → Prop) (h1 : ∀ x, P x → P (f x)) (h2 : P a)
    (h3 : ∀ x, ¬P x) : False := by
  epr
