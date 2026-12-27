module

/-!
Test `show_patterns` in `grind` tactic mode (#11996): active and explicitly selected theorems,
local hypotheses, multi-patterns, theorem modifiers, and inspection without instantiation.
-/

set_option warn.sorry false
reset_grind_attrs%

public opaque f : Nat → Nat
public opaque g : Nat → Nat
public opaque p : Nat → Prop
public opaque q : Nat → Prop
public axiom fax : f (x + 1) = g (f x)
public axiom pq : p x → q x

-- Include both newly activated theorems and those used in a previous E-matching round.
/--
trace: [ematch] E-matching patterns
  [thm] fax: [f (#0 + 1)]
  [thm] pq: [p #1]
---
trace: [ematch] E-matching patterns
---
trace: [ematch] E-matching patterns
  [thm] fax: [f (#0 + 1)]
  [thm] pq: [p #1]
-/
#guard_msgs in
example : f (x + 5) = a := by
  grind only [= fax, → pq] =>
    show_patterns
    show_patterns []
    instantiate
    show_patterns
    sorry

-- Explicit inspection must neither activate a theorem nor instantiate it.
/--
trace: [ematch] E-matching patterns
  [thm] fax: [f (#0 + 1)]
---
trace: [ematch] E-matching patterns
-/
#guard_msgs in
example : f (x + 1) = g (f x) := by
  grind only =>
    show_patterns [fax]
    show_patterns
    fail_if_success instantiate
    use [fax]

/--
trace: [ematch] E-matching patterns
---
trace: [ematch] E-matching patterns
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns
    show_patterns []
    sorry

section
attribute [local grind →] pq

-- An unrelated registered theorem is not active merely because it is available to `grind`.
/-- trace: [ematch] E-matching patterns -/
#guard_msgs in
example : f x = a := by
  grind =>
    show_patterns
    sorry
end

/--
trace: [ematch] E-matching patterns
  [thm] #b854 h: [p #1]
  [thm] #b854 h: [q #1]
-/
#guard_msgs in
example (h : ∀ x, p x → q x) (hp : p a) : q a := by
  grind (revert := false) only =>
    show_patterns
    instantiate

/--
trace: [ematch] E-matching patterns
  [thm] #bfb8 h: [p #1]
  [thm] #bfb8 h: [p (f #1)]
  [thm] #bfb8 h: [f #1]
-/
#guard_msgs in
example (h : ∀ x, p x → p (f x)) (hp : p a) : p (f a) := by
  grind (revert := false) only =>
    show_patterns [#bfb8]
    use [#bfb8]

public opaque r : Nat → Nat → Prop
public axiom rtrans {x y z} : r x y → r y z → r x z
grind_pattern rtrans => r x y, r y z

/--
trace: [ematch] E-matching patterns
  [thm] rtrans: [r #4 #3, r #3 #2]
-/
#guard_msgs in
example : r a b → r b c → r a c := by
  grind =>
    show_patterns [usr rtrans]
    instantiate

-- Use the same modifier semantics as `instantiate`, including both equality directions.
/--
trace: [ematch] E-matching patterns
  [thm] fax: [f (#0 + 1)]
  [thm] fax: [g (f #0)]
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns [_=_ fax]
    sorry

public axiom nested : f (f x) = f x

/--
trace: [ematch] E-matching patterns
  [thm] nested: [f #0]
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns [!nested,]
    sorry

public def twice (x : Nat) : Nat := f (f x)

/--
trace: [ematch] E-matching patterns
  [thm] twice.eq_1: [twice #0]
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns [twice]
    sorry

namespace Selected
public axiom pq' : p x → q x
attribute [scoped grind →] pq'
end Selected

/--
trace: [ematch] E-matching patterns
  [thm] Selected.pq': [p #1]
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns [namespace Selected]
    sorry

/-- error: no local theorems -/
#guard_msgs in
example : False := by
  grind only => show_patterns [#abcd]

/-- error: invalid anchor, value is too big -/
#guard_msgs in
example : False := by
  grind only => show_patterns [#10000000000000000]

/-- error: invalid modifier -/
#guard_msgs in
example : False := by
  grind only => show_patterns [cases fax]

/--
error: invalid use of `usr` modifier, `fax` does not have patterns specified with the command `grind_pattern`
-/
#guard_msgs in
example : False := by
  grind only => show_patterns [usr fax]

-- Inspect the explicitly supplied theorem in the original repeated-instantiation regression.
/--
trace: [ematch] E-matching patterns
  [thm] fax: [f (#0 + 1)]
---
error: `instantiate` tactic failed to instantiate new facts

Note: No pattern may match the goal, or every match may already have been instantiated. Use `show_patterns` or `show_patterns [thm₁, ...]` to inspect the patterns, and `set_option trace.grind.ematch.instance true` to see the instances that are generated.
-/
#guard_msgs in
example : f (x + 5) = a := by
  grind only =>
    use [fax]; use [fax]; use [fax]; use [fax]; use [fax]
    show_patterns [fax]
    use [fax]

/-!
Theorems supplied as `grind` parameters are not in the goal's registered theorem map, and their
patterns are selected differently from the patterns `instantiate [thm]` infers. The explicit form
must report the patterns `grind` is actually using, so plain and explicit `show_patterns` agree.
-/

/--
trace: [ematch] E-matching patterns
  [thm] pq: [p #1]
---
trace: [ematch] E-matching patterns
  [thm] pq: [p #1]
---
trace: [ematch] E-matching patterns
  [thm] pq: [p #1]
-/
#guard_msgs in
example (h : p a) : q a := by
  grind only [→ pq] =>
    show_patterns
    show_patterns [pq]
    show_patterns [→ pq]
    sorry

-- A theorem that is not active still has its patterns inferred.
/--
trace: [ematch] E-matching patterns
  [thm] pq: [q #1]
-/
#guard_msgs in
example : False := by
  grind only =>
    show_patterns [pq]
    sorry

public class Foo (α : Type) where
  foo : α → α
public axiom fooAx {α} [Foo α] (x : α) : Foo.foo (Foo.foo x) = Foo.foo x
public instance : Foo Nat := ⟨f⟩

/--
trace: [ematch] E-matching patterns
  [thm] fooAx: [@Foo.foo #2 #1 #0]
---
trace: [ematch] E-matching patterns
  [thm] fooAx: [@Foo.foo #2 #1 #0]
-/
#guard_msgs in
example : Foo.foo (Foo.foo (3 : Nat)) = Foo.foo 3 := by
  grind only [fooAx] =>
    show_patterns
    show_patterns [fooAx]
    instantiate

/--
trace: [ematch] E-matching patterns
  [thm] List.length_append: [@HAppend.hAppend (List #2) (List _) (List _) _ #1 #0]
---
trace: [ematch] E-matching patterns
  [thm] List.length_append: [@HAppend.hAppend (List #2) (List _) (List _) _ #1 #0]
-/
#guard_msgs in
example (xs ys : List (ULift.{3} Nat)) : (xs ++ ys).length = ys.length + xs.length := by
  grind only [List.length_append] =>
    show_patterns
    show_patterns [List.length_append]
    sorry

-- Local theorems are labelled with their anchors, which can be passed back to `show_patterns`.
/--
trace: [ematch] E-matching patterns
  [thm] #b854 h: [p #1]
  [thm] #b854 h: [q #1]
---
trace: [thms] Local theorems
  [thm] #b854 := ∀ (x : Nat), p x → q x
---
trace: [ematch] E-matching patterns
  [thm] #b854 h: [p #1]
  [thm] #b854 h: [q #1]
-/
#guard_msgs in
example (h : ∀ x, p x → q x) (hp : p a) : q a := by
  grind (revert := false) only =>
    show_patterns
    show_local_thms
    show_patterns [#b854]
    instantiate

-- The failure message explains that the matches may all have been instantiated already.
/--
error: `instantiate` tactic failed to instantiate new facts

Note: No pattern may match the goal, or every match may already have been instantiated. Use `show_patterns` or `show_patterns [thm₁, ...]` to inspect the patterns, and `set_option trace.grind.ematch.instance true` to see the instances that are generated.
-/
#guard_msgs in
example : False := by
  grind only [fax] =>
    instantiate only []
