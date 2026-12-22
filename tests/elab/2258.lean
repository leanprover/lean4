import Lean

/-! Checks that the criteria for unit-like types handles all appropriate types, i.e foralls whose codomains are unit-like types, and (non-recursive) structures whose fields are alleither unit-like or propositions.-/

-- The full eta-for-unit criteria is currently only implemented at the kernel level. Until the change also lands in the elaborator, we circumvent the elaborator's type-checking using this macro.
open Lean Meta Elab Tactic in
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

structure Foo (A B: Type) where
    foo : B
    bar : Unit
    baz : True
    barf : A = B

example (p q : Foo Nat Unit) : p = q := by unchecked_rfl

/--
error: (kernel) declaration type mismatch, '_example' has type
  ∀ (p q : Foo Nat Nat), q = q
but it is expected to have type
  ∀ (p q : Foo Nat Nat), p = q
-/
#guard_msgs in
example  (p q : Foo Nat Nat) : p = q :=  by unchecked_rfl

structure Bar : Type where
    bar : True

example (p q : Bar) : p = q :=  by unchecked_rfl

example (p q : id (α → id Unit)) : p = q :=  by unchecked_rfl

structure BoolWrap where
    b : Bool

/--
error: (kernel) declaration type mismatch, '_example' has type
  ∀ (p q : BoolWrap), q = q
but it is expected to have type
  ∀ (p q : BoolWrap), p = q
-/
#guard_msgs in
example (p q : BoolWrap) : p = q := by unchecked_rfl
