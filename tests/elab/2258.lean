import Lean

/-! Checks that the kernel does not identify values of unit-like types (#2258), i.e. foralls whose codomains are unit-like types, and (non-recursive) structures whose fields are all either unit-like or propositions. -/

-- Circumvents the elaborator's type-checking so that the kernel checks the `rfl` proofs.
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

/--
error: (kernel) declaration type mismatch, '_example' has type
  ∀ (p q : Foo Nat Unit), q = q
but it is expected to have type
  ∀ (p q : Foo Nat Unit), p = q
-/
#guard_msgs in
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

/--
error: (kernel) declaration type mismatch, '_example' has type
  ∀ (p q : Bar), q = q
but it is expected to have type
  ∀ (p q : Bar), p = q
-/
#guard_msgs in
example (p q : Bar) : p = q :=  by unchecked_rfl

/--
error: (kernel) declaration type mismatch, '_example' has type
  ∀ {α : Sort u_1} (p q : id (α → id Unit)), q = q
but it is expected to have type
  ∀ {α : Sort u_1} (p q : id (α → id Unit)), p = q
-/
#guard_msgs in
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
