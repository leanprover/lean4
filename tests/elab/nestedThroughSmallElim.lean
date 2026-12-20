import Lean

/-!
Tests nesting a large-eliminating inductive type through an inductive type without large
elimination. The auxiliary recursor for the nested occurrence does not reduce, so `below`, `brecOn`
and the `SizeOf` instance are not generated, but the declaration itself is accepted.
-/

set_option genInjectivity false in
inductive U (α : Sort u) : Sort u where
  | a
  | b (x : α)

inductive Rose : Type where
  | mk : U Rose → Rose

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for n in [``Rose.casesOn, ``Rose.recOn, ``Rose.ctorIdx, ``Rose.noConfusion, ``Rose.mk.inj] do
    unless env.contains n do throwError "missing {n}"
  for n in [`Rose.below, `Rose.brecOn, `Rose.below_1, `Rose.brecOn_1, `Rose._sizeOf_1] do
    if env.contains n then throwError "unexpected {n}"

example (x y : U Rose) (h : Rose.mk x = Rose.mk y) : x = y := by injection h

example (x : U Rose) : Rose.mk x ≠ Rose.mk (U.b (Rose.mk x)) → True := fun _ => trivial

def Rose.inner : Rose → U Rose
  | .mk x => x

example (x : U Rose) : (Rose.mk x).inner = x := rfl

-- `Rose.rec_1` is large-eliminating, but does not reduce on constructors of `U`.
noncomputable def Rose.isA : Rose → Bool :=
  Rose.rec (motive_2 := fun _ => Bool) (fun _ ih => ih) true (fun _ _ => false)

/--
error: Tactic `rfl` failed: The left-hand side
  (Rose.mk U.a).isA
is not definitionally equal to the right-hand side
  true

⊢ (Rose.mk U.a).isA = true
-/
#guard_msgs in
example : (Rose.mk U.a).isA = true := by rfl

set_option genSizeOf false in
inductive Rose' : Type where
  | mk : U Rose' → Rose'

-- Nested through a large-eliminating type first.
inductive Rose₂ : Type where
  | mk : List (U Rose₂) → Rose₂

open Lean Meta in
#eval show MetaM Unit from do
  for n in [`Rose₂.brecOn, `Rose₂._sizeOf_1] do
    if (← getEnv).contains n then throwError "unexpected {n}"

-- Nesting through a large-eliminating type still gets all constructions.
inductive Control : Type where
  | mk : List Control → Control

#guard_msgs (drop info) in #check @Control.brecOn_1
#guard_msgs (drop info) in #check @Control._sizeOf_1
