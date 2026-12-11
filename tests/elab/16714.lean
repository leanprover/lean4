import Lean
/-!
# Structure command should check non-subobject parents for metavariables

https://github.com/leanprover/lean4/issues/16714
-/

set_option pp.mvars.anonymous false
set_option warn.sorry false

/-!
This used to give "(kernel) declaration contains metavariables" rather
than reporting that `_` in `A' _` was still a metavariable.
-/
structure A' (m : Type u) where
/--
error: don't know how to synthesize placeholder for argument `m`
context:
R : Type
add : R → R → R
toAdd : Add R := ⋯
⊢ Type _
-/
#guard_msgs in
structure B' (R : Type) extends Add R, A' _ where
-- The `toAdd` projection is generated, but `toA'` is not
/-- info: B'.toAdd {R : Type} (self : B' R) : Add R -/
#guard_msgs in #check B'.toAdd
/-- error: Unknown constant `B'.toA'` -/
#guard_msgs in #check B'.toA'

/-!
Report universe level metavariables with custom error info
-/
/--
error: Failed to infer universe levels for parent `A'`
  A'.{_} (ULift.{_, 0} R)
-/
#guard_msgs in
structure B'' (R : Type) extends Add R, A' (ULift R) where
  x : Nat
/-- info: B''.toAdd {R : Type} (self : B'' R) : Add R -/
#guard_msgs in #check B''.toAdd
/-- error: Unknown constant `B''.toA'` -/
#guard_msgs in #print B''.toA'

/-!
Example from issue https://github.com/leanprover/lean4/issues/16714
modified to simulate a parse error. The original had `(M : )` for the binder.
-/
structure A (M : sorryAx (Sort u) true) where
-- Note that the following does not report errors since `A` has a synthetic sorry,
-- so `B` has a synthetic sorry. This behavior is subject to change.
#guard_msgs in
structure B (R : Type) extends Add R, A R where
-- The `toAdd` projection is generated, but `toA` is not
/-- info: B.toAdd {R : Type} (self : B R) : Add R -/
#guard_msgs in #check B.toAdd
/-- error: Unknown constant `B.toA` -/
#guard_msgs in #check B.toA

/-!
Version with non-synthetic sorry. This one reports the type error in `C R`.
-/
structure C (M : sorryAx (Sort u) false) where
/--
error: Application type mismatch: The argument
  R
has type
  Type
but is expected to have type
  sorry
in the application
  C R
-/
#guard_msgs in
structure D (R : Type) extends Add R, C R where
-- The `toAdd` projection is generated, but `toC` is not
/-- info: D.toAdd {R : Type} (self : D R) : Add R -/
#guard_msgs in #check D.toAdd
/-- error: Unknown constant `D.toC` -/
#guard_msgs in #check D.toC
