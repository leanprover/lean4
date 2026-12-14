/-!
# Delaboration of fvars
-/

/-!
Prints as `a` itself.
-/
/-- info: a : Nat → Nat -/
#guard_msgs in
variable (a : Nat → Nat) in
#check a

/-!
Prints as `a` since `a` elaborates as `@a ?_`.
-/
/-- info: a : Nat → Nat -/
#guard_msgs in
variable (a : {_ : Nat} → Nat → Nat) in
#check a

/-!
Prints as `@a` to block implicit insertion.
-/
/-- info: @a : {x : Nat} → Nat → Nat -/
#guard_msgs in
variable (a : {_ : Nat} → Nat → Nat) in
#check @a

/-!
Elaboration eta expands to do optional argument insertion.
-/
/-- info: fun a_1 => a a_1 : Nat → Nat -/
#guard_msgs in
variable (a : Nat → (_ : Nat := 0) → Nat) in
#check a

/-!
Prints as `@a` to block optional argument insertion.
-/
/-- info: @a : Nat → (x : Nat := 0) → Nat -/
#guard_msgs in
variable (a : Nat → (_ : Nat := 0) → Nat) in
#check @a

/-!
Elaboration eta expands to do tactic argument insertion.
-/
/-- info: fun a_1 => a a_1 0 : Nat → Nat -/
#guard_msgs in
variable (a : Nat → (_ : Nat := by exact 0) → Nat) in
#check a

/-!
Prints as `@a` to block tactic argument insertion.
-/
/-- info: @a : Nat → (x : Nat := by exact 0) → Nat -/
#guard_msgs in
variable (a : Nat → (_ : Nat := by exact 0) → Nat) in
#check @a

/-!
Regression test for issue https://github.com/leanprover/lean4/issues/15035
This used to print as `mk f`.
-/

axiom mk (f : Nat → (x : Nat := 0) → Nat) : Nat

/-- info: mk @f : Nat -/
#guard_msgs in
variable (f : Nat → (x : Nat := 0) → Nat) in
#check mk @f

/-!
Regression test for issue https://github.com/leanprover/lean4/issues/15035
This used to have `S.mk f` instead of `S.mk @f`.
-/
structure S where
  f : Nat → optParam Nat 0 → Nat

/--
info: @S.casesOn : {motive : S → Sort u_1} → (t : S) → ((f : Nat → (a : Nat := 0) → Nat) → motive (S.mk @f)) → motive t
-/
#guard_msgs in
set_option pp.structureInstances false in
#check @S.casesOn
