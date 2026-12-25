module

/-! # Tests for the "has type ... but is expected to have type" error messages -/

set_option pp.mvars false

/-!
For two expressions in the same sort, the error message only mentions the difference in the type
-/

/--
error: Type mismatch
  false
has type
  Bool
but is expected to have type
  Nat
-/
#guard_msgs in
example : Nat := false

/-!
For two expressions in different sorts, the error message mentions both the sorts and the types
-/

/--
error: Type mismatch
  false
has type
  Bool
of sort `Type` but is expected to have type
  Type
of sort `Type 1`
-/
#guard_msgs in
example : Type := false

/-!
We use `addPPExplicitToExposeDiff` to make sure the types are visually different
(see the test `addPPExplicitToExposeDiff.lean` for more)
-/

/--
error: Type mismatch
  Nat.zero_le 1
has type
  @LE.le Nat instLENat 0 1
but is expected to have type
  @LE.le Nat { le := fun x x_1 => False } 0 1
-/
#guard_msgs in
example : @LE.le Nat ⟨fun _ _ => False⟩ 0 1 := Nat.zero_le 1

/-!
If the sort has metavariables, they are not assigned while checking whether the sorts are equal
-/

/--
error: Application type mismatch: The argument
  IO.println ""
has type
  IO Unit
of sort `Type` but is expected to have type
  Sort _
of sort `Type _` in the application
  Function.const (IO.println "")
-/
#guard_msgs in
example := Function.const (IO.println "")

/-!
If we tried to unfold unexposed constants during type checking, this in mentioned in a note below
-/

public def unexposed := 3

/--
error: Type mismatch
  0
has type
  Fin 3
but is expected to have type
  Fin unexposed

Note: The following definitions were not unfolded because their definition is not exposed:
  unexposed ↦ 1
-/
#guard_msgs in
@[expose]
public def x : Fin unexposed := (0 : Fin 3)
