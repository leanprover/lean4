import Lean

/-!
`@[csimp]` theorems must be proofs that use only the standard axioms, since `native_decide` trusts
the code they produce (issue #7463).
-/

def one := 1
def bad_one := 2

axiom cheating : False

/-! A theorem that uses a non-standard axiom is rejected. -/

/--
error: invalid `@[csimp]` theorem `oops₁`: it depends on the axiom `cheating`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] theorem oops₁ : one = bad_one := cheating.elim

/-! The axiom is found through other theorems. -/

theorem one_eq_bad_one : @one = @bad_one := cheating.elim

/--
error: invalid `@[csimp]` theorem `oops₂`: it depends on the axiom `cheating`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] theorem oops₂ : @one = @bad_one := one_eq_bad_one

/-! `sorry` is rejected too. -/

/--
error: invalid `@[csimp]` theorem `oops₃`: it depends on the axiom `sorryAx`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[csimp] theorem oops₃ : one = bad_one := sorry

/-! An `unsafe` declaration is rejected. -/

/--
error: invalid `@[csimp]` theorem `oops₄`: it is an `unsafe` declaration.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] unsafe def oops₄ : one = bad_one := oops₄

/-! A kernel-`partial` declaration that refers to itself is rejected. -/

open Lean Meta in
run_meta do
  addDecl <| .mutualDefnDecl [{
    name := `oops₅
    levelParams := []
    type := ← mkEq (mkConst ``one) (mkConst ``bad_one)
    value := mkConst `oops₅
    hints := .opaque
    safety := .partial
  }]

/--
error: invalid `@[csimp]` theorem `oops₅`: it is a `partial` declaration.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
run_meta Lean.Compiler.CSimp.add `oops₅ .global

/-! A definition is checked like a theorem. -/

/--
error: invalid `@[csimp]` theorem `oops₆`: it depends on the axiom `cheating`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] def oops₆ : @one = @bad_one := one_eq_bad_one

/-! An `opaque` declaration is rejected. -/

/--
error: invalid `@[csimp]` theorem `oops₉`: it is not a theorem or definition.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] opaque oops₉ : @one = @one := rfl

/-! None of the rejected theorems was registered. -/

open Lean Compiler in
#guard_msgs in
run_meta do
  for n in [`oops₁, `oops₂, `oops₃, `oops₄, `oops₅, `oops₆, `oops₉] do
    assert! !hasCSimpAttribute (← getEnv) n

/-! A proof by `rfl`, or one that uses the standard axioms, is accepted. -/

def two := 2
def two' := 1 + 1

#guard_msgs in
@[csimp] theorem two_eq : @two = @two' := rfl

def three := 3
def three' := 2 + 1

#guard_msgs in
@[csimp] theorem three_eq : @three = @three' := by
  have := Classical.em True
  have : (True = True) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩
  rfl

def four := 4
def four' := 2 + 2

/-! A safe definition with a proof is accepted. -/

#guard_msgs in
@[csimp] def four_eq : @four = @four' := rfl

open Lean Compiler in
#guard_msgs in
run_meta do
  assert! hasCSimpAttribute (← getEnv) ``two_eq
  assert! hasCSimpAttribute (← getEnv) ``three_eq
  assert! hasCSimpAttribute (← getEnv) ``four_eq

/-- info: 'three_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_eq

/-! A proof with an elaboration error only reports that error. -/

/--
error: Type mismatch
  Nat.zero
has type
  Nat
of sort `Type` but is expected to have type
  one = bad_one
of sort `Prop`
-/
#guard_msgs in
@[csimp] theorem oops₇ : one = bad_one := by exact Nat.zero

/-! Two non-standard axioms. -/

axiom cheating' : False

/--
error: invalid `@[csimp]` theorem `oops₈`: it depends on the axioms `cheating` and `cheating'`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] theorem oops₈ : one = bad_one :=
  have := cheating'
  cheating.elim
