module

@[expose] public section

/-!
The checks of `csimpRequiresProof.lean` under the module system, where theorems are exported
without their proofs.
-/

def one := 1
def bad_one := 2

axiom cheating : False

/--
error: invalid `@[csimp]` theorem `oops₁`: it depends on the axiom `cheating`, but only `propext`, `Quot.sound` and `Classical.choice` are allowed.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] theorem oops₁ : one = bad_one := cheating.elim

/--
error: invalid `@[csimp]` theorem `oops₂`: it is an `unsafe` declaration.

`@[csimp]` theorems must be proofs, because the compiler uses them to replace code that `native_decide` trusts. Use `@[implemented_by]` for an unchecked replacement.
-/
#guard_msgs in
@[csimp] unsafe def oops₂ : one = bad_one := oops₂

def two := 2
def two' := 1 + 1

#guard_msgs in
@[csimp] theorem two_eq : @two = @two' := rfl

def three := 3
def three' := 2 + 1

#guard_msgs in
@[csimp] def three_eq : @three = @three' := rfl
