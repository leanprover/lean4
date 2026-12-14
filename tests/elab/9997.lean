/-!
# `symm` should handle typeclass arguments

https://github.com/leanprover/lean4/issues/9997
-/

/-!
In this example, it used to be that the `example` would have the
"(kernel) declaration has metavariables" error.
-/

axiom Foo : Prop
attribute [class] Foo

axiom R : Nat → Nat → Prop
@[symm]
axiom R.symm [Foo] {n m} : R n m → R m n

example [Foo] {n m} (h : R n m) : R m n := by
  symm
  exact h

example [Foo] {n m} (h : R n m) : R m n := by
  symm at h
  exact h


/-!
Has a tactic error if it's not able to synthesize the instance.
-/

/--
error: Cannot apply symmetry lemma `R.symm`: failed to synthesize
  Foo

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example {n m} (h : R n m) : R m n := by
  symm

/--
error: Cannot apply symmetry lemma `R.symm`: failed to synthesize
  Foo

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example {n m} (h : R n m) : R m n := by
  symm at h

/--
Multiple errors if there are multiple applicable symm lemmas.
(In future: might choose to show one error and present user with full list of symm lemmas attempted.)
-/
@[symm]
axiom R.symm' [Foo] {n m} : R n m → R m n

/--
error: Cannot apply symmetry lemma `R.symm`: failed to synthesize
  Foo

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

Cannot apply symmetry lemma `R.symm'`: failed to synthesize
  Foo

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example {n m} (h : R n m) : R m n := by
  symm
