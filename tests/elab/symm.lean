import Init.Tactics

set_option autoImplicit true
set_option linter.missingDocs false

-- testing that the attribute is recognized
@[symm] def eq_symm {α : Type} (a b : α) : a = b → b = a := Eq.symm

example (a b : Nat) : a = b → b = a := by intros; symm; assumption
example (a b : Nat) : a = b → True → b = a := by intro h _; symm at h; assumption

def sameParity : Nat → Nat → Prop
  | n, m => n % 2 = m % 2

@[symm] def sameParity_symm (n m : Nat) : sameParity n m → sameParity m n := Eq.symm

example (a b : Nat) : sameParity a b → sameParity b a := by intros; symm; assumption

def MyEq (n m : Nat) := ∃ k, n + k = m ∧ m + k = n

@[symm] theorem MyEq.symm {n m : Nat} (h : MyEq n m) : MyEq m n := by
  rcases h with ⟨k, h1, h2⟩
  exact ⟨k, h2, h1⟩

example {n m : Nat} (h : MyEq n m) : MyEq m n := by
  symm
  assumption

/-!
Testing all the error messages in `symm`
-/

/--
error: Symmetry lemmas only apply to binary relations, not
  False
-/
#guard_msgs in
example : False := by symm

inductive R (a b : Nat)

@[symm] def bad_symm {a b _c : Nat} (h : R a b) : R b a := by cases h

/-- error: Cannot solve for all arguments of symmetry lemma `bad_symm`. -/
#guard_msgs in
example : R 1 2 := by symm

axiom R2 : Nat → Nat → Prop

/--
error: No applicable symmetry lemma found for
  R2 m n

Note: Additional symmetry lemmas can be registered using the `[symm]` attribute
-/
#guard_msgs in
example {n m} (h : R2 n m) : R2 m n := by symm

@[symm] axiom R2.symm [LE Type] {n m} : R2 n m → R2 m n

/--
error: Cannot apply symmetry lemma `R2.symm`: failed to synthesize
  LE Type

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example {n m} (h : R2 n m) : R2 m n := by symm

axiom R3 {_ : Nat} : Nat → Nat → Prop
@[symm] axiom R3.symm1 {a b : Nat} : @R3 1 a b → @R3 1 b a

/--
error: Cannot apply symmetry lemma `R3.symm1`. Goal has type
  @R3 2 10 11
but is expected to have type
  @R3 1 ?b ?a
-/
#guard_msgs in
example : @R3 2 10 11 := by symm
