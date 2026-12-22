/-!
Tactics that reason about equalities of constructor applications (`simp`, `contradiction`,
`injection`, `cases`, `grind`) and the lazily generated `hinj` theorems must not assume that
`noConfusion` and `ctorIdx` exist. Inductive types that only eliminate into `Prop` do not have
them, and their distinct constructors can even be equal (at universe level `0`).
-/

set_option genInjectivity false in
inductive U (α : Sort u) : Sort u where
  | a
  | b (x : α)

/-- At `Prop`, distinct constructors of `U` are equal by proof irrelevance. -/
example (p : Prop) (hp : p) : U.b hp = U.a := rfl

variable {α β : Sort u} (x y : α) (z : β)

/-! `simp` does not rewrite constructor equalities of `U` to `False`. -/

example (h : U.b x = (U.a : U α) ∧ True) : U.b x = U.a := by simpa using h

/-- error: `simp` made no progress -/
#guard_msgs in
example (h : U.b x = (U.a : U α)) : False := by simp at h

/-! `contradiction` ignores the equality and uses other hypotheses. -/

example (h : U.b x = (U.a : U α)) (p : Prop) (hp : p) (hn : ¬p) : False := by contradiction
example (h : U.b x ≍ (U.a : U α)) (p : Prop) (hp : p) (hn : ¬p) : False := by contradiction

/--
error: Tactic `contradiction` failed

α β : Sort u
x y : α
z : β
h : U.b x = U.a
⊢ False
-/
#guard_msgs in
example (h : U.b x = (U.a : U α)) : False := by contradiction

/-! `injection` and `cases` fail with regular errors. -/

/--
error: Tactic `injection` failed: inductive type `U` only eliminates into `Prop`, so its constructors are not known to be injective or disjoint

α β : Sort u
x y : α
z : β
h : U.b x = U.b y
⊢ x = y
-/
#guard_msgs in
example (h : U.b x = U.b y) : x = y := by injection h

/--
error: Dependent elimination failed: Failed to solve equation
  U.a = U.b x
-/
#guard_msgs in
example (h : U.b x = (U.a : U α)) : False := by cases h

example (h : U.b x = U.b y) : True := by injections; trivial

/-! No heterogeneous injectivity theorem is generated. -/

/-- error: Unknown constant `U.b.hinj` -/
#guard_msgs in
#check U.b.hinj

/-! `grind` does not use constructor disjointness or injectivity for `U`. -/

example (h : U.b x ≍ U.b z) : U.b z ≍ U.b x := by grind
example (h : U.b x ≍ (U.a : U β)) : (U.a : U β) ≍ U.b x := by grind
example (h : U.b x = U.b y) (p q : Prop) (hp : p) (hpq : p → q) : q := by grind
example (h : U.b x = (U.a : U α)) (p q : Prop) (hp : p) (hpq : p → q) : q := by grind

/-- warning: declaration uses `sorry` -/
#guard_msgs in
example (h : U.b x = (U.a : U α)) : False := by
  fail_if_success grind
  sorry

/-! `deriving DecidableEq` does not apply. -/

/-- error: None of the deriving handlers for class `DecidableEq` applied to `V` -/
#guard_msgs in
inductive V : Sort u where
  | a
  | b
deriving DecidableEq

/-- error: None of the deriving handlers for class `DecidableEq` applied to `W` -/
#guard_msgs in
set_option genInjectivity false in
inductive W (α : Sort u) : Sort u where
  | a
  | b (x : α)
deriving DecidableEq
