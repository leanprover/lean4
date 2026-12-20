/-!
  # The `linter.blanketSimpArgs` linter

  The left-hand side of `eq_zero` below is the variable `a`, so `simp [eq_zero]` retrieves
  `eq_zero` at every subterm it visits and synthesizes `OfNat` and `Subsingleton` instances at
  each match. Writing `eq_zero (α := α)` or `eq_zero x` synthesizes those instances once instead,
  while elaborating the argument.
-/

-- The test harness runs with `linter.all=false`.
set_option linter.blanketSimpArgs true

theorem eq_zero {α : Type} [OfNat α 0] [Subsingleton α] (a : α) : a = (0 : α) :=
  Subsingleton.elim ..

/--
warning: The left-hand side of this theorem is a variable, so `simp` retrieves the theorem at every visited subterm and synthesizes its instance arguments at each match:
  eq_zero
Fixing the implicit arguments, as in `(α := …)`, or applying the theorem to a term synthesizes those instances once instead, while the theorem is elaborated.

Note: This linter can be disabled with `set_option linter.blanketSimpArgs false`
-/
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp [eq_zero]

-- The suggestion names the theorem's own binder.
theorem eq_zero' {β : Type} [OfNat β 0] [Subsingleton β] (a : β) : a = (0 : β) :=
  Subsingleton.elim ..

/--
warning: The left-hand side of this theorem is a variable, so `simp` retrieves the theorem at every visited subterm and synthesizes its instance arguments at each match:
  eq_zero'
Fixing the implicit arguments, as in `(β := …)`, or applying the theorem to a term synthesizes those instances once instead, while the theorem is elaborated.

Note: This linter can be disabled with `set_option linter.blanketSimpArgs false`
-/
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp [eq_zero']

-- A theorem with hypotheses but no instance arguments is retrieved at every subterm too, and
-- `simp` tries to discharge its hypotheses at each match. `Eq.symm` has no instance arguments.
/--
warning: The left-hand side of this theorem is a variable, so `simp` retrieves the theorem at every visited subterm and tries to discharge its hypotheses at each match:
  Eq.symm
Fixing the left-hand side, as in `(b := …)`, or applying the theorem to proofs of its hypotheses restricts it to the subterms it is meant for. If `simp` does not need the theorem, remove it.

Note: This linter can be disabled with `set_option linter.blanketSimpArgs false`
-/
#guard_msgs in
example (n : Nat) : n + 0 = n := by
  simp [Eq.symm]

-- Applying it to a hypothesis determines the left-hand side.
#guard_msgs in
example (a b : Nat) (h : a = b) : b + 0 = a := by
  simp [Eq.symm h]

-- With both kinds of binder, the warning mentions both.
theorem eq_default_of {α : Type} [Inhabited α] (a : α) (h : a = default) : a = default := h

/--
warning: The left-hand side of this theorem is a variable, so `simp` retrieves the theorem at every visited subterm and synthesizes its instance arguments and tries to discharge its hypotheses at each match:
  eq_default_of
Fixing the implicit arguments, as in `(α := …)`, or applying the theorem to a term synthesizes those instances once instead, while the theorem is elaborated.

Note: This linter can be disabled with `set_option linter.blanketSimpArgs false`
-/
#guard_msgs in
example (n : Nat) : n + 0 = n := by
  simp [eq_default_of]

-- `t <;> simp [...]` elaborates the arguments once per goal, but warns once.
/--
warning: The left-hand side of this theorem is a variable, so `simp` retrieves the theorem at every visited subterm and synthesizes its instance arguments at each match:
  eq_zero
Fixing the implicit arguments, as in `(α := …)`, or applying the theorem to a term synthesizes those instances once instead, while the theorem is elaborated.

Note: This linter can be disabled with `set_option linter.blanketSimpArgs false`
-/
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x y : α) : x = 0 ∧ y = 0 := by
  constructor <;> simp [eq_zero]

-- A `simp` argument that a macro produced is not the user's to edit, so it is not flagged.
macro "simp_eq_zero" : tactic => `(tactic| simp [eq_zero])

#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp_eq_zero

-- Fixing the implicit arguments determines the side conditions once, so the argument is
-- confined to that type.
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp [eq_zero (α := α)]

-- Applying the theorem to a term likewise.
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp [eq_zero x]

-- A left-hand side that is a variable of fixed type only matches subterms of that type, so the
-- instance argument is queried at that one type throughout. Here the key of `ground_inst` is a
-- star, as for `eq_zero`, but the type of `a` is `Nat`, so it is not flagged. (No `Foo 0`
-- instance exists, so `simp` never rewrites with it.)
class Foo (n : Nat) : Prop where
  eq : ∀ a : Nat, a = n

theorem ground_inst [h : Foo 0] (a : Nat) : a = 0 := h.eq a

#guard_msgs in
example (n : Nat) : n + 0 = n := by
  simp [ground_inst]

-- An ordinary rewrite has a head symbol in its key.
#guard_msgs in
example (n : Nat) : id n = n := by
  simp [id_eq]

-- Definitions passed to `simp` are unfolded rather than used as rewrites, so a result type
-- that is a variable, as in `Or.by_cases`, does not make them blanket rewrites.
def fallback {α : Type} [Inhabited α] (_ : Nat) : α := default

#guard_msgs in
example : fallback (α := Nat) 3 = default := by
  simp [fallback]

-- The linter can be turned off.
set_option linter.blanketSimpArgs false in
#guard_msgs in
example {α : Type} [OfNat α 0] [Subsingleton α] (x : α) : x = 0 := by
  simp [eq_zero]
