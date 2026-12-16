/-!
When `simp` meets a `match` that it cannot reduce because a discriminant is a variable, it only
tries the equation theorems of alternatives whose pattern at that position is not a constructor
application (#15754). Here only the equation theorem of the wildcard alternative is tried.
-/

set_option Elab.async false

inductive Op where
  | inc | dbl | neg | nop

def Op.cost (op : Op) (n : Nat) : Nat :=
  match op with
  | .inc => n + 1
  | .dbl => n * 2
  | _ => n

#guard_msgs in
set_option trace.Meta.Tactic.simp.unify true in
example (op : Op) (n : Nat) (h₁ : op ≠ .inc) (h₂ : op ≠ .dbl) : op.cost n = n := by
  simp only [Op.cost.eq_def]

/-!
An inaccessible pattern can reduce once the matcher's parameters are assigned, here `.((3, 4).fst)`
to `3`, so it must not rule out the equation theorem of its alternative.
-/

inductive I (p : Nat × Nat) : Nat → Type where
  | mk : I p p.1

def f (p : Nat × Nat) (n : Nat) (i : I p n) (k : Nat) : Nat :=
  match n, i, k with
  | _, .mk, 0 => 1
  | _, .mk, _ => 2

example (k : Nat) (h : k ≠ 0) : f (3, 4) 3 .mk k = 2 := by
  simp [f.eq_def]
