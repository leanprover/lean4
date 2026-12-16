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
