/-!
Regression test for #17091: match equations of an overlapping pattern apply to `match`
alternatives whose types match the motive only after unfolding a definition (here `Formula`).
This used to make `split`, `simp` and the generation of equation lemmas fail or loop.
-/

inductive T where
  | A : T
  | B : T → T → T
  | C : T

def Formula := Nat → Nat
def seq (F1 F2 : Formula) : Formula := fun Q => F1 (F2 Q)

def mkFormula (t : T) : Formula :=
  match t with
  | .A => id
  | .B t1 t2 => seq (mkFormula t1) (mkFormula t2)
  | _ => id

/--
info: mkFormula.eq_3 (t : T) (x_1 : t = T.A → False) (x_2 : ∀ (t1 t2 : T), t = t1.B t2 → False) : mkFormula t = id
-/
#guard_msgs in
#check mkFormula.eq_3

def alwaysTrue (_ : Formula) : Prop := True

example (t : T) : alwaysTrue (mkFormula t) := by
  induction t
  case A =>
    unfold mkFormula
    guard_target =ₛ alwaysTrue id
    trivial
  all_goals trivial

def f (t : T) : Formula :=
  match t with
  | .A => id
  | _ => id

/--
info: f.eq_2 (t : T) (x_1 : t = T.A → False) : f t = id
-/
#guard_msgs in
#check f.eq_2

example (t : T) : f t = id := by
  delta f
  split
  · rfl
  · rfl

example (t : T) (h : t = .A → False) : f t = id := by
  delta f
  simp only [h]
  rfl
