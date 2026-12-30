/-!
Tests the kernel's cache for unfoldings of definitions. It is shared by the applications that differ
only in the arguments after those that the definition takes, within one declaration.
-/

/-- Takes two arguments, and reduces to a function. -/
def pick (n : Nat) (b : Bool) : Nat → Nat → Nat :=
  match b with
  | true => fun x _ => x + n
  | false => fun _ y => y + n

/-! The same unfolding with different further arguments, and unfoldings at other first arguments. -/

theorem pick_further :
    (pick 1 true 10 20, pick 1 true 30 40, pick 1 true 10 20) = (11, 31, 11) := by
  decide +kernel

theorem pick_first :
    (pick 1 true 10 20, pick 1 false 10 20, pick 2 true 10 20) = (11, 21, 12) := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (pick 1 true 10 20, pick 1 true 30 40) = (11, 11)
is false
-/
#guard_msgs in
theorem pick_bad : (pick 1 true 10 20, pick 1 true 30 40) = (11, 11) := by
  decide +kernel

/-! With further arguments, with exactly those that the definition takes, and with fewer. -/

theorem pick_arity :
    pick 1 true 10 20 = 11 ∧ (pick 1 true = fun x _ => x + 1) ∧ (pick 1 = fun b => pick 1 b) :=
  ⟨rfl, rfl, rfl⟩

/-! The unfolding depends on the universe levels. -/

def sortOf.{u} (_ : Nat) : Nat → Type (u + 1) := fun _ => Type u

theorem sortOf_levels : sortOf.{0} 0 1 = Type ∧ sortOf.{1} 0 1 = Type 1 := ⟨rfl, rfl⟩
