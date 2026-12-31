module

import all PrivateCtor.Defs

/-! `import all` gives access to the full types. -/

example : S := { x := 1, y := (2 : Nat) }
example (s : S) : s.y = s.y := by cases s; rfl
example (s : S) : Nat := match s with | ⟨x, _, _⟩ => x
example (s : S) : s = ⟨s.x, s.y, s.z⟩ := rfl
def Mix.isPriv : Mix → Bool
  | .pub _ => false
  | .priv .. => true

/-- info: true -/
#guard_msgs in
#eval (Mix.make 3).isPriv
