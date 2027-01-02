import PrivateCtor.Use

/-! Non-module files can see all definitions; private names stay inaccessible. -/

example (s t : S) (h : s = t) : s.x = t.x := by cases s; cases t; cases h; rfl

/-- error: Field `y` from structure `S` is private -/
#guard_msgs in
example (s : S) := s.y

/-- info: [20, 218, 100, 1, 5, 12, 1, 5, 6, 5, 3, 2, 1, 22, 9, 3, 8, 8, 258, 0, 4, 14, 11, 1, 103, 4, 107, 8, 3, 17, 8, 4, 3, 5,
  5, 14, 8, 6] -/
#guard_msgs in
#eval results

/-- info: true -/
#guard_msgs in
#eval (default : D) == default
