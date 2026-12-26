module

/-!
Test clearing several hypotheses together, including dependencies within the group,
dependencies from the rest of the goal, and local instances.
-/

/--
trace: z : Nat
⊢ Nat
-/
#guard_msgs in
example (x z : Nat) (_h : x = z) : Nat := by
  let y := x + z
  clear x y _h
  trace_state
  exact z

-- Only the type of a `have` declaration matters inside the proof.
example (x y : Nat) : Nat := by
  have z := x + y
  clear x y
  exact z

example (α β : Type) [_a : Inhabited α] [Inhabited β] (_x : Nat) : β := by
  clear _a _x
  fail_if_success have : Inhabited α := inferInstance
  exact default

example (x : Nat) : Nat := by
  fail_if_success clear x x
  exact x

-- An unassigned witness may still use the variables in its context.
example (_x _y : Nat) : ∃ n : Nat, n = 0 := by
  refine ⟨?w, ?h⟩
  case' h => fail_if_success clear _x _y
  case w => exact 0
  clear _x _y
  rfl

/--
error: Tactic `clear` failed: variable 'h' depends on 'y'

x y : Nat
h : x = y
⊢ True
-/
#guard_msgs in
example (x y : Nat) (h : x = y) (z : Nat) : True := by
  clear y z x

/--
error: Tactic `clear` failed: variable 'z' depends on 'x'

x : Nat
z : Nat := x + 1
⊢ True
-/
#guard_msgs in
example (x y : Nat) : True := by
  let z := x + 1
  clear x y

/--
error: Tactic `clear` failed: target depends on 'x'

x : Nat
⊢ x = x
-/
#guard_msgs in
example (x y : Nat) : x = x := by
  clear y x
