/-!
Checks the `.ilean` references of a file whose identifiers are defined and used across several
commands, including in asynchronously elaborated proofs, `where` declarations and `variable`s.
-/

def foo (n : Nat) : Nat := n + 1

def bar (n : Nat) : Nat := foo n + helper n
where
  helper (m : Nat) : Nat := foo m

theorem foo_pos (n : Nat) : 0 < foo n := by
  simp [foo]

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

set_option maxHeartbeats 1000 in
theorem bar_pos (n : Nat) : 0 < bar n := by
  have := foo_pos n
  simp [bar, bar.helper] at *
  omega

/-- info: 2 -/
#guard_msgs in
#eval foo (bar.helper 0)

structure Point where
  x : Nat
  y : Nat

def Point.sum (p : Point) : Nat := p.x + p.y + foo p.y

-- The binder is elaborated in each of the following commands; its references must not be duplicated.
section
variable [Inhabited Point] (s : Setoid Point)
def refl1 : Prop := s.r default default
def refl2 : Prop := s.r default ⟨0, foo 0⟩
end
