/-! A module without imports, for the build worker test. -/

def double (n : Nat) : Nat := 2 * n

theorem double_eq (n : Nat) : double n = n + n := by
  simp [double, Nat.two_mul]
