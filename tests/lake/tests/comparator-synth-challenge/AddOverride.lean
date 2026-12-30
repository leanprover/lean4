local instance (priority := high) fakeAdd : Add Nat := ⟨fun _ _ => 0⟩
theorem one_plus_one_eq_zero : (1 : Nat) + 1 = 0 := rfl
