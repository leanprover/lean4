theorem comm : ∀ a b : Nat, a + b = b + a := Nat.add_comm
theorem poly_add.{u} {α : Type u} [Add α] (x : α) : x + x = x + x := rfl
