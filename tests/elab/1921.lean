set_option trustEvalAsAxioms true

@[simp] theorem USize.not_size_le_one : ¬ USize.size ≤ 1 := by cases USize.size_eq <;> simp (config := { decide := true }) [*]

def f := #[true].any id 0 USize.size

-- `native_decide` used to prove `false` here, due to a bug in `Array.anyMUnsafe`.
example : f = true := by native_decide

example : f = true := by simp (config := { decide := true }) [f, Array.any, Array.anyM, Array.anyM.go, List.take_of_length_le, Nat.succ_le_of_lt, USize.size_pos]
