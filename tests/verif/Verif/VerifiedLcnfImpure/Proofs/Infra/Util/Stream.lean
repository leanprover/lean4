module

public import Init.Data.Slice.Array.Lemmas
import all Init.Data.Stream

/-! The stream of a subarray, as used by `for x in xs, y in ys` loops for the second collection. -/

@[expose] public section

theorem Subarray.next?_none {α} (b : Subarray α) (h : Std.Stream.next? b = none)
    : b.stop ≤ b.start := by
  simp only [Std.Stream.next?] at h
  split at h
  · cases h
  · omega

theorem Subarray.next?_some
    {α} (b : Subarray α) {a : α} {b' : Subarray α} (h : Std.Stream.next? b = some (a, b'))
    : ∃ h : b.start < b.array.size,
      a = b.array[b.start] ∧ b'.array = b.array ∧ b'.start = b.start + 1 ∧ b'.stop = b.stop := by
  simp only [Std.Stream.next?] at h
  split at h
  · rename_i hlt
    cases h
    exact ⟨Nat.lt_of_lt_of_le hlt b.stop_le_array_size, rfl, rfl, rfl, rfl⟩
  · cases h

theorem Array.toStream_subarray {α} (xs : Array α)
    : (Std.toStream xs : Subarray α).array = xs ∧ (Std.toStream xs : Subarray α).start = 0
      ∧ (Std.toStream xs : Subarray α).stop = xs.size :=
  ⟨Array.array_mkSlice_rii, Array.start_mkSlice_rii, Array.stop_mkSlice_rii (xs := xs)⟩
