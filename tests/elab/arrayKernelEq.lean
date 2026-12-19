/-!
`Array.isEqv` (and so `==` on arrays and `decide (xs = ys)`) and `Vector.isEqv` reduce in linear
time in the kernel. They used to index into the underlying list at every step, which is quadratic:
the `n = 2048` checks below ran out of memory.
-/

def xs : Array Nat := (List.range 2048).toArray
def ys : Array Nat := (List.range 2048).toArray
-- Mismatch in the first position, and in the last position.
def zsFirst : Array Nat := (9999 :: List.range' 1 2047).toArray
def zsLast : Array Nat := (List.range 2047 ++ [9999]).toArray

example : (xs == ys) = true := by decide +kernel
example : (xs == zsFirst) = false := by decide +kernel
example : (xs == zsLast) = false := by decide +kernel
example : xs = ys := by decide +kernel
example : xs ≠ zsLast := by decide +kernel

def vs : Vector Nat 2048 := ⟨xs, by decide +kernel⟩
def ws : Vector Nat 2048 := ⟨ys, by decide +kernel⟩
def vsFirst : Vector Nat 2048 := ⟨zsFirst, by decide +kernel⟩
def vsLast : Vector Nat 2048 := ⟨zsLast, by decide +kernel⟩

example : (vs == ws) = true := by decide +kernel
example : (vs == vsFirst) = false := by decide +kernel
example : (vs == vsLast) = false := by decide +kernel
example : vs = ws := by decide +kernel

-- Small cases through the elaborator's `decide`.
example : #[1, 2, 3] = #[1, 2, 3] := by decide
example : (#[1, 2, 3] == #[1, 2, 4]) = false := by decide
example : (#[1, 2] == #[1, 2, 3]) = false := by decide
example : #v[1, 2, 3] ≠ #v[1, 2, 4] := by decide

/-!
Pairs are compared from the last to the first, as the compiled implementation does, so the same
comparisons of partially symbolic arrays reduce by `rfl` as before.
-/
example (a b : Nat) : (#[a, 1] == #[b, 2]) = false := by rfl
example (a b : Nat) : (#[a, 1].isEqv #[b, 2] (· == ·)) = false := by rfl
example (a : Nat) : (#[a, 1] == #[a, 1, 2]) = false := by rfl
example (a b : Nat) : (#v[a, 1] == #v[b, 2]) = false := by rfl
-- Empty and different-length comparisons reduce without inspecting symbolic contents.
example (x y : Vector Nat 0) : (x == y) = true := by rfl
example (x y : Vector Nat 0) : x.isEqv y (fun _ _ => false) = true := by rfl
example : ((#[] : Array Nat) == #[]) = true := by rfl
example (a b c : Nat) : (#[a] == #[b, c]) = false := by rfl
