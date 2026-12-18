/-!
# Kernel reduction of `Array.append`

`++` on arrays has a reference implementation through `List.append`, so `decide +kernel` on
concrete arrays takes linear time. (With the previous reference implementation, a `foldl` of
`push`, the first example below took about 40 seconds.) Compiled code still uses the `push` loop
`Array.appendImpl`, via `@[csimp]`.
-/

def xs : Array Nat := (List.range 2048).toArray
def ys : Array Nat := (List.range 512).toArray

example : (xs ++ ys).size = 2560 := by decide +kernel
example : ((ys ++ xs).toList == List.range 512 ++ List.range 2048) = true := by decide +kernel
example : ((xs ++ #[]).size == 2048) = true := by decide +kernel
example : ((#[] ++ ys).size == 512) = true := by decide +kernel

-- Meta-level evaluation also works.
example : #[1, 2, 3] ++ #[4, 5] = #[1, 2, 3, 4, 5] := by decide
example : #[1, 2, 3] ++ #[4, 5] = #[1, 2, 3, 4, 5] := rfl

-- Symbolic arrays: the right operand is matched first, so appending `#[]` or a singleton
-- still reduces as before.
example (a : Array Nat) : a ++ #[] = a := rfl
example (a : Array Nat) (x : Nat) : a ++ #[x] = a.push x := rfl
example (a : Array Nat) (x y : Nat) : a ++ #[x, y] = ⟨a.toList ++ [x, y]⟩ := rfl

-- Compiled code uses `Array.appendImpl`.
/-- info: #[0, 1, 2, 3, 4] -/
#guard_msgs in
#eval #[0, 1, 2] ++ #[3, 4]

/-- info: 2560 -/
#guard_msgs in
#eval (xs ++ ys).size
