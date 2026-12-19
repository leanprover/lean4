/-!
# Kernel reduction of `Array` builders is linear

`Array.ofFn`, `filter`, `filterMap`, `appendList`, `flatMap`, `flatten`, `zipWith` and `zipWithM`
have reference implementations that go through `Array.toList`, so `decide +kernel` on arrays of a
few thousand elements is fast. Their compiled implementations are the `…Impl` definitions.
-/

def xs : Array Nat := (List.range 2048).toArray

/-! ### Large inputs -/

example : (Array.ofFn (n := 2048) fun i => i.val).toList = List.range 2048 := by decide +kernel
example : (Array.range 2048).size = 2048 := by decide +kernel
example : (Vector.ofFn (n := 2048) fun i => i.val).toArray.size = 2048 := by decide +kernel
example : (Array.range' 5 2048 2).toList.getLast? = some 4099 := by decide +kernel
example : (xs.filter (· % 3 == 0)).size = 683 := by decide +kernel
example : (xs.filter (· % 3 == 0) 100 2000).size = 633 := by decide +kernel
example : (xs.filterMap fun x => if x % 2 == 0 then some (x / 2) else none).toList =
    List.range 1024 := by decide +kernel
example : (xs.filterMap (start := 2000) (stop := 3000) some).size = 48 := by decide +kernel
example : (Array.zipWith (· + ·) xs (List.range 2000).toArray).toList.getLast? = some 3998 := by
  decide +kernel
example : ((Array.zipWithM (m := Option) (fun a b => some (a + b)) xs xs).map Array.size) =
    some 2048 := by decide +kernel
example : (Array.replicate 32 (List.range 64).toArray).flatten.size = 2048 := by decide +kernel
example : (xs.flatMap fun x => #[x, x]).size = 4096 := by decide +kernel
example : (xs ++ List.range 2048).size = 4096 := by decide +kernel

/-! ### Edge cases of `start`/`stop` -/

example : #[1, 2, 3, 4].filter (fun _ => true) 3 1 = #[] := by decide
example : #[1, 2, 3, 4].filter (fun _ => true) 1 10 = #[2, 3, 4] := by decide
example : #[1, 2, 3, 4].filter (fun _ => true) 10 20 = #[] := by decide
example : #[1, 2, 3, 4].filterMap some 2 = #[3, 4] := by decide
example : #[1, 2, 3].zipWith (· + ·) #[10, 20] = #[11, 22] := by decide
example : (#[] : Array Nat).zipWith (· + ·) #[10, 20] = #[] := by decide

/-! ### Symbolic reduction -/

example (a : Array Nat) : a ++ ([] : List Nat) = a := rfl
example (xs : Array Nat) (a : Nat) : xs ++ [a] = xs.push a := rfl
example (f : Fin 2 → Nat) : Array.ofFn f = #[f 0, f 1] := rfl
example (f : Nat → Nat → Nat) (a b c d : Nat) : #[a, b].zipWith f #[c, d] = #[f a c, f b d] := rfl
example (a b : Array Nat) : #[a, b].flatten = ⟨a.toList ++ (b.toList ++ [])⟩ := rfl

/-! ### `zipWithM` performs the same binds as before, also in a non-lawful monad -/

/-- A state monad whose `bind` also counts how often it is called. Not lawful. -/
def CountM (α : Type) := Nat → α × Nat

instance : Monad CountM where
  pure a := fun n => (a, n)
  bind x f := fun n => let (a, n) := x n; f a (n + 1)

example : (Array.zipWithM (m := CountM) (fun a b => pure (a + b)) #[1, 2, 3] #[4, 5] 0) =
    (Array.zipWithMAux (m := CountM) #[1, 2, 3] #[4, 5] (fun a b => pure (a + b)) 0 #[] 0) := by
  decide +kernel
example : (Array.zipWithM (m := CountM) (fun a b => pure (a + b)) #[1, 2, 3] #[4, 5] 0) =
    (#[5, 7], 2) := by decide
