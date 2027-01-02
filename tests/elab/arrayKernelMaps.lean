/-!
Kernel and `Meta`-level reduction of `Array.mapM` and `Array.mapFinIdxM` (and hence `Array.map`,
`Array.mapIdx`, `Array.mapFinIdx`, `Array.zipIdx`) is linear in the size of the array.

The reference implementations used to index with `as[i]` and `push` in a loop, which is quadratic in
the kernel (it sees `Array α` as a structure around `List α`), and `mapM` was defined by well-founded
recursion, so `decide` could not evaluate it at all.
-/

/-! Large inputs: these hit the kernel's deep-recursion limit before (or, with the limit raised, took
minutes and gigabytes). -/

example : ((List.range 2048).toArray.map (· + 1)).toList.getLast? = some 2048 := by decide +kernel

example : ((List.range 2048).toArray.mapIdx (fun i a => i + a)).toList.getLast? = some 4094 := by
  decide +kernel

example : ((List.range 2048).toArray.zipIdx 1).size = 2048 := by decide +kernel

/-! `Meta`-level `decide` and `rfl` (previously stuck on the well-founded `mapM`). -/

example : (#[1, 2, 3].map (· + 1)).size = 3 := by rfl

example : #[1, 2, 3].map (· + 1) = #[2, 3, 4] := by decide

example : #[1, 2, 3].mapIdx (· + ·) = #[1, 3, 5] := by decide

/-! Symbolic arrays. -/

example (f : Nat → Nat) (a b : Nat) : #[a, b].map f = #[f a, f b] := rfl

example (f : Nat → Nat → Nat) (a b : Nat) : #[a, b].mapIdx f = #[f 0 a, f 1 b] := rfl

example (a b : Nat) : #[a, b].zipIdx = #[(a, 0), (b, 1)] := rfl

/-!
The reference implementation of `mapM` has the same `bind`/`pure` shape as before: one `bind` per
element and one final `pure`. This is visible with a monad that is not lawful.
-/

/-- A state monad whose `bind` also counts how often it is called. Not lawful. -/
structure CountM (α : Type) where
  run : Nat → α × Nat

instance : Monad CountM where
  pure a := ⟨fun n => (a, n)⟩
  bind x f := ⟨fun n => let p := x.run n; (f p.1).run (p.2 + 1)⟩

example : (#[1, 2, 3].mapM (fun a => (pure (a + 1) : CountM Nat))).run 0 = (#[2, 3, 4], 3) := by
  decide +kernel

example : (#[1, 2, 3].mapIdxM (fun i a => (pure (i + a) : CountM Nat))).run 0 = (#[1, 3, 5], 3) := by
  decide +kernel

example : (#[].mapM (fun a : Nat => (pure (a + 1) : CountM Nat))).run 0 = (#[], 0) := by
  decide +kernel

/-! Compiled code still uses the in-place implementation. -/

#guard (#[1, 2, 3].map (· + 1)) == #[2, 3, 4]
#guard ((List.range 100000).toArray.map (· * 2)).size == 100000
#guard (#[10, 20].mapIdx (· + ·)) == #[10, 21]
