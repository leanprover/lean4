/-!
# Kernel reduction of `Array` folds and searches

The reference implementations of `Array.foldlM`, `Array.foldrM`, `Array.anyM` and `Array.forIn'`
go through `Array.toList`, so reducing them in the kernel (`decide +kernel`, `rfl`) or with `whnf`
(`decide`) takes time linear in the size of the array.
With index-based loops, the examples on 2048 elements below did not finish.
-/

def xs : Array Nat := (List.range 2048).toArray

/-! Large arrays, kernel reduction. -/

example : xs.foldl (· + ·) 0 = 2096128 := by decide +kernel
example : xs.foldr (· + ·) 0 = 2096128 := by decide +kernel
example : xs.sum = 2096128 := by decide +kernel
example : xs.count 7 = 1 := by decide +kernel
example : xs.contains 3000 = false := by decide +kernel
example : xs.contains 3 = true := by decide +kernel
example : xs.elem 2047 = true := by decide +kernel
example : xs.any (· == 2047) = true := by decide +kernel
example : xs.all (· < 2048) = true := by decide +kernel
example : (xs.find? (· == 2000)) = some 2000 := by decide +kernel
example : (Id.run do
    let mut s := 0
    for x in xs do
      s := s + x
    return s) = 2096128 := by decide +kernel

/-! `decide` evaluates `anyM` with `whnf`; it was well-founded recursion before, so this failed. -/

example : #[1, 2, 3].any (· == 2) = true := by decide
example : #[1, 2, 3].contains 4 = false := by decide

/-! Order of evaluation. -/

example : #[1, 2, 3].foldl (fun acc x => acc * 10 + x) 0 = 123 := by decide
example : #[1, 2, 3].foldr (fun x acc => acc * 10 + x) 0 = 321 := by decide

/-! `start` and `stop`. -/

example : #[1, 2, 3, 4].foldl (fun acc x => acc * 10 + x) 0 (start := 1) (stop := 3) = 23 := by decide
example : #[1, 2, 3, 4].foldl (fun acc x => acc * 10 + x) 0 (start := 3) (stop := 1) = 0 := by decide
example : #[1, 2, 3, 4].foldl (fun acc x => acc * 10 + x) 0 (start := 2) (stop := 10) = 34 := by decide
example : #[1, 2, 3, 4].foldl (fun acc x => acc * 10 + x) 0 (start := 7) (stop := 10) = 0 := by decide
example : #[1, 2, 3, 4].foldr (fun x acc => acc * 10 + x) 0 (start := 3) (stop := 1) = 32 := by decide
example : #[1, 2, 3, 4].foldr (fun x acc => acc * 10 + x) 0 (start := 1) (stop := 3) = 0 := by decide
example : #[1, 2, 3, 4].foldr (fun x acc => acc * 10 + x) 0 (start := 10) (stop := 2) = 43 := by decide
example : #[1, 2, 3, 4].foldr (fun x acc => acc * 10 + x) 0 (start := 10) (stop := 7) = 0 := by decide
example : #[1, 2, 3, 4].any (· == 1) (start := 1) = false := by decide
example : #[1, 2, 3, 4].any (· == 4) (stop := 3) = false := by decide
example : #[1, 2, 3, 4].any (· == 3) (start := 2) (stop := 10) = true := by decide
example : #[1, 2, 3, 4].any (fun _ => true) (start := 3) (stop := 1) = false := by decide
example : #[1, 2, 3, 4].any (fun _ => true) (start := 7) (stop := 10) = false := by decide

/-! Symbolic arrays. -/

example (f : Nat → Nat → Nat) (x a b : Nat) : #[a, b].foldl f x = f (f x a) b := rfl
example (f : Nat → Nat → Nat) (x a b : Nat) : #[a, b].foldr f x = f a (f b x) := rfl

/-!
The reference implementations perform exactly one `bind` per visited element, as the compiled
loops do, so they agree for monads that are not lawful. `CountM` counts its `bind`s.
-/

structure CountM (α : Type) where
  run : Nat → α × Nat

instance : Monad CountM where
  pure a := ⟨fun n => (a, n)⟩
  bind x f := ⟨fun n => let (a, n') := x.run n; (f a).run (n' + 1)⟩

example : (#[1, 2, 3].foldlM (m := CountM) (fun s a => pure (s + a)) 0).run 0 = (6, 3) := rfl
example : (#[1, 2, 3].foldrM (m := CountM) (fun a s => pure (s + a)) 0).run 0 = (6, 3) := rfl
example : (#[1, 2, 3].anyM (m := CountM) (fun a => pure (a == 2))).run 0 = (true, 2) := rfl
example : (forIn (m := CountM) #[1, 2, 3] 0 (fun a s => pure (.yield (s + a)))).run 0 = (6, 3) := rfl

/-! The compiled implementations perform the same `bind`s. -/

#guard (#[1, 2, 3].foldlM (m := CountM) (fun s a => pure (s + a)) 0).run 0 == (6, 3)
#guard (#[1, 2, 3].foldrM (m := CountM) (fun a s => pure (s + a)) 0).run 0 == (6, 3)
#guard (#[1, 2, 3].anyM (m := CountM) (fun a => pure (a == 2))).run 0 == (true, 2)
#guard (forIn (m := CountM) #[1, 2, 3] 0 (fun a s => pure (.yield (s + a)))).run 0 == (6, 3)

/-!
A `for` loop that stops early (`ForInStep.done`): `TraceM` counts `bind`s and records the visited
elements, in order.
-/

structure TraceM (α : Type) where
  run : List Nat × Nat → α × List Nat × Nat

instance : Monad TraceM where
  pure a := ⟨fun s => (a, s)⟩
  bind x f := ⟨fun s => let (a, l, n) := x.run s; (f a).run (l, n + 1)⟩

def visit (a : Nat) : TraceM Unit := ⟨fun (l, n) => ((), l ++ [a], n)⟩

def loopDone : TraceM Nat :=
  forIn #[1, 2, 3, 4] 0 fun a s => do
    visit a
    if a = 2 then pure (.done (s + a)) else pure (.yield (s + a))

-- Two elements visited; one `bind` per visited element in the loop, one in each step.
example : loopDone.run ([], 0) = (3, [1, 2], 4) := rfl
#guard loopDone.run ([], 0) == (3, [1, 2], 4)
