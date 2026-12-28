module

/-!
Exercise unary application of persistent functions, shared and exclusive closures, and a
partially applied binary function. Updating the captured array must preserve the other results.
-/

@[noinline, nospecialize] def applyOnce {α β : Type} (f : α → β) (x : α) : β := f x

@[noinline] def appendValue (xs : Array Nat) (x : Nat) := xs.push x

@[noinline, nospecialize] def applyTwice (f : Nat → Array Nat) (x : Nat) :=
  (applyOnce f x, applyOnce f (x + 1))

@[noinline] def singleton (x : Nat) := #[x]

public def main (args : List String) : IO Unit := do
  let xs := applyOnce singleton (args.length + 7)
  let append := applyOnce appendValue xs
  let (a, b) := applyTwice append 8
  IO.println (xs, a, b)
