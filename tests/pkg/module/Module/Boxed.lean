module

/-! A private selector can be referenced only by its boxed entry point in a meta closure. -/

@[noinline] private meta def keepArray (xs : @& Array Nat) := xs

public meta def selectors : Array (Array Nat → Array Nat) := #[keepArray, fun xs => xs]
