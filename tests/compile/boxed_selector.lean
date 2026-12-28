module

/-! Check ownership for boxed selectors with heap values, aliased arguments and partial applications. -/

@[noinline] def keep (xs : @& Array Nat) := xs
@[noinline] def right (_ : @& Array Nat) (n : @& Nat) := n
@[noinline] def left (a _ : @& Array Nat) := a
@[noinline] def invoke (f : α → β) (a : α) := f a
@[noinline] def applyTwo (f : α → β → γ) (a : α) (b : β) := f a b

public def main : IO Unit := do
  for i in [:256] do
    let n := i + 2^100
    let xs := #[i,n]
    let ys := invoke keep xs
    unless ys.push n == #[i,n,n] && xs == #[i,n] &&
        invoke (right xs) n == n && applyTwo right #[n] i == i &&
        applyTwo left xs xs == #[i,n] && applyTwo left #[i] #[n] == #[i] do
      throw <| IO.userError "lost a selector argument"
