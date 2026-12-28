module

/-! A borrowed array must survive a size guard and shared parents must remain unchanged. -/

structure Bag where
  n : Nat
  values : Array Nat

@[noinline] def growAt (b : Bag) (i : Nat) : Array Nat :=
  let xs := b.values
  if i < xs.size then xs.push 7 else #[]

@[noinline] def growIf (b : Bag) : Array Nat :=
  let xs := b.values
  if 0 < xs.size then xs.push 7 else #[]

@[noinline] def bag (n : Nat) (xs : Array Nat) : Bag := ⟨n, xs⟩

public def main (args : List String) : IO Unit := do
  let x := 2^100 + args.length
  unless growIf (bag x #[]) == #[] && growIf (bag x #[x]) == #[x, 7] do
    throw <| IO.userError "bad unique field"
  let b := bag x #[0, x]
  unless growAt b 1 == #[0, x, 7] && growAt b x == #[] && growIf b == #[0, x, 7] &&
      b.values == #[0, x] && b.n == x do
    throw <| IO.userError "shared input mutated"
