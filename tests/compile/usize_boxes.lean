module

/-! Round-trip small and large boxed machine words through polymorphic code and closures. -/

@[noinline, nospecialize] def copyWord {α : Type} (x : α) := (some x, #[x,x])
@[noinline, nospecialize] def callWord {α : Type} (f : α → α) (x : α) := f x

public def main (args : List String) : IO Unit := do
  let high := (0 : USize) - 1
  let limit := high / 2
  for x in #[0, 1, args.length.toUSize, limit-1, limit, limit+1, high] do
    let (val, a) := copyWord x
    unless val == some x && a[0]! == x && a[1]! == x do
      throw <| IO.userError "boxed word did not round-trip"
    let y := callWord (· + 1) x
    unless y == x + 1 do throw <| IO.userError "incorrect closure result"
