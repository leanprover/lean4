module

/-! A decoded recursive callee can run under a caller that still uses the interpreter's join stack. -/

@[noinline] private def inner (n x : Nat) : Nat :=
  let v := if n % 2 == 0 then x + 1 else x + 2
  match n with
  | 0 => v
  | n+1 => inner n v

@[noinline] private def middle (n : Nat) : Nat :=
  let (x, y) := if n % 2 == 0 then (inner 16 n, n + 1) else (n + 1, inner 16 n)
  if n % 2 == 0 then x * 2 + y else x + y * 2

@[noinline] private def outer (n : Nat) : Nat :=
  let v := if n % 3 == 0 then middle n else middle (n + 1) - 3
  v + middle n

public def main : IO Unit := do
  for i in [:96] do
    unless outer i == 6 * i + 102 do
      throw <| IO.userError s!"wrong join result at {i}"
