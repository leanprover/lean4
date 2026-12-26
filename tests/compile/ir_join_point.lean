module
import Init

/-! Test jumps to distinct local continuations at the same slot index in alternating frames. -/

mutual
  @[noinline] def left : Nat → Nat
    | 0 => 0
    | n+1 =>
      let x := if n % 2 == 0 then right n + 1 else right n + 3
      x + 1 + n % 2

  @[noinline] def right : Nat → Nat
    | 0 => 0
    | n+1 =>
      let x := if n % 2 == 0 then left n + 4 else left n + 6
      x + 2 + n % 2
end

public def main : IO Unit := do
  for n in [1, 64, 2, 128, 3, 255, 256] do
    unless left n == 11 * (n / 2) + 2 * (n % 2) && right n == 11 * (n / 2) + 6 * (n % 2) do
      throw <| IO.userError s!"wrong continuation at depth {n}"
