module
import Init

/-! Test growing and reusing interpreter frames across nested calls and closure applications. -/

@[noinline] def invoke (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x

@[noinline] def nested (depth : Nat) (seed : UInt64) : UInt64 :=
  match depth with
  | 0 => seed
  | n+1 =>
    let saved := toString (n+1)
    let r := nested n seed
    invoke (fun x => x + saved.toNat!.toUInt64) r

public def main : IO Unit := do
  for depth in [0, 1, 128, 2, 64, 256, 3, 256, 0] do
    let seed := depth + 7
    let r := nested depth seed.toUInt64
    unless r.toNat == seed + depth * (depth + 1) / 2 do
      throw <| IO.userError s!"wrong result at depth {depth}"
