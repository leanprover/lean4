module
import Init

/-! Test immediate returns, recursive calls and discarded results in the IR interpreter. -/

@[noinline] def rotate : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, a, _, _ => a
  | n+1, a, b, c => rotate n b c a

@[noinline] def add (n : UInt64) : UInt64 := n + 1

@[noinline] def count : Nat → UInt64
  | 0 => 0
  | n+1 => add (count n)

@[noinline] def partialAdd (x : Nat) : Nat → Nat := Nat.add x

@[noinline] def pass (f : Nat → Nat) (x : Nat) := f x

@[noinline] def first (p : String × String) := p.1

@[noinline] def discard (r : IO.Ref Nat) (x : Nat) : IO Nat := do
  r.set (x + 1)
  return x

public def main : IO Unit := do
  let r ← IO.mkRef 0
  unless rotate 100001 3 4 5 == 5 && count 32 == 32 do throw <| IO.userError "recursive call"
  unless pass (partialAdd 13) 7 == 20 do throw <| IO.userError "partial application"
  unless first ("a", "b") == "a" do throw <| IO.userError "projection"
  unless (← discard r 5) == 5 && (← r.get) == 6 do throw <| IO.userError "discarded result"
