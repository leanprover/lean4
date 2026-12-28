module
import Init

/-! Distinguish a tagged nullary constructor from unboxed fields with no object slots. -/

private inductive Variant where
  | first
  | small (x : UInt64) (y : UInt8)
  | last
  | word (x : USize)
  | big (x : String)
  deriving BEq

@[noinline] private def choose (n : Nat) : Variant :=
  match n % 4 with
  | 0 => .first
  | 1 => .small n.toUInt64 (n + 10).toUInt8
  | 2 => .last
  | _ => .word n.toUSize

public def main : IO Unit := do
  for i in [:256] do
    let x := 4 * i
    let expected := [Variant.first, .small (x+1).toUInt64 (x+11).toUInt8, .last, .word (x+3).toUSize]
    unless [choose x, choose (x+1), choose (x+2), choose (x+3)] == expected do
      throw <| IO.userError "wrong scalar constructor"
