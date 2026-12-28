module
import Init

/-! Interpreted calls of arity one through three with repeated slots, scalar results and erased arguments. -/

@[noinline] private def addOne (x : UInt64) := x + 1
@[noinline] private def sub (x y : UInt64) := x - y
@[noinline] private def mix (x : UInt64) (t : String) (y : UInt64) := x + y + t.length.toUInt64
@[noinline] private def withProof (x : Nat) (_ : x = x) := x + 1
@[noinline] private def combine (n : Nat) (t : String) : UInt64 :=
  let x := addOne n.toUInt64
  let y := mix x t x
  sub y x + (withProof n rfl).toUInt64

public def main (args : List String) : IO Unit := do
  let t := toString args.length
  for i in [:128] do
    unless combine i t == (2 * (i + 1) + t.length).toUInt64 do
      throw <| IO.userError "wrong short call result"
