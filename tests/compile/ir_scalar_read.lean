module
import Init

/-! Read machine words, 64-bit fields and byte flags from mixed records in interpreted calls. -/

private structure Wide where
  label : String
  index : USize
  a : UInt64
  b : UInt64
  flag : UInt8

@[noinline] private def read (x : Wide) : USize × UInt64 × UInt64 × UInt8 :=
  (x.index, x.b, x.a, x.flag)

public def main (args : List String) : IO Unit := do
  for i in [:256] do
    let n := i + args.length
    let x := n.toUInt64
    let y := 0xffffffffffffffff - x
    unless read ⟨toString n, n.toUSize, x, y, i.toUInt8⟩ == (n.toUSize, y, x, i.toUInt8) do
      throw <| IO.userError "incorrect scalar offset"
