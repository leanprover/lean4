module

/-! Test scalar literals in decoded bodies together with owned strings, big integers and floats. -/

@[noinline] private def chooseValue (b : Bool) :
    Nat × UInt8 × UInt16 × UInt32 × UInt64 × USize × String × Float × Float32 :=
  if b then (5, 255, 60000, 123456, 99, 321, "heap", 3.25, 4.5) else
    (2^80, 1, 2, 3, 0xffffffffffffffff, 98, "other", 1.5, 2.25)

@[noinline] private def calculate (n : Nat) (acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k+1 => calculate k (acc + 29)

public def main : IO Unit := do
  for n in [:256] do
    let (i, a, b, c, d, e, s, f, g) := chooseValue (n % 2 == 0)
    if n % 2 == 0 then
      unless i == 5 && a == 255 && b == 60000 && c == 123456 && d == 99 && e == 321 &&
          s == "heap" && f == 3.25 && g == 4.5 do throw <| IO.userError "small literals"
    else
      unless i == 2^80 && a == 1 && b == 2 && c == 3 && d == 0xffffffffffffffff && e == 98 &&
          s == "other" && f == 1.5 && g == 2.25 do throw <| IO.userError "large literals"
    unless calculate n 0 == (n * 29).toUInt64 do throw <| IO.userError "loop literal"
