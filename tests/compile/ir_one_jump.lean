module
import Init

/-! Exercise interpreted joins with a single live argument and a continuation that reads it twice. -/

@[noinline] private def branch (n : Nat) (s : String) : String := Id.run do
  let v := if n == 0 then s else if n == 1 then s ++ "1" else "2" ++ s
  let i := if n % 2 == 0 then n + 5 else n + 17
  return v ++ toString i ++ v

public def main (args : List String) : IO Unit := do
  let x := toString args.length
  for i in [:256] do
    let n := i % 3
    let y := match n with
      | 0 => x ++ "5" ++ x
      | 1 => x ++ "118" ++ x ++ "1"
      | _ => "2" ++ x ++ "72" ++ x
    unless branch n x == y do throw <| IO.userError "incorrect join slot"
