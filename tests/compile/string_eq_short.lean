module

/-!
Test equality and ordering on short strings with shared and distinct storage, embedded nulls
and multi-byte characters.
Check changes at every position across the boundaries of the fixed-size comparisons.
-/

@[noinline] def check (a b : String) (expected : Bool) : IO Unit := do
  unless (a == b) == expected && (b == a) == expected do
    throw <| IO.userError s!"unexpected equality result for {repr a} and {repr b}"
  unless compare a b == compare a.toList b.toList &&
      compare b a == compare b.toList a.toList do
    throw <| IO.userError s!"unexpected order for {repr a} and {repr b}"

public def main : IO Unit := do
  for n in [0:41] do
    let chars := List.replicate n 'a'
    let text := String.ofList chars
    check text text true
    check text (String.ofList chars.reverse) true
    check text (text.push 'a') false
    check text (text.push '\x00') false
    check text (text ++ "\x00z") false
    for i in [0:n] do
      check text (String.ofList (chars.set i 'b')) false
      let s := String.ofList (chars.set i '\x00')
      check s text false
      check s (String.ofList (chars.set i '\x00')) true
      check (s ++ "α") (s ++ "β") false
      check (s ++ "🙂") (s ++ "🙃") false
