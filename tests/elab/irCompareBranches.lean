module
import Init

/-! Verify branches following interpreted comparisons, including a different scrutinee and reuse of the result. -/

@[noinline] def test (a b : USize) (x y : Nat) (s t : String) (flag : Bool) :=
  let same := a == b
  if flag then
    if same then (same, decide (x < y), s == t) else (same, decide (x ≤ y), t == "")
  else
    if x == y then (same, decide (a < b), s == "") else (same, decide (a ≤ b), s == t)

#eval show IO Unit from do
  for i in [:256] do
    let n := 2^96 + i
    let x := i.toUSize
    let s := toString n
    unless test x x n (n+1) s s true == (true, true, true) &&
        test x (x+1) n 0 s "" true == (false, false, true) &&
        test (x+1) x n n s s false == (false, false, false) &&
        test x x i n s "" false == (true, true, false) do
      throw <| IO.userError "incorrect comparison"
