module
import Init

/-! Alternate native calls, interpreted calls and constants in one decoded program. -/

@[noinline] def large : Nat := 2^110 + 37
@[noinline] def applyOnce (f : Nat → Nat) (n : Nat) := f n
@[noinline] def mixed (x : Nat) (s : String) (b : Bool) :=
  if b then (applyOnce (· + large) x, s ++ "!", (0xdeadbeef01234567 : UInt64))
  else (x + 0x10000000000000000, toString x, (4 : UInt64))

#eval show IO Unit from do
  for i in [:128] do
    let s := toString i
    unless mixed i s true == (i + large, s ++ "!", 0xdeadbeef01234567) &&
        mixed i s false == (i + 2^64, s, 4) do
      throw <| IO.userError "incorrect decoded literal or call"
