module

/-! Check nested optional IO returns, forwarded and shared results, tail calls and failures. -/

@[noinline] def next (n : Nat) (act : IO (Option (Option Nat))) : IO (Option (Option Nat)) := do
  if n == 0 then return ← act
  if n == 1 then return none
  if n == 2 then return some none
  if n == 3 then throw <| IO.userError "failed"
  return some (some (n+1))

@[noinline] def evalNext (n : Nat) (act : IO (Option (Option Nat))) : IO Nat := do
  let some x ← next n act | return 100
  return x.getD 10

@[noinline] def matchesNext (n : Nat) (act : IO (Option (Option Nat))) (expected : Option Nat) : IO Bool := do
  let some x ← next n act | return false
  return x == expected

@[noinline] def descend (k : Nat) (s : String) : IO (Option String) :=
  match k with
  | 0 => return some s
  | 1 => return none
  | k+2 => descend k s

@[noinline] def message (k : Nat) (s : String) : IO String := do
  let some t ← descend k s | return "none"
  return t ++ "!"

public def main : IO Unit := do
  for i in [:512] do
    let n := 2^100 + i
    let shared := some (some n)
    let act := pure shared
    unless (← evalNext 0 act) == n && (← evalNext 0 (pure none)) == 100 &&
        (← evalNext 1 act) == 100 && (← evalNext 2 act) == 10 && (← evalNext n act) == n+1 &&
        (← next 0 act) == shared do throw <| IO.userError "incorrect payload"
    unless (← matchesNext 0 act (some n)) && !(← matchesNext 1 act none) &&
        (← matchesNext 2 act none) && (← matchesNext n act (some (n+1))) &&
        !(← matchesNext 0 (pure none) none) && (← matchesNext 0 (pure (some none)) none) do
      throw <| IO.userError "nested option"
    let s := toString n
    unless (← message i s) == (if i % 2 == 0 then s ++ "!" else "none") do
      throw <| IO.userError "incorrect recursion"
  for (act, msg) in [(evalNext 0 (throw <| IO.userError "forwarded"), "forwarded"),
                     (evalNext 3 (pure none), "failed")] do
    let failed ← try
      discard act
      pure false
    catch e => pure (e.toString == msg)
    unless failed do throw <| IO.userError "lost failure"
  for n in [0, 3] do
    let caught ← try
      discard <| matchesNext n (throw <| IO.userError "forwarded") none
      pure false
    catch _ => pure true
    unless caught do throw <| IO.userError "missing nested error"
