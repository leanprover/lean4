import Std.Async

/-!
Regression test for #17606: `raceAll` fails on an empty collection instead of waiting forever, and
`ContextAsync.raceAll` cancels the computations it started when iterating the collection throws.
-/

open Std Async

def expectError (what : String) (x : Async α) : IO Unit := do
  let task ← x.toIO
  for _ in [0:500] do
    if ← IO.hasFinished task then
      match task.get with
      | .ok _ => throw <| .userError s!"{what} returned a value"
      | .error _ => return
    IO.sleep 10
  throw <| .userError s!"{what} did not finish"

#eval expectError "Async.raceAll" <| Async.raceAll (#[] : Array (Async Nat))
#eval expectError "BaseAsync.raceAll" (α := Nat) <| BaseAsync.raceAll (#[] : Array (BaseAsync Nat))
#eval expectError "EAsync.raceAll" (α := Nat) <|
  EAsync.raceAll (#[] : Array (EAsync IO.Error Nat)) (.userError "empty")

#eval show IO Unit from do
  let base ← IO.wait (← (BaseAsync.raceAll #[(pure 1 : BaseAsync Nat)]).toBaseIO)
  let easync ← IO.wait (← (EAsync.raceAll #[(pure 2 : EAsync String Nat)] "empty").toBaseIO)
  unless base matches .ok 1 do throw <| .userError "BaseAsync.raceAll lost the result"
  unless easync matches .ok 2 do throw <| .userError "EAsync.raceAll lost the result"

/-- Yields one computation and then throws. -/
structure Throwing where
  first : ContextAsync Nat

instance : ForM ContextAsync Throwing (ContextAsync Nat) where
  forM xs f := do
    f xs.first
    throw <| .userError "iteration failed"

#eval show IO Unit from do
  let root ← CancellationContext.new
  expectError "ContextAsync.raceAll" <| ContextAsync.runIn root <|
    ContextAsync.raceAll (#[] : Array (ContextAsync Nat))
  let cancelled ← IO.Promise.new (α := Unit)
  expectError "raceAll over a collection that throws" <| ContextAsync.runIn root <|
    ContextAsync.raceAll <| Throwing.mk do
      ContextAsync.awaitCancellation
      cancelled.resolve ()
      return 1
  for _ in [0:500] do
    if ← cancelled.isResolved then break
    IO.sleep 10
  unless ← cancelled.isResolved do throw <| .userError "the started computation was not cancelled"
  unless (← root.countAliveTokens) == 1 do throw <| .userError "raceAll left child contexts alive"
