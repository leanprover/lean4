import Lean.Server.LookupCache
import Lean.Server.Test.Basic

/-!
Tests the lookup cache of the language server: cached values, `clear`, a lookup that a `clear`
overtakes, and the start over above the size limit.
-/

open Lean Server Test

/-- A lookup that counts its calls in `calls`. -/
def countingLookup (calls : IO.Ref Nat) (k : Nat) : IO Nat := do
  calls.modify (· + 1)
  return k * 10

/-- A lookup that resolves `started` and then waits for `release`. -/
def slowLookup (started release : IO.Promise Unit) (k : Nat) : IO Nat := do
  started.resolve ()
  discard <| IO.wait release.result?
  return k

/-- The cache keeps a value until `clear`. -/
def cachedValues : IO Unit := do
  let calls ← IO.mkRef 0
  let c : LookupCache Nat Nat compare ← LookupCache.new (maxSize := 2)
  let first ← c.find 1 (countingLookup calls)
  let cached ← c.find 1 (countingLookup calls)
  let callsBeforeClear ← calls.get
  c.clear
  discard <| c.find 1 (countingLookup calls)
  IO.println s!"values: {first}, {cached}; lookups before the clear: {callsBeforeClear}, after \
    it: {(← calls.get) - callsBeforeClear}"

in_test_run
/-- info: values: 10, 10; lookups before the clear: 1, after it: 1 -/
#guard_msgs in
#eval cachedValues

/-- A lookup that a clear overtakes returns its value, but the cache does not keep it. -/
def overtakenLookup : IO Unit := do
  let calls ← IO.mkRef 0
  let c : LookupCache Nat Nat compare ← LookupCache.new (maxSize := 2)
  let started : IO.Promise Unit ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let task ← IO.asTask (prio := .dedicated) (c.find 5 (slowLookup started release))
  discard <| IO.wait started.result?
  c.clear
  release.resolve ()
  let overtaken ← IO.ofExcept (← IO.wait task)
  discard <| c.find 5 (countingLookup calls)
  IO.println s!"overtaken lookup: {overtaken}, lookups of the key after it: {← calls.get}"

in_test_run
/-- info: overtaken lookup: 5, lookups of the key after it: 1 -/
#guard_msgs in
#eval overtakenLookup

/-- Above `maxSize` entries, the cache starts over: the fourth key finds three entries. -/
def startOver : IO Unit := do
  let calls ← IO.mkRef 0
  let c : LookupCache Nat Nat compare ← LookupCache.new (maxSize := 2)
  for k in [1:5] do
    discard <| c.find k (countingLookup calls)
  let before ← calls.get
  discard <| c.find 4 (countingLookup calls)
  let newest := (← calls.get) - before
  discard <| c.find 1 (countingLookup calls)
  IO.println s!"lookups of the newest key: {newest}, of an older key: \
    {(← calls.get) - before - newest}"

in_test_run
/-- info: lookups of the newest key: 0, of an older key: 1 -/
#guard_msgs in
#eval startOver
