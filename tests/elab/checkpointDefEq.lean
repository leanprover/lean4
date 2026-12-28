module
import Lean

/-!
Check that nested definitional equality checks isolate postponed universe constraints
and preserve their order on success and their original contents on failure.
-/

open Lean Meta

private def postpone (u : Level) : MetaM Bool := do
  isLevelDefEqAux (mkLevelMax u (← mkFreshLevelMVar)) u

private def pending : MetaM (Array Level) := do
  return (← getPostponed).toArray.map (·.rhs)

run_meta do
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  guard (← checkpointDefEq do
    guard (← postpone u)
    guard (← checkpointDefEq do
      guard (← pending).isEmpty
      postpone v)
    guard ((← pending) == #[u, v])
    return true)
  guard ((← pending) == #[u, v])
  guard (!(← checkpointDefEq do
    guard (← pending).isEmpty
    guard (← postpone u)
    return false))
  guard ((← pending) == #[u, v])
  setPostponed {}
