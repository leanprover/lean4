module
import Lean

/-!
Check that nested definitional equality checks isolate postponed universe constraints
and preserve their order on success and their original contents on failure.
Check that rollback also recovers the instance cache after an environment change.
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

run_meta do
  let before ← Meta.saveState
  addDecl <| .defnDecl {
    name := `checkpointMarker, levelParams := [], type := mkSort 1, value := mkConst ``Nat,
    hints := .regular 0, safety := .safe }
  resetSynthInstanceCache
  discard <| synthInstance (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat))
  guard (!(← getThe Meta.State).cache.synthInstance.raw.isEmpty)
  -- Restoring the checkpoint moves the environment forward past the new declaration.
  guard (!(← checkpointDefEq do
    before.restore
    guard (← getThe Meta.State).cache.synthInstance.raw.isEmpty
    return false))
  guard (!(← getThe Meta.State).cache.synthInstance.raw.isEmpty)
