module
import Lean

/-!
Test that `whnfCore` recognizes a matcher when reducing the function of an application
exposes a partially applied matcher.
-/

open Lean Meta

private def choose (b : Bool) : Nat → Nat :=
  match b with
  | true => fun x => x
  | false => fun _ => 0

run_meta do
  let .defnInfo info ← getConstInfo ``choose | throwError "expected a definition"
  let matcher := (info.value.beta #[mkConst ``Bool.true]).consumeMData
  let .app fn lastAlt := matcher | throwError "expected a matcher application"
  let .partialApp ← reduceMatcher? fn | throwError "expected a partial matcher"
  let arg := mkRawNatLit 7
  let apply (f : Expr) := mkApp2 f lastAlt arg
  let ty ← inferType fn
  let m ← mkFreshExprMVar ty
  guard ((← whnfCore (apply m)) == apply m)
  m.mvarId!.assign fn
  guard ((← whnfCore (apply m)) == arg)
  withLetDecl `f ty fn fun f => do
    guard ((← whnfCore (apply f)) == arg)
