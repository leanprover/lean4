module
import Lean

/-!
Check that `forEachExprNoPartialApps` visits the head and arguments of a nested
application in order, skips intermediate applications, and respects sharing.
-/

open Lean Meta

run_meta do
  let f := mkConst ``Nat.add
  let a := mkRawNatLit 1
  let b := mkRawNatLit 2
  let t := mkApp2 f a b
  let e := mkApp2 f t t
  let seen ← IO.mkRef #[]
  forEachExprNoPartialApps e fun s => seen.modify (·.push s)
  unless (← seen.get) == #[e, f, t, a, b] do
    throwError "unexpected traversal order"
  seen.set #[]
  forEachExprNoPartialApps' e fun s => do
    seen.modify (·.push s)
    return s != t
  unless (← seen.get) == #[e, f, t] do
    throwError "visited the arguments of a pruned application"
  seen.set #[]
  forEachExpr e fun s => seen.modify (·.push s)
  unless (← seen.get) == #[e, mkApp f t, f, t, mkApp f a, a, b] do
    throwError "forEachExpr skipped a partial application"
