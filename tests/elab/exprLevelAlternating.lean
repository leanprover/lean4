module
import Lean

/-! Reuse substitutions across alternating lists of universe parameters within one traversal. -/

open Lean

run_meta do
  let us := [Level.param `u]
  let vs := [Level.param `v, Level.param `u]
  let a := mkConst `a us
  let b := mkConst `b vs
  let e := mkApp4 (mkConst `f) a b (mkConst `c us) (mkConst `d vs)
  for i in [1:65] do
    let args := (e.instantiateLevelParams [`u,`v] [Level.ofNat i, Level.ofNat (i+1)]).getAppArgs
    let ls := args.map Expr.constLevels!
    unless ls == #[[Level.ofNat i], [Level.ofNat (i+1), Level.ofNat i], [Level.ofNat i], [Level.ofNat (i+1), Level.ofNat i]] do
      throwError "wrong substitution at {i}"
    unless (unsafe ptrEq ls[0]! ls[2]!) && (unsafe ptrEq ls[1]! ls[3]!) do
      throwError "repeated parameter list was rebuilt at {i}"
  unless unsafe ptrEq e (e.instantiateLevelParams [`other] [1]) do
    throwError "unexpected change for an unrelated substitution"
