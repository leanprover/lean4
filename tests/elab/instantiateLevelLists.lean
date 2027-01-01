module

import Lean

/-! Compare native level parameter instantiation with the Lean traversal on shared level lists. -/

open Lean

run_meta do
  let u := Level.param `u
  let v := Level.param `v
  let levels := #[[], [u], [v], [.succ u], [u, v], [v, .max u v], [.imax v u, u, v], List.replicate 200 u]
  for us in levels do
    let c := mkConst `c us
    let e := mkApp3 (mkConst `f us) c (mkConst `g us) c
    for ps in [[`u], [`u, `v], [`w], [`v, `v]] do
      for vs in [[u], [1, 2], [v, u, 1]] do
        let expected := e.instantiateLevelParamsCore (Level.getParamSubst ps vs)
        let r := e.instantiateLevelParams ps vs
        unless Expr.equal r expected do
          throwError "incorrect level instantiation"
        unless Expr.equal (e.instantiateLevelParamsNoCache ps vs) expected do
          throwError "incorrect NoCache level instantiation"
        unless Expr.equal (e.instantiateLevelParamsArray ps.toArray vs.toArray) expected do
          throwError "incorrect Array level instantiation"
        unless unsafe ptrEq r.appFn!.appFn!.appArg! r.appArg! do
          throwError "lost expression sharing"
        if ps == [`w] then
          unless unsafe ptrEq r e do throwError "rebuilt unchanged expression"
  let c := mkConst `c [u, v]
  let r := c.instantiateLevelParams [`u] [1]
  unless unsafe ptrEq r.constLevels!.tail c.constLevels!.tail do
    throwError "rebuilt an unchanged suffix"
  let us := [u, v]
  let e := mkApp (mkConst `f us) (mkConst `a us)
  let r := e.instantiateLevelParams [`u, `v] [0, 1]
  unless unsafe ptrEq r.appFn!.constLevels! r.appArg!.constLevels! do
    throwError "lost sharing between constants"
