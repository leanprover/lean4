module
import Lean

/-! Check singleton level lists, shared constants, missing parameters, and longer level lists. -/

open Lean

run_meta do
  let u := Level.param `u
  let v := Level.param `v
  let f := mkConst `f [u]
  let g := mkConst `g [v]
  let h := mkConst `h [u,v]
  let t := mkApp4 h f g f (mkConst `z [.succ u])
  unless unsafe ptrEq t (t.instantiateLevelParams [`w] [1]) do throwError "rebuilt unchanged term"
  let r := t.instantiateLevelParams [`v,`u] [1,2]
  let args := r.getAppArgs
  unless r.getAppFn == mkConst `h [2,1] && args[0]! == mkConst `f [2] &&
      args[1]! == mkConst `g [1] && (unsafe ptrEq args[0]! args[2]!) &&
      args[3]! == mkConst `z [3] do throwError "incorrect substitution"
