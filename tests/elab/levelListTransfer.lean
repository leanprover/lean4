module
import Lean

/-! Substitution in a list of levels must preserve the input and share the unchanged suffix. -/

open Lean Meta

run_meta do
  let u := Level.param `u
  let v := Level.param `v
  for n in [1, 2, 3, 9, 200] do
    let xs := List.replicate n u ++ [v, v]
    let e := mkConst `c xs
    for l in [Level.zero, .succ v, .max u v] do
      let r := e.instantiateLevelParams [`u] [l]
      unless r.constLevels! == List.replicate n l ++ [v, v] do throwError "bad substitution"
      unless unsafe ptrEq (r.constLevels!.drop n) (xs.drop n) do throwError "lost suffix"
      unless e.constLevels! == List.replicate n u ++ [v, v] do throwError "modified input"
    let m ← mkFreshLevelMVar
    let ms := List.replicate n m ++ [v, v]
    assignLevelMVar m.mvarId! (.succ v)
    let r ← instantiateMVars (mkConst `d ms)
    unless r.constLevels! == List.replicate n (.succ v) ++ [v, v] do throwError "mvar"
    unless unsafe ptrEq (r.constLevels!.drop n) (ms.drop n) do throwError "mvar suffix"
