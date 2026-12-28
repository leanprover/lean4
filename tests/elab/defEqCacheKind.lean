module
import Lean

/-! Check symmetric cache keys, separate transparency settings and the transient unfolding cache. -/

open Lean Meta

def cacheLeft (x : Nat) : Nat := x
def cacheRight (x : Nat) : Nat := x

run_meta do
  let a := mkConst ``cacheLeft
  let b := mkConst ``cacheRight
  let check (expected : Bool) := do
    for (x, y) in [(a, b), (b, a)] do
      unless (← isExprDefEqAuxImpl x y) == expected do
        throwError "unexpected result for {x} and {y}"
  withTransparency .all do
    modifyDefEqPermCache fun _ => {}
    withCanUnfoldPred (fun _ _ => pure false) do
      check false
      let key ← mkDefEqCacheKey b a
      unless (← get).cache.defEqTrans.find? key == some false do
        throwError "missing transient entry"
      unless (← get).cache.defEqPerm.find? key == none do
        throwError "custom unfolding updated permanent cache"
    check true
    let key ← mkDefEqCacheKey a b
    unless (← get).cache.defEqPerm.find? key == some true do
      throwError "missing permanent entry"
  withTransparency .reducible do
    check false
  withTransparency .all do
    check true
