module

meta import Lean.CoreM
meta import Lean.Util.ReplaceExpr

/-!
Check that `Expr.replace` releases all pending replacement results (for `App`, `Pi`, `Lambda`,
`Let`, and shared cached subterms) when the interpreted callback throws while visiting a later
sibling.
-/

open Lean

meta section

@[extern "lean_test_expr_replace_missing"] opaque missingImpl : Expr → Option Expr

@[noinline] unsafe def saved : IO.Ref (Array Expr) := unsafeBaseIO (IO.mkRef #[])

unsafe def visit (e : Expr) : Option Expr :=
  if e.isBVar then
    if e.bvarIdx! == 1 then missingImpl e
    else unsafeBaseIO do
      -- A closed constant would also be retained by the interpreter's constant cache.
      let replacement := mkBVar (e.bvarIdx! + 2)
      saved.modify (·.push replacement)
      return some replacement
  else none

unsafe def replaceApp : Expr :=
  (mkApp (mkBVar 0) (mkBVar 1)).replace visit

unsafe def replaceForall : Expr :=
  (mkForall `x .default (mkBVar 0) (mkBVar 1)).replace visit

unsafe def replaceLambda : Expr :=
  (mkLambda `x .default (mkBVar 0) (mkBVar 1)).replace visit

unsafe def replaceLetVal : Expr :=
  (mkLet `x (mkBVar 0) (mkBVar 1) (mkBVar 2)).replace visit

unsafe def replaceLetBody : Expr :=
  (mkLet `x (mkBVar 0) (mkBVar 2) (mkBVar 1)).replace visit

unsafe def replaceShared : Expr :=
  let s := mkApp (mkBVar 0) (mkBVar 2)
  (mkApp (mkApp s s) (mkBVar 1)).replace visit

unsafe def checkCase (declName : Name) (expected : Array Expr) : CoreM Unit := do
  let env ← getEnv
  let savedRef ← IO.ofExcept <| env.evalConst (IO.Ref (Array Expr)) {} ``saved
  savedRef.set #[]
  let .error err := env.evalConst Expr {} declName | throwError "expected interpreter exception for `{declName}`"
  unless err.contains "missingImpl" do throwError err
  -- Pop elements out of `replacements` so the array itself does not retain a second reference.
  let mut replacements ← savedRef.swap #[]
  unless replacements.size == expected.size do
    throwError "unexpected replacement count for `{declName}`: got {replacements.size}, expected {expected.size}"
  while h : replacements.size > 0 do
    let idx := replacements.size - 1
    let replacement := replacements[idx]
    replacements := replacements.pop
    let exp := expected[idx]!
    unless dbgTraceIfShared s!"leaked replacement in {declName} at {idx}" replacement == exp do
      throwError "missing replacement in `{declName}` at {idx}"

unsafe def checkRelease : CoreM Unit := do
  checkCase ``replaceApp #[mkBVar 2]
  checkCase ``replaceForall #[mkBVar 2]
  checkCase ``replaceLambda #[mkBVar 2]
  checkCase ``replaceLetVal #[mkBVar 2]
  checkCase ``replaceLetBody #[mkBVar 2, mkBVar 4]
  checkCase ``replaceShared #[mkBVar 2, mkBVar 4]

#guard_msgs in
#eval checkRelease
