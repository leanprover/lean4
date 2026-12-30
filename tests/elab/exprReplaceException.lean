module

meta import Lean.CoreM
meta import Lean.Util.ReplaceExpr

/-!
Check that `Expr.replace` releases the replacement for an application's function
when the interpreted callback throws while visiting the argument.
-/

open Lean

meta section

@[extern "lean_test_expr_replace_missing"] opaque missingImpl : Expr → Option Expr

@[noinline] unsafe def saved : IO.Ref Expr := unsafeBaseIO (IO.mkRef (mkBVar 0))

unsafe def visit (e : Expr) : Option Expr :=
  if e.isBVar then
    if e.bvarIdx! == 1 then missingImpl e
    else unsafeBaseIO do
      -- A closed constant would also be retained by the interpreter's constant cache.
      let replacement := mkBVar (e.bvarIdx! + 2)
      saved.set replacement
      return some replacement
  else none

unsafe def replaceApp : Expr :=
  (mkApp (mkBVar 0) (mkBVar 1)).replace visit

unsafe def checkRelease : CoreM Unit := do
  let env ← getEnv
  let .error err := env.evalConst Expr {} ``replaceApp | throwError "expected interpreter exception"
  unless err.contains "missingImpl" do throwError err
  let saved ← IO.ofExcept <| env.evalConst (IO.Ref Expr) {} ``saved
  -- Taking the result out of the reference should leave us with its only owner.
  let replacement ← saved.swap (mkBVar 0)
  unless dbgTraceIfShared "leaked replacement" replacement == mkBVar 2 do
    throwError "missing replacement"

#guard_msgs in
#eval checkRelease
