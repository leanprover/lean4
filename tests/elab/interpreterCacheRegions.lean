module

meta import Lean.CoreM

/-!
Regression test for #17253. Interpreting a declaration in `withImportModules` must neither
retain its temporary regions nor evict the previous interpreter's cache for permanent imports.
-/

open Lean

meta section

def values : Array Nat := Array.range 10

@[noinline] unsafe def evalValues (env : Environment) : IO (Array Nat) :=
  IO.ofExcept <| env.evalConst (Array Nat) {} ``values

unsafe def checkCaches : CoreM Bool := do
  -- Use a distinct environment so that each call creates a new interpreter.
  let env := (← getEnv).setMainModule `CacheTest
  let first ← evalValues env
  withImportModules #[{ module := `Init.Prelude }] {} fun tmp => do
    -- Use a name from the temporary region as the native symbol cache key.
    let some decl := tmp.find? `Nat.pred | throw <| IO.userError "missing Nat.pred"
    let pred ← IO.ofExcept <| tmp.evalConst (Nat → Nat) {} decl.name
    unless pred 5 == 4 do throw <| IO.userError "unexpected result"
  let second ← evalValues env
  let pred ← IO.ofExcept <| env.evalConst (Nat → Nat) {} `Nat.pred
  return ptrEq first second && pred 6 == 5

/-- info: true -/
#guard_msgs in
#eval checkCaches
