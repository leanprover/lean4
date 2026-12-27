module

meta import Lean.CoreM

/-!
Regression test for #17253. The heartbeat cost of using an interpreted constant must be
independent of whether the worker already cached it. Ordinary function calls still count.
-/

open Lean

meta section

def xs : List Nat := List.range 10000

@[noinline] def useConstant (n : Nat) : Nat := xs.length + n

@[noinline] def buildList (n : Nat) : Nat := (List.range n).length

def countHeartbeats (f : Nat → Nat) (n expected : Nat) : IO Nat := do
  let start ← IO.getNumHeartbeats
  unless f n == expected do throw <| IO.userError "unexpected result"
  return (← IO.getNumHeartbeats) - start

def checkWorker : IO Unit := do
  let cold ← countHeartbeats useConstant 1 10001
  let warm ← countHeartbeats useConstant 2 10002
  unless cold == warm do throw <| IO.userError s!"constant costs {cold} then {warm}"
  unless (← countHeartbeats buildList 10000 10000) ≥ 10000 do
    throw <| IO.userError "ordinary allocations were not counted"

#eval show IO Unit from do
  let task ← IO.asTask (prio := .dedicated) checkWorker
  IO.ofExcept (← IO.wait task)

@[noinline] unsafe def measureEvalConst (env : Environment) : IO Nat := do
  let start ← IO.getNumHeartbeats
  let result ← IO.ofExcept <| env.evalConst (List Nat) {} ``xs
  unless result.length == 10000 do throw <| IO.userError "unexpected constant"
  return (← IO.getNumHeartbeats) - start

#eval show CoreM Unit from do
  let env := (← getEnv).setMainModule `Test
  let cold ← measureEvalConst env
  let warm ← measureEvalConst env
  unless cold == warm do throwError "evalConst costs {cold} then {warm}"
