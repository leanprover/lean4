module

meta import Lean.CoreM

/-!
Repeated interpreter lookups using freshly allocated but equal names must not leave a
dangling pointer in the symbol cache when a later name reuses the allocation.
-/

open Lean

meta section

public def addOne (n : Nat) := n + 1
public def addTwo (n : Nat) := n + 2

@[noinline] unsafe def evalFresh (env : Environment) (i : Nat) : IO Nat := do
  let suffix := if i % 2 == 0 then "One" else "Two"
  let name := Name.mkSimple ("add" ++ suffix)
  let f ← IO.ofExcept <| env.evalConst (Nat → Nat) {} name
  return f i

#eval show CoreM Unit from do
  let env := (← getEnv).setMainModule `TestCacheNames
  for i in [:4096] do
    let v ← evalFresh env i
    unless v == i + 1 + i % 2 do
      throwError "unexpected result {v} for {i}"
