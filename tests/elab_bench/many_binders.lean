module

import Lean

/-!
Benchmark resolving the global name `Nat` in a growing local context. Scanning all the
preceding binders for each occurrence makes elaboration quadratic.
-/

open Lean Elab Command

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 16000 else 2000
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  for i in [:n] do
    let x := mkIdent (.mkSimple s!"x{i}")
    binders := binders.push (← `(bracketedBinder| ($x : Nat)))
  elabCommand (← `(theorem manyBinders $binders* : True := trivial))
