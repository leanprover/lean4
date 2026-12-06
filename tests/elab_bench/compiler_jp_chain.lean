import Lean
open Lean Elab Command

/-!
Benchmark for the LCNF passes that analyse join points (`reduceJpArity`, `pullFunDecls`).
A chain of `let y := if .. then .. else ..` produces one join point per `let`, each nested
in the previous one, so any per-join-point traversal of the body is quadratic overall.
-/

set_option maxRecDepth 100000

elab "gen_jp_chain " name:ident : command => do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 1000 else 100
  let mut s := s!"def {name.getId} (x : Nat) : Nat :=\n  let y0 := x\n"
  for i in 1...(n+1) do
    s := s ++ s!"  let y{i} := if y{i-1} % {i+1} == 0 then y{i-1} + {i} else y{i-1} * 3\n"
  s := s ++ s!"  y{n}\n"
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e

gen_jp_chain jpChain
