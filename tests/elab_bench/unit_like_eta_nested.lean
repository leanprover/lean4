import Lean

/-!
Benchmarks the kernel's unit-like eta check on a structure with a binary tree of nested unit-like
fields: `S0` has one field of type `Unit`, and `S(k+1)` has two fields of type `Sk`. Deciding that
`Sn` is unit-like visits `2^n` leaves unless the answer for each `Sk` is remembered.
-/

open Lean Elab Command Meta

set_option maxRecDepth 100000

structure S0 where
  u : Unit

run_cmd do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 22 else 12
  for k in [:n] do
    elabCommand (← `(structure $(mkIdent (.mkSimple s!"S{k+1}")) where
      a : $(mkIdent (.mkSimple s!"S{k}"))
      b : $(mkIdent (.mkSimple s!"S{k}"))))
  liftTermElabM do
    let ty := mkConst (.mkSimple s!"S{n}")
    withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y => do
      let type ← mkForallFVars #[x, y] (mkApp3 (mkConst ``Eq [1]) ty x y)
      let value ← mkLambdaFVars #[x, y] (mkApp2 (mkConst ``Eq.refl [1]) ty x)
      addDecl (.thmDecl { name := `unit_like_eta_nested, levelParams := [], type, value })
