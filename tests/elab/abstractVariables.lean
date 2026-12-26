module
import Lean

/-!
Check expression abstraction with mixed free variables and metavariables, duplicate names,
non-variable entries, truncated substitutions and binders.
-/

open Lean

private def check (p : Bool) : IO Unit := do
  unless p do throw <| IO.userError "unexpected abstraction"

#eval show IO Unit from do
  let x := mkFVar ⟨`x⟩
  let m := mkMVar ⟨`x⟩
  let z := mkFVar ⟨.anonymous⟩
  let u := mkSort (.mvar ⟨`u⟩)
  let f := mkConst `f
  let t := mkLambda `a .default x (mkApp4 f m x z (mkBVar 0))
  let xs := #[x, m, u, f, z, x]
  let expected := mkLambda `a .default (mkBVar 0)
    (mkApp4 f (mkBVar 5) (mkBVar 1) (mkBVar 2) (mkBVar 0))
  check (t.abstract xs == expected)
  check (t.abstractRange (2^80) xs == expected)
  check (t.abstractRange 2 xs ==
    mkLambda `a .default (mkBVar 1) (mkApp4 f (mkBVar 1) (mkBVar 2) z (mkBVar 0)))
  check (t.abstractRange 1 xs ==
    mkLambda `a .default (mkBVar 0) (mkApp4 f m (mkBVar 1) z (mkBVar 0)))
  check (t.abstract #[m] ==
    mkLambda `a .default x (mkApp4 f (mkBVar 1) x z (mkBVar 0)))
  check (unsafe ptrEq (m.abstract #[x]) m)
  check (unsafe ptrEq (t.abstract #[]) t)
  check (unsafe ptrEq (t.abstractRange 0 xs) t)
  check (unsafe ptrEq (u.abstract xs) u)
  let vars := (Array.range 257).map fun i => mkFVar ⟨.num `x i⟩
  let body := mkAppN (mkFVar ⟨`other⟩) vars
  let bound := mkAppN (mkFVar ⟨`other⟩) ((Array.range 257).map fun i => mkBVar (256 - i))
  check (body.abstract vars == bound)
  check (body.abstractRange 256 vars == mkAppN (mkFVar ⟨`other⟩)
    (((Array.range 256).map fun i => mkBVar (255 - i)).push vars[256]!))
