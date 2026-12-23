module
import Lean

/-!
Check sharing and binder offsets when expression replacement grows its cache from a
small array to a hash table. The same input appears twice at each of two depths.
-/

open Lean

private def checkCopies (e : Expr) (n : Nat) (expected : Nat → Expr) : MetaM Unit := do
  let args := e.getAppArgs
  unless args.size == 2 * n do throwError "wrong number of arguments"
  for i in [:n] do
    unless args[i]! == expected i do throwError "incorrect replacement at {i}"
    unless unsafe ptrEq args[i]! args[n+i]! do throwError "lost sharing at {i}"

run_meta do
  let x := mkFVar ⟨`x⟩
  let arg (u : Level) (v : Expr) (i : Nat) := mkApp (mkConst (.num `c i) [u]) v
  for n in #[1, 5, 7, 8, 9, 16, 33, 128] do
    let xs := (Array.range n).map (arg (.param `u) x)
    let body := mkAppN (mkConst `f) (xs ++ xs)
    let t := mkForall `a .default body body
    let r := t.abstract #[x]
    checkCopies r.bindingDomain! n (arg (.param `u) (mkBVar 0))
    checkCopies r.bindingBody! n (arg (.param `u) (mkBVar 1))
    let r := t.replace fun e => if e == x then some (mkNatLit 42) else none
    checkCopies r.bindingDomain! n (arg (.param `u) (mkNatLit 42))
    unless unsafe ptrEq r.bindingDomain! r.bindingBody! do throwError "lost sharing in replace"
    let r := t.instantiateLevelParams [`u] [1]
    checkCopies r.bindingDomain! n (arg 1 x)
    unless unsafe ptrEq r.bindingDomain! r.bindingBody! do throwError "lost sharing in level substitution"
