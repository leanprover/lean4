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
  for n in #[1, 3, 4, 5, 7, 8, 9, 16, 33, 128] do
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

-- Earlier results remain reachable through their parents while later siblings allocate.
private def checkNested (n : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let x := mkFVar ⟨`x⟩
  let wrap (i : Nat) (e : Expr) :=
    let p := mkProj `P i (mkMData {} e)
    mkLet `v nat p (mkLambda `w .default nat (mkApp2 (mkConst `g) (mkBVar 0) p))
  let leaf (i : Nat) (e : Expr) := mkApp (mkConst (.num `c i) [.param `u]) e
  let xs := (Array.range n).map fun i => wrap i (leaf i x)
  let t := mkAppN (mkConst `f) (xs ++ xs)
  let r := t.replace fun e => if e == x then some (mkNatLit 42) else none
  checkCopies r n fun i => wrap i (leaf i (mkNatLit 42))
  for node in r.getAppArgs do
    unless unsafe ptrEq node.letValue! node.letBody!.bindingBody!.appArg! do
      throwError "lost sharing across a let and a lambda"
  let r := t.abstract #[x]
  let r := r.instantiate1 (mkNatLit 43)
  checkCopies r n fun i => wrap i (leaf i (mkNatLit 43))
  let r := t.instantiateLevelParams [`u] [1]
  checkCopies r n fun i => wrap i (mkApp (mkConst (.num `c i) [1]) x)

run_meta do
  for n in [1, 2, 3, 4, 5, 8, 9, 31, 128] do checkNested n

-- Keep a shared open term at many binder depths, even after repeated table growth.
run_meta do
  let x := mkFVar ⟨`depthTest⟩
  let shared := mkApp (mkConst `id) x
  let mut t := shared
  for _ in [:192] do
    t := mkForall `x .default (mkApp2 (mkConst `pair) shared shared) t
  let mut r := t.abstract #[x]
  for i in [:192] do
    let args := r.bindingDomain!.getAppArgs
    unless args[0]! == mkApp (mkConst `id) (mkBVar i) && (unsafe ptrEq args[0]! args[1]!) do
      throwError "incorrect cache entry at depth {i}"
    r := r.bindingBody!
  unless r == mkApp (mkConst `id) (mkBVar 192) do throwError "incorrect final binder depth"

-- Revisit borrowed input keys with different values, including across nested replacements.
run_meta do
  let x := mkFVar ⟨`reuse⟩
  for n in #[9, 31, 63, 64, 127, 128, 257] do
    let item (i : Nat) (y : Expr) := mkApp (mkConst (.num `wrapper i)) y
    let ys := (Array.range n).map fun i => item i x
    let t := mkAppN (mkConst `f) (ys ++ ys)
    let openTerm := t.abstract #[x]
    for j in [:12] do
      let z := mkNatLit j
      let r := openTerm.instantiate1 z
      checkCopies r n (fun i => item i z)
      let inner := openTerm.instantiate1 (mkNatLit (j+1))
      let r := t.replace fun e =>
        if e == x then some (openTerm.instantiate1 (mkNatLit (j+1))) else none
      checkCopies r n (fun i => item i inner)
