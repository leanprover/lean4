module
import Lean

/-! Check sharing at equal and different binder depths, including large traversals, ranged
substitutions and replacements that need lifting. -/

open Lean

run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let zero := mkNatLit 0
  let one := mkNatLit 1
  for n in [0, 1, 7, 8, 9, 16, 17, 64] do
    let leaf := mkApp2 add (mkBVar 1) zero
    let tree := Nat.iterate (fun t => mkApp2 add t t) n leaf
    let body := mkApp2 add (mkApp2 add leaf tree) leaf
    let underBinder := mkApp (mkLambda `x .default nat body) zero
    let result := (mkApp2 add body underBinder).instantiate #[zero, one]
    for (term, arg) in #[(result.appFn!.appArg!, one), (result.appArg!.appFn!.bindingBody!, zero)] do
      let first := term.appFn!.appArg!.appFn!.appArg!
      unless first == mkApp2 add arg zero do throwError "incorrect substitution at size {n}"
      unless unsafe ptrEq first term.appArg! do throwError "lost sharing at size {n}"
      let mut t := term.appFn!.appArg!.appArg!
      for _ in [:n] do
        unless unsafe ptrEq t.appFn!.appArg! t.appArg! do throwError "duplicated children"
        t := t.appArg!
      unless unsafe ptrEq t first do throwError "duplicated leaf"

run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let closed := mkNatLit 17
  let openArg := mkApp2 add (mkBVar 0) (mkBVar 3)
  -- The 20-bit range of a bound variable is its index plus one.
  let last := 2^20 - 2
  for depth in [0, 1, 7] do
    let wrap := fun body => Nat.iterate (mkLambda `x .default nat) depth body
    for args in [#[], #[closed], #[openArg], #[closed, openArg], #[openArg, closed, mkBVar 8]] do
      let padded := #[nat] ++ args ++ #[add]
      for i in [0, depth, depth+1, depth+2, depth+3, last] do
        let child := mkBVar i
        let source := wrap (mkApp2 add child child)
        let check := fun (r : Expr) (vs : Array Expr) => do
          let v := if i < depth then child
            else if h : i-depth < vs.size then vs[i-depth].liftLooseBVars 0 depth
            else mkBVar (i-vs.size)
          unless r == wrap (mkApp2 add v v) do
            throwError "wrong substitution at index {i}, depth {depth}"
          let body := Nat.iterate Expr.bindingBody! depth r
          unless unsafe ptrEq body.appFn!.appArg! body.appArg! do
            throwError "duplicated variable at index {i}, depth {depth}"
        check (source.instantiate args) args
        check (source.instantiateRange 1 (1+args.size) padded) args
        check (source.instantiateRev args) args.reverse
        check (source.instantiateRevRange 1 (1+args.size) padded) args.reverse
        if let #[v] := args then check (source.instantiate1 v) args

-- Substituting a single open term must both lift the replacement and lower outer indices.
run_meta do
  let sub := mkApp (mkConst `f) (mkBVar 3)
  let shared := mkApp2 (mkConst `g) (mkBVar 1) (mkBVar 2)
  let pair := mkApp2 (mkConst `pair) shared shared
  let e := mkLambda `x .default pair pair
  let r := e.instantiate1 sub
  guard (r == e.instantiate #[sub])
  guard (r.bindingDomain!.appArg! == mkApp2 (mkConst `g) (mkBVar 0) (mkBVar 1))
  guard (r.bindingBody!.appArg! == mkApp2 (mkConst `g) (mkApp (mkConst `f) (mkBVar 4)) (mkBVar 1))
  for p in #[r.bindingDomain!, r.bindingBody!] do
    guard (unsafe ptrEq p.appArg! p.appFn!.appArg!)
