module
import Lean

/-! Check that instantiation shares results at the same binder depth and distinguishes different
depths, including when the traversal cache grows. -/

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
