module
import Lean

/-! Check ownership and sharing of unchanged and rebuilt subexpressions across substitutions. -/

open Lean

private def spine (x : Expr) (n : Nat) :=
  (Array.range n).foldl (fun e i => mkApp2 (mkConst (.num `g i)) e e) x

run_meta do
  for n in #[1, 7, 8, 9, 24, 65, 129] do
    let x := mkFVar ⟨`x⟩
    let v := mkApp (mkConst `f) (mkBVar 0)
    let body := spine x n
    let pair := mkForall `y .default body body
    let abstracted := pair.abstract #[x]
    let t := abstracted.instantiate1 v
    let mut dom := t.bindingDomain!
    let mut cod := t.bindingBody!
    for k in [:n] do
      let f := mkConst (.num `g (n-k-1))
      for e in [dom, cod] do
        unless e.appFn!.appFn! == f && (unsafe ptrEq e.appFn!.appArg! e.appArg!) do
          throwError "lost sharing at {k} of {n}"
      dom := dom.appArg!
      cod := cod.appArg!
    unless (unsafe ptrEq dom v) && cod == mkApp (mkConst `f) (mkBVar 1) do
      throwError "incorrect result at binder depth one"
    unless (unsafe ptrEq body pair.bindingDomain!) && (unsafe ptrEq body pair.bindingBody!) do
      throwError "changed input"
