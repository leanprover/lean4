module
import Lean

/-! Check the kernel's `cheap_beta_reduce` when inferring lambda and let types. -/

open Lean Meta

-- When checking `fun h : t => h`, the kernel applies cheap beta reduction to the
-- inferred type of the body. Definitional equality would hide a missed reduction.
private def checkBody (t expected : Expr) : MetaM Unit := do
  let term := mkLambda `h .default t (mkBVar 0)
  let ty ← ofExceptKernelException <| Kernel.check (← getEnv) (← getLCtx) term
  unless ty.bindingBody! == expected do
    throwError "for {t}, expected {expected}, got {ty.bindingBody!}"

run_meta do
  let nat := mkConst ``Nat
  -- Try zero, one and several extra arguments, including both sides of the
  -- argument buffer's inline capacity. Distinct literals expose any reversal.
  for n in [0, 1, 2, 16, 17] do
    let family ← mkArrowN (Array.replicate n nat) (mkSort 1)
    let extra := (Array.range n).map mkRawNatLit
    withLocalDeclD `a family fun a =>
    withLocalDeclD `b family fun b =>
    withLocalDeclD `c family fun c => do
      let app (body : Expr) :=
        let f := Nat.iterate (mkLambda `x .default family) 3 body
        mkAppN (mkApp3 f a b c) extra
      -- (fun x y z => y) a b c ...  reduces to  b ...
      checkBody (app (mkBVar 0)) (mkAppN c extra)
      checkBody (app (mkBVar 1)) (mkAppN b extra)
      checkBody (app (mkBVar 2)) (mkAppN a extra)
      -- A body independent of the three binders only needs the extra arguments.
      checkBody (app b) (mkAppN b extra)

run_meta do
  let type := mkSort 1
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let prod := mkConst ``Prod [0, 0]
  let id := mkLambda `x .default type (mkBVar 0)
  checkBody (mkApp id nat) nat
  -- The selected argument is itself a partial application.
  let select := mkLambda `f .default (← mkArrow type type) (mkBVar 0)
  checkBody (mkApp2 select (mkApp prod nat) bool) (mkApp2 prod nat bool)
  -- Substituting into a compound body is outside the cheap path, even with
  -- an extra argument. Metadata and lets at the head also block reduction.
  let compound := mkLambda `x .default type (mkApp prod (mkBVar 0))
  for t in [mkApp2 compound nat bool, mkApp (mkMData {} id) nat,
            mkApp (mkLet `f (← mkArrow type type) id (mkBVar 0)) nat] do
    checkBody t t

  -- In `let x : (fun _ : Type => Nat) Bool := 0; x`, the unused let drops out
  -- and the constant function reduces to Nat.
  let t := mkApp (mkLambda `x .default type nat) bool
  let term := mkLet `x t (mkRawNatLit 0) (mkBVar 0)
  let ty ← ofExceptKernelException <| Kernel.check (← getEnv) {} term
  unless ty == nat do throwError "expected Nat, got {ty}"
