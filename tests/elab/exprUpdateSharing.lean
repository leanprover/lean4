module
import Lean

/-! Check that expression traversals preserve shared children and binder information when rebuilding
nodes, and reuse the original nodes when no child changes. -/

open Lean Meta

private def wrap (x : Expr) : Expr :=
  let shared := mkProj `Prod 1 (mkMData (MData.empty.set `tag true) (mkApp x x))
  mkHave `h shared shared (mkLet `a x (mkBVar 0)
    (mkLambda `b .strictImplicit (mkBVar 1) (mkForall `c .instImplicit shared x)))

private def checkResult (result expected : Expr) : MetaM Unit := do
  unless Expr.equal result expected do
    throwError "incorrect expression after rebuilding"
  unless unsafe ptrEq result.letType! result.letValue! do
    throwError "lost sharing between the type and value"

run_meta do
  let x := mkFVar ⟨`x⟩
  let input := wrap x
  unless unsafe ptrEq input (input.replace fun _ => none) do
    throwError "rebuilt an unchanged expression"
  let value := mkNatLit 42
  let expected := wrap value
  checkResult (input.replace fun e => if e == x then some value else none) expected
  checkResult ((input.abstract #[x]).instantiate1 value) expected
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign value
  checkResult (← instantiateMVars (wrap m)) expected
  let atLevel := fun u => wrap (mkApp (mkConst `f [u]) (mkSort u))
  checkResult ((atLevel (.param `u)).instantiateLevelParams [`u] [1]) (atLevel 1)

-- Inferring the recursor's implicit index rebuilds the enclosing binders.
-- The strict implicit and instance parameters must keep their annotations.
private inductive Indexed (α : Type u) ⦃x : α⦄ [inst : Inhabited α] : Nat → Type u where
  | mk (a : α) : @Indexed α x inst 0

run_meta do
  let ty ← ofExceptKernelException <| Kernel.check (← getEnv) {} (mkConst ``Indexed.rec [1, 2])
  forallTelescope ty fun xs _ => do
    let infos ← xs.mapM fun x => x.fvarId!.getBinderInfo
    unless infos == #[.implicit, .strictImplicit, .instImplicit, .implicit, .default, .implicit, .default] do
      throwError "unexpected recursor binder information: {repr infos}"
    let #[α, x, inst, _, _, i, major] := xs | throwError "unexpected recursor type: {ty}"
    unless (← inferType α) == mkSort 3 &&
        (← inferType major) == mkApp4 (mkConst ``Indexed [2]) α x inst i do
      throwError "incorrect universe substitution in recursor type: {ty}"

-- Substitute an open argument under a lambda and a have. Only the outer variable
-- should be lifted, and both occurrences at the same depth should share a result.
run_meta do
  let nat := mkConst ``Nat
  let add := mkApp2 (mkConst ``Nat.add)
  let arg (i : Nat) :=
    let f := mkLambda `b .default nat (add (mkBVar 0) (mkBVar (i + 2)))
    mkLet `a nat (mkBVar i) (mkApp f (mkBVar 0))
  let body (v w : Expr) := mkLambda `y .implicit nat (mkHave `h nat v (add w w))
  withLocalDeclD `x nat fun x => do
    let ty := mkForall `y .implicit nat nat
    let pending ← mkFreshExprMVar ty
    pending.mvarId!.assign (body x x)
    let delayed ← mkFreshExprSyntheticOpaqueMVar (← mkArrow nat ty)
    assignDelayedMVar delayed.mvarId! #[x] pending.mvarId!
    let result ← instantiateMVars (mkLambda `n .default nat (mkApp delayed (arg 0)))
    unless Expr.equal result (mkLambda `n .default nat (body (arg 1) (arg 2))) do
      throwError "incorrect lifting in delayed substitution: {result}"
    let sum := result.bindingBody!.bindingBody!.letBody!
    unless unsafe ptrEq sum.appFn!.appArg! sum.appArg! do
      throwError "duplicated lifted argument"
