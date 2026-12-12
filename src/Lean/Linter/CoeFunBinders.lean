/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller
-/
module

prelude
public import Lean.Linter.Basic
public import Lean.Linter.Util

public section

namespace Lean.Linter
open Elab Command Meta Term

/--
Enables the `coeFunBinders` linter, which warns when a `CoeFun` instance does not have
agreement of binder kinds between the coerced value and the class's reported coerced type.
-/
register_builtin_option linter.coeFunBinders : Bool := {
  defValue := true
  descr := "enable the `coeFunBinders` linter, which warns when a `CoeFun` instance does not have \
    agreement of binder kinds between the coerced value and the class's reported coerced type."
}

namespace CoeFunBinders

/--
Check that the binder infos and annotations agree.
We're not currently checking that outparam/autoparam values are equivalent.
We're also not currently validating binder names even though named arguments are part of a function's interface.
-/
private def compareBinders (ty1 ty2 : Expr) : Bool :=
  match ty1, ty2 with
  | .forallE _ d1 b1 bi1, .forallE _ d2 b2 bi2 =>
    bi1 == bi2
      && d1.isOptParam == d2.isOptParam
      && d1.isAutoParam == d2.isAutoParam
      && compareBinders b1 b2
  | .forallE .., _ => false
  | _, .forallE .. => false
  | _, _ => true

/--
Lints `CoeFun` instances, making sure the type of the coerced value and the type of the instance
itself agree. The type of the value itself is used for elaboration, and it is confusing if the type
visible in the `CoeFun` definition itself is not accurate (e.g. implicitness affects the outcome
of elaboration). See https://github.com/leanprover/lean4/issues/6124
-/
def coeFunBindersLinter : Linter where run := withSetOptionIn fun _ => do
  unless getLinterValue linter.coeFunBinders (← getLinterOptions) do
    return
  if (← get).messages.hasErrors then
    return
  let env ← getEnv
  for t in ← getInfoTrees do
    for declName in getDeclsByBody t do
      let some info := env.find? declName | continue
      unless info.isDefinition do continue
      let some value := info.value? | continue
      unless info.type.getForallBody.isAppOfArity ``CoeFun 2 do continue
      unless isInstanceCore env declName do continue
      liftTermElabM do
        forallTelescope info.type fun xs type => do
          let α := type.appFn!.appArg!
          let γ := type.appArg!
          withLocalDeclD `f α fun f => do
            let coeVal ← mkAppOptM ``CoeFun.coe #[α, γ, mkAppN value xs, f]
            let (expandedVal, _) ← expandCoe coeVal
            let coeTy ← forallTelescopeReducing (← inferType coeVal) fun xs t => mkForallFVars xs t
            let expandedTy ← forallTelescopeReducing (← inferType expandedVal) fun xs t => mkForallFVars xs t
            unless compareBinders coeTy expandedTy do
              logLintIf linter.coeFunBinders (← getRef) m!"\
                `{.ofConstName ``CoeFun}` instance `{.ofConstName declName}` has a value whose type\
                {indentExpr expandedTy}\n\
                differs in binder kinds or optional/auto parameters from the type\
                {indentExpr coeTy}\n\
                that appears in the type of the instance.\
                \n\n\
                Differences in binder kinds can lead to differences in elaboration. \
                Ensure the types agree to avoid confusion."

builtin_initialize addLinter coeFunBindersLinter

end CoeFunBinders
end Lean.Linter
