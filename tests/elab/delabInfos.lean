import Lean.Elab.Command

/-! Tests whether correct `Elab.Info` is attached by delaborators. -/

set_option linter.unusedVariables false

open Lean Elab Meta

/-- Formats an `Elab.Info` as a concise string for test output. -/
def formatInfo (info : Info) : MetaM Format := do
  match info with
  | .ofTermInfo ti | .ofDelabTermInfo { toTermInfo := ti, .. } =>
    let kindPrefix :=
      if ti.stx.getKind == Parser.Term.identProjKind then "(kind := proj) "
      else ""
    Meta.withLCtx ti.lctx {} do
      let ty ← inferType ti.expr
      return s!"{kindPrefix}(type := {← PrettyPrinter.ppExpr ty})"
  | .ofFieldInfo fi =>
    return s!"(kind := field) {fi.projName}"
  | info =>
    return s!"{info.stx}"

def showDelabInfos (e : Expr) : TermElabM Unit := do
  let { fmt, infos } ← PrettyPrinter.ppExprWithInfos e
  let mut msg := m!"{go fmt}"
  for (n, i) in infos do
    msg := m!"{msg}\n{n}: {← formatInfo i}"
  logInfo msg
where
  go : Format → Format
  | .tag n f => f!"⟪{n}|{go f}⟫"
  | .nest i f => .nest i (go f)
  | .append f₁ f₂ => .append (go f₁) (go f₂)
  | .group f b => .group (go f) b
  | fmt => fmt

elab "#delab_infos " t:term : command => Command.runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  showDelabInfos e

-- Test that `delabDIte` annotates the condition binder.
/--
info: ⟪1|if ⟪2|h⟫ : ⟪257|⟪4113|1⟫ = ⟪1029|0⟫⟫ then ⟪69|true⟫ else ⟪21|false⟫⟫
1: (type := Bool)
2: (type := 1 = 0)
21: (type := Bool)
69: (type := Bool)
257: (type := Prop)
1029: (type := Nat)
4113: (type := Nat)
-/
#guard_msgs in
#delab_infos if h : 1 = 0 then true else false
