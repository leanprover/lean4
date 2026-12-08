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

-- Test that `delabDoElems` annotates `let` and `have` binders in `do` blocks.
/--
info: ⟪1|do
  let ⟪2|x⟫ ← ⟪17|some ⟪69|1⟫⟫
  let ⟪3|y⟫ : ⟪84|Nat⟫ := ⟪85|x⟫
  have ⟪8|z⟫ : ⟪344|Nat⟫ := ⟪345|y⟫
  ⟪346|pure ⟪1385|z⟫⟫⟫
1: (type := Option Nat)
2: (type := Nat)
3: (type := Nat)
8: (type := Nat)
17: (type := Option Nat)
69: (type := Nat)
84: (type := Type)
85: (type := Nat)
344: (type := Type)
345: (type := Nat)
346: (type := Option Nat)
1385: (type := Nat)
-/
#guard_msgs in
#delab_infos (do let x ← some 1; let y := x; have z := y; return z)

-- Test that `delabAppMatch` annotates discriminant binders.
/--
info: ⟪1|match ⟪257|true⟫, ⟪11|ha⟫ : ⟪65|true⟫, ⟪12|hb⟫ : ⟪17|true⟫ with
| ⟪275101537601|x⟫, ⟪68775384401|y⟫, ⟪17193846101|x_1⟫ => ⟪5461|0⟫⟫
1: (type := Nat)
2: (type := Bool)
3: (type := Bool)
8: (type := Bool)
9: (type := Bool)
10: (type := Bool)
11: (type := true = y)
12: (type := true = x_1)
17: (type := Bool)
65: (type := Bool)
257: (type := Bool)
1025: (type := Type)
5461: (type := Nat)
65620: (type := Type)
65621: (type := Type)
17193846101: (type := Bool)
68775384401: (type := Bool)
275101537601: (type := Bool)
-/
#guard_msgs in
#delab_infos match true, ha : true, hb : true with | x, y, _ => 0
