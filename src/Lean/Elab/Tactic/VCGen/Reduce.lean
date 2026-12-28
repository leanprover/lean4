/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Meta.Sym.SymM
import Lean.Meta.WHNF
import Lean.Meta.Sym.Util
import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.AlphaShareBuilder
import Lean.Meta.Sym.Reduce

open Lean Meta Sym Sym.Internal

namespace Lean.Elab.Tactic.VCGen


/-!
SymM-level head-redex reducer used throughout VCGen.
-/

/--
Like `Meta.reduceProj?` but also `Sym.unfoldReducible`s the projected field when whnf
reduced the structure. Transparency is the caller's choice.
-/
def reduceProjAndUnfold? (e : Expr) : MetaM (Option Expr) := do
  let .proj _ idx s := e | return none
  let s' ← Lean.Meta.whnf s
  let some f ← Lean.Meta.projectCore? s' idx | return none
  if isSameExpr s s' then return some f else return some (← Sym.unfoldReducible f)

/--
Repeatedly reduces head redexes in `e`, cycling through the following reductions until
no further progress is made:

1. **Beta**: `(fun x₁ ... xₘ => b) a₁ ... aₙ` → `b[a₁/x₁, aₘ/xₘ] aₘ₊₁ ... aₙ`
2. **Iota**: `MyType.casesOn (MyType.ctor args) alts` → `altᵢ args`
   (matcher/recursor applied to a constructor, at reducible transparency)
3. **Proj-reduction**: `⟨a, b, c⟩.1` → `a` (kernel `.proj` nodes, at transparency `projTransparency`)
4. **Projection delta**: `Struct.field x` → `x.5` (unfolds projection *functions*,
   progress only if followed by proj-reduction)
5. **Metavariable substitution**: `?m a₁ ... aₙ` → `v a₁ ... aₙ` for an assigned `?m := v`, then beta

Returns `none` when no reduction was possible. Maintains maximal sharing via the `SymM`
sharing builders and `shareCommonInc`, and the SymM no-exposed-reducibles invariant.
-/
public partial def reduceHead? (e : Expr) (projTransparency : TransparencyMode := .instances) :
    SymM (Option Expr) :=
  withReducible <| go none e.getAppFn e.getAppRevArgs
  where
    go lastReduction f rargs := do
      match f with
      | .mdata _ f => go lastReduction f rargs
      | .app f a => go lastReduction f (rargs.push a)
      | .lam .. =>
        if rargs.size = 0 then return lastReduction
        let e' ← betaRevS f rargs
        go (some e') e'.getAppFn e'.getAppRevArgs
      | .const name .. =>
        -- projections
        if ← isProjectionFn name then
          let some e' ← Meta.unfoldDefinition? (mkAppRev f rargs) | return lastReduction
          let e' ← Sym.shareCommonInc e'
          go lastReduction e'.getAppFn e'.getAppRevArgs  -- intentional lastReduction! see docstring
        -- iota reduction: match/recursor with concrete discriminant
        else if let some e' ← Sym.reduceMatcherApp? (mkAppRev f rargs) then
          go (some e') e'.getAppFn e'.getAppRevArgs
        else
          pure lastReduction
      | .proj .. =>
        match ← withTransparency projTransparency <| reduceProjAndUnfold? f with
        | some f' =>
          let f' ← Sym.shareCommonInc f'
          let e' ← mkAppRevS f' rargs
          go (some e') e'.getAppFn e'.getAppRevArgs
        | none    => pure lastReduction
      | .mvar mvarId =>
        let some v ← getExprMVarAssignment? mvarId | pure lastReduction
        let e' ← betaRevS (← Sym.shareCommon v) rargs
        go (some e') e'.getAppFn e'.getAppRevArgs
      | _ => pure lastReduction

/--
Contracts the head projection of `e` at instance transparency. For `instance : C := { f := g }`, the
program `C.f n` becomes `g n`.
-/
public def reduceProjInst? (e : Expr) : SymM (Option Expr) := do
  let some e' ← withDefault <| Meta.unfoldDefinition? e | return none
  let some f ← withReducibleAndInstances <| reduceProjAndUnfold? e'.getAppFn | return none
  return some (← Sym.shareCommonInc (f.betaRev e'.getAppRevArgs))

public def reduceHead (e : Expr) : SymM Expr :=
  return (← reduceHead? e).getD e

end Lean.Elab.Tactic.VCGen
