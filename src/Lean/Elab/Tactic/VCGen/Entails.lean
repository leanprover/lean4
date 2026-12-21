/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

prelude
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.RuleCache
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Meta.Sym.Util
public import Lean.Meta.Tactic.Replace
public import Std.WP
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.MaxFVar
import Lean.Meta.Sym.InstantiateS
import Init.Sym.Lemmas

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen.SpecAttr
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

/-!
Entailment-shaped goal decomposition for `pre ⊑ rhs` targets: unfolding `Triple`,
introducing excess state arguments and pure preconditions, reducing
exception-postcondition projections, and decomposing lattice connectives.
-/

namespace Lean.Elab.Tactic.VCGen


/-- Unfold `⦃P⦄ x ⦃Q; E⦄` into the underlying entailment `P ⊑ wp x Q E`. -/
public def unfoldTriple (goal : MVarId) : VCGenM MVarId := do
  let .goals [goal] ← (← read).backwardRules.tripleIntro.applyChecked goal
    | throwError "Failed to unfold the Triple target of {goal}"
  return goal

/-- The local `x` and the term `t` of an equation `x = t` whose `t` does not mention `x`. -/
public def fvarEq? (φ : Expr) : Option (FVarId × Expr) := do
  let_expr Eq _ x t := φ | none
  let .fvar xId := x | none
  if t.containsFVar xId then none
  return (xId, t)

/-- Apply precondition-intro rule `rule` to `goal`, leaving the goal `φ → ⊤ ⊑ rhs` for
`forallIntro?`. -/
public def introPre (rule : BackwardRule) (goal : MVarId) : VCGenM MVarId := do
  let .goals [goal] ← rule.applyChecked goal
    | throwError "Failed to apply precondition intro rule to {goal}"
  return goal

/-- Refold a meet upper adjoint `upperAdjoint (meet F) Q s⃗` on the RHS of `pre ⊑ rhs` to the Heyting
implication `(F ⇨ Q) s⃗`, rewriting `goal` and returning it with its new RHS, so it decomposes through
the clean pointwise `⇨` split instead of a generic frame for the excess state arguments. Returns `none` if the RHS is not a
meet upper adjoint. -/
def refoldHimpUpperAdjoint? (goal : MVarId) (rhs : Expr) :
    VCGenM (Option (MVarId × Expr)) :=
  rhs.withApp fun head args => do
    unless head.isConstOf ``Lean.Order.PreservesSup.upperAdjoint do return none
    let some slice := args[2]? | return none
    unless slice.isAppOf ``Lean.Order.meet do return none
    let some Q := args[3]? | return none
    let himp ← mkAppNS (← mkConstS ``Lean.Order.himp head.constLevels!)
      #[args[0]!, args[1]!, slice.appArg!, Q]
    let rhs' ← mkAppNS himp (args.extract 4 args.size)
    let target ← goal.getType
    let newTarget ← mkAppNS target.getAppFn (target.getAppArgs.set! 3 rhs')
    return some (← goal.replaceTargetDefEqFast newTarget, rhs')

/--
Decompose the head of the RHS of `pre ⊑ rhs` with its split in `latticeOps` or a registered
`@[frameproc]` operator: saturate it with the split's rewrites, close it with its terminal, and
build a frame for any excess state arguments. Returns `none` if no split applies.
-/
public def splitLatticeOp? (goal : MVarId) (rhs : Expr) :
    VCGenM (Option (List MVarId)) := do
  -- Refold a meet upper adjoint to `F ⇨ Q` up front, so the dispatch below takes the clean `⇨` path.
  let (goal, rhs) := (← refoldHimpUpperAdjoint? goal rhs).getD (goal, rhs)
  let some headName := rhs.getAppFn.constName? | return none
  let some op := latticeOps[headName]? | return none
  unless op.applies? rhs do return none
  let rule ← mkLatticeOpRuleCached rhs op
  match ← rule.applyChecked goal with
  | .goals goals => return some goals
  | .failed => return none

/-- Decompose a `∀`/`→` on the RHS of `pre ⊑ (∀ x, q x)` via `le_forall`. -/
public def splitForallLe? (goal : MVarId) (rhs : Expr) :
    VCGenM (Option (List MVarId)) := do
  unless rhs.isForall do return none
  match ← (← read).backwardRules.forallIntro.applyChecked goal with
  | .goals goals => return some goals
  | .failed => return none

/-- Rewrite `goal`'s target `b s₁ … sₙ ⊑ rhs` to `b' ⊑ rhs`. Here `b` is the head of `pre` with its
first `numBase` arguments, and `n` steps `pointwise σ τ τCL x : c x = c'` from `c : σ → τ` to
`c' : τ` lead from `b` to `b'`. -/
def reducePointwiseAppliedPre? (goal : MVarId) (target pre : Expr) (numBase : Nat)
    (pointwise : Expr → Expr → Expr → Expr → SymM Expr) : SymM (Option MVarId) := do
  unless pre.getAppNumArgs > numBase do return none
  let args := pre.getAppArgs
  let some carrier := args[0]? | return none
  let some instTop := args[1]? | return none
  -- `base` is the unapplied lifted element; `pre = base s₁ … sₙ`.
  let base := mkAppN pre.getAppFn (args.extract 0 numBase)
  -- Fold `pointwise` over the excess arguments: `acc : base s₁ … sᵢ = curBare`.
  let mut acc := mkApp2 (mkConst ``Eq.refl [← Sym.getLevel carrier]) carrier base
  let mut curApp := base   -- `base s₁ … sᵢ`, the LHS of `acc`
  let mut curBare := base  -- the RHS of `acc`
  let mut curTy := carrier
  let mut curCL := instTop
  for x in args.extract numBase args.size do
    let .forallE _ σ τ _ ← instantiateMVarsIfMVarAppS curTy | return none
    if τ.hasLooseBVars then return none
    unless curCL.isAppOf ``Lean.Order.instCompleteLatticePi do return none
    let .lam _ _ τCL _ := curCL.appArg! | return none
    let uσ ← Sym.getLevel σ
    let uτ ← Sym.getLevel τ
    -- `pw : curBare x = newBare`
    let pw ← pointwise σ τ τCL x
    let some (_, _, newBare) := (← Sym.inferType pw).eq? | return none
    -- `cf : curApp x = curBare x` (congrFun acc x), then `acc : curApp x = newBare`.
    let cf := mkApp6 (mkConst ``congrFun [uσ, uτ]) σ (.lam `x σ τ .default) curApp curBare acc x
    acc := mkApp6 (mkConst ``Eq.trans [uτ]) τ (mkApp curApp x) (mkApp curBare x) newBare cf pw
    curApp := mkApp curApp x
    curBare := newBare
    curTy := τ
    curCL := τCL
  -- `acc : pre = curBare`; lift through `· ⊑ rhs` and replace the target.
  let relArgs := target.getAppArgs
  let some α := relArgs[0]? | return none
  let some inst := relArgs[1]? | return none
  let some rhs := relArgs[3]? | return none
  let uα ← Sym.getLevel α
  -- `f := (· ⊑ rhs) : α → Prop`
  let f := Expr.lam `p α (mkApp4 target.getAppFn α inst (.bvar 0) rhs) .default
  let eqProof := mkApp6 (mkConst ``congrArg [uα, .succ .zero]) α (mkSort .zero) pre curBare f acc
  let newTarget := mkApp4 target.getAppFn α inst curBare rhs
  return some (← goal.replaceTargetEq newTarget eqProof)

/--
Reduce a precondition that is the bare top applied to the state arguments introduced by
`le_of_forall_le`, `(⊤ : σ₁ → … → σₙ → Prop) s₁ … sₙ`, to the bare `(⊤ : Prop)`, rewriting `goal`'s
target `pre ⊑ rhs` to `⊤ ⊑ rhs`. The equation `pre = ⊤` is built on demand by folding
`Lean.Order.top_apply` over the excess arguments and applied with `replaceTargetEq`.

The proof term is built directly with `mkApp`/`mkConst` and instances extracted from `pre`, avoiding
`mkAppM`/instance synthesis (both expensive and unable to unify `max`-of-universe-variable instance
levels in the abstract-monad setting). Returns `none` if `pre` is not the bare top applied to ≥ 1
argument, or its lattice instances are not in the expected `instCompleteLatticePi` shape (the caller
then falls through).
-/
public def reduceTopAppliedPre? (goal : MVarId) (target pre : Expr) : SymM (Option MVarId) := do
  unless pre.isAppOf ``Lean.Order.top do return none
  reducePointwiseAppliedPre? goal target pre 2 fun σ τ τCL x => do
    -- `(⊤ : σ → τ) x = (⊤ : τ)`
    return mkApp4 (mkConst ``Lean.Order.top_apply [← decLevel (← Sym.getLevel σ),
      ← decLevel (← Sym.getLevel τ)]) σ τ τCL x

/-- Reduce a precondition `(⌜φ⌝ : σ₁ → … → σₙ → τ) s₁ … sₙ` to `(⌜φ⌝ : τ)`. -/
public def reduceOfPropAppliedPre? (goal : MVarId) (target pre : Expr) : SymM (Option MVarId) := do
  unless pre.isAppOf ``Lean.Order.CompleteLattice.ofProp do return none
  let some φ := pre.getAppArgs[2]? | return none
  reducePointwiseAppliedPre? goal target pre 3 fun σ τ τCL x => do
    -- `(⌜φ⌝ : σ → τ) x = (⌜φ⌝ : τ)`
    return mkApp5 (mkConst ``Lean.Order.CompleteLattice.ofProp_apply [← decLevel (← Sym.getLevel τ),
      ← decLevel (← Sym.getLevel σ)]) σ τ τCL φ x

/-- Reduce a `Prop`-lattice goal `(⊤ : Prop) ⊑ φ` to the bare proposition `φ` via `top_le_prop`,
returning any other goal unchanged. The match on `Sort 0` keeps it to the `Prop` base lattice,
where the reduction is sound; entailments at an abstract lattice carrier pass through. -/
public def elimTopPre (goal : MVarId) : VCGenM MVarId := do
  let some (.sort .zero, _, pre, _) := (← goal.getType).app4? ``Lean.Order.PartialOrder.rel
    | return goal
  unless (← instantiateMVarsIfMVarAppS pre).isAppOf ``Lean.Order.top do return goal
  let .goals [goal] ← (← read).backwardRules.elimPre.apply goal
    | throwError "Failed to strip the `⊤ ⊑` wrapper of {goal}"
  return goal


end Lean.Elab.Tactic.VCGen
