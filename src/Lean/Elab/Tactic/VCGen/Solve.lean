/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

prelude
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Simp
public import Lean.Elab.Tactic.VCGen.RuleCache
public import Lean.Elab.Tactic.VCGen.Entails
public import Lean.Elab.Tactic.VCGen.JoinPoint
public import Lean.Elab.Tactic.VCGen.BinderName
public import Lean.Meta.Sym.InstantiateS
public import Lean.Meta.Sym.Simp.App
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.LitValues
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Elab.Do.Basic

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen.SpecAttr
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Lean.Elab.Tactic.VCGen

/-!
The main `solve` step. Runs once per worklist iteration and either fully
decomposes the current goal into subgoals, or reports why no further
progress is possible (`SolveResult`).
-/


/-- The reason why no further VC generation progress is possible on the current goal. -/
public inductive SolveResult.StopReason where
  /-- Out of fuel. -/
  | outOfFuel
  /-- `until <pat>` matched. -/
  | untilPatternMatched (m : Expr)
  /-- The target was not of the form `pre ⊑ rhs`. -/
  | noEntailment (target : Expr)
  /-- The target was of the form `pre ⊑ rhs`, but we couldn't make further progress. -/
  | noProgress (pre rhs : Expr)
  /-- No spec applicable to the program `e` in `pre ⊑ wp e post eposts s₁ ... sₙ` was found; `thms`
  are the candidates that were tried. Reached only when `errorOnMissingSpec` is `false`. -/
  | noSpecFound (e : Expr) (monad : Expr) (thms : Array SpecTheorem)

/-- The result of one `solve` step of VC generation. -/
public inductive SolveResult where
  /-- Successfully decomposed the goal. These are the subgoals, sharing `scope`. `note?` are the
  annotations of a `do` note that the step removed from the program (see `noteParts?`), and `spec?`
  is the `wp` application of the goal when the step applied a spec to it. `postSide` are the
  subgoals of that spec application that state the postconditions, which continue with the code
  after the program. -/
  | goals (scope : Scope) (subgoals : List MVarId) (note? : Option (Array (Syntax × Expr)) := none)
      (spec? : Option WPApp := none) (postSide : Array MVarId := #[])
  /-- No further progress possible; emit the current goal as a VC. -/
  | stop (reason : SolveResult.StopReason)

/-- The annotations of the `do` note on the program `e` (see `Lean.Elab.Do.vcgenNote?`), each with
its term: the annotations note the last arguments of the program, in order. -/
public def noteParts? (e : Expr) : MetaM (Option (Array (Syntax × Expr))) := do
  let some refs ← Lean.Elab.Do.vcgenNote? e | return none
  let args := e.consumeMData.getAppArgs
  unless refs.size ≤ args.size do return none
  return some (refs.zip (args.extract (args.size - refs.size) args.size))

def isDuplicable (e : Expr) : Bool := match e with
  | .bvar .. | .mvar .. | .fvar .. | .const .. | .lit .. | .sort .. => true
  | .mdata _ e | .proj _ _ e => isDuplicable e
  | .lam .. | .forallE .. | .letE .. => false
  | .app .. => e.isAppOf ``OfNat.ofNat || (Sym.getBitVecValue? e).run.isSome
    || (Sym.getCharValue? e).run.isSome

/-- Strip an annotation, such as the `noImplicitLambda` metadata a tactic `have`/`let`/`suffices`
leaves on the goal, so later strategies and the backward rules they invoke see the bare target. -/
def consumeMData? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  unless target.isMData do return none
  return some (← goal.replaceTargetDefEqFast target.consumeMData)

/-- Apply the backward rule `rule` of a `@[vcgen_rintro]` rule to `goal`. The types of the new goals
are instantiated, so that the rule parameter `G` is beta-reduced at its arguments. -/
def applyRIntroRule (goal : MVarId) (rule : BackwardRule) : VCGenM (Option (List MVarId)) := do
  let .goals gs ← rule.apply goal | return none
  some <$> gs.mapM fun g => do
    let ty ← g.getType
    let ty' ← instantiateMVarsS ty
    if isSameExpr ty ty' then return g
    g.replaceTargetDefEqFast ty'

/-- Strategy 1a: apply the first of the `@[vcgen_rintro]` rules `entries`, in priority order, that
applies to the target of `goal`. -/
def applyRIntroRules (goal : MVarId) (entries : Array RIntroEntry) :
    VCGenM (Option (List MVarId)) := do
  for entry in entries.insertionSort (·.prio > ·.prio) do
    if let some gs ← applyRIntroRule goal (← mkBackwardRuleForRIntroCached entry) then
      trace[Elab.Tactic.Do.vcgen] "Applied rintro rule {entry.declName}"
      return some gs
    trace[Elab.Tactic.Do.vcgen] "Rintro rule {entry.declName} does not apply"
  return none

/-- Record in `scope.eqs` the hypotheses `h : x = t` for a local `x` among the local
declarations of `goal` from index `start` on, and in `scope.substs` those that no other local
mentions `x` in. -/
def recordEqs (scope : Scope) (goal : MVarId) (start : Nat) : VCGenM Scope := goal.withContext do
  let lctx ← getLCtx
  let scope' := lctx.foldl (start := start) (init := scope) fun scope d =>
    match fvarEq? d.type with
    | some (xId, t) =>
      let scope := { scope with eqs := scope.eqs.insert xId (t, d.fvarId) }
      let start := (lctx.find? xId).elim 0 (·.index + 1)
      let mentioned := lctx.foldl (start := start) (init := false) fun b d' => b ||
        d'.fvarId != d.fvarId && (d'.type.containsFVar xId || d'.value?.any (·.containsFVar xId))
      -- A metavariable in `t` can later be assigned a term that mentions `x`.
      if mentioned || t.hasMVar then scope
      else { scope with substs := scope.substs.insert xId (t, d.fvarId) }
    | none => scope
  return scope'

/-- Strategy 1: simp the target, then introduce its binders. One pass over the binders matches each
`∀` binder against the `@[vcgen_rintro]` rules once. A matching rule destructures the binder, and
the binders between two matches are introduced at once. The introduced equations `x = t` are
recorded in `Scope.eqs`. -/
def forallIntro? (scope : Scope) (oldGoal : MVarId) (target : Expr) :
    VCGenM (Option (Scope × List MVarId)) := do
  unless target.isForall do return none
  let oldGoal ← instantiateBinderDomains oldGoal
  let start := (← oldGoal.getDecl).lctx.numIndices
  let mut goal ← match ← scope.simpGoal Sym.Simp.simpTelescope oldGoal with
    | .closed => return some (scope, [])
    | .goal goal => pure goal
    | .noProgress => pure oldGoal
  let rintros := (← read).rintros
  let mut e ← goal.getType
  let mut n := 0
  repeat
    match e with
    | .forallE _ _ b _ =>
      let entries := Sym.getMatch (← getMCtx) rintros e
      unless entries.isEmpty do
        goal ← introsHygienicN goal n
        n := 0
        if let some gs ← applyRIntroRules goal entries then
          return some (← recordEqs scope goal start, gs)
      n := n + 1
      e := b
    | .letE _ _ _ b _ =>
      n := n + 1
      e := b
    | _ => break
  goal ← introsHygienicN goal n
  if goal == oldGoal then
    throwError "Failed to intro forall target {goal}"
  return some (← recordEqs scope goal start, [goal])

/-- Strategy 2: zeta-substitute a duplicable top-level `let` in the target, otherwise
introduce it into the local context. -/
def targetLetIntro? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let .letE name _ val body _ := target | return none
  if isDuplicable val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    return some (← goal.replaceTargetDefEqFast (← Sym.instantiateRevBetaS body #[val]))
  else
    trace[Elab.Tactic.Do.vcgen] "let-intro: {name}"
    return some (← introsHygienic goal)

/-- Give the `Triple` target `goal` the value type that its `WP` instance fixes as an `outParam`.
The postcondition of `⦃P⦄ readReg R.a ⦃fun v _ => v = (0 : Nat)⦄` elaborates before the instance
`EStateM.wpInst Unit σ (T R.a)`, so the triple has value type `Nat`. The new target has value type
`T R.a`. -/
def normalizeTripleValue (goal : MVarId) (target : Expr) : VCGenM MVarId := do
  let args := target.getAppArgs
  let some inst := args[7]? | return goal
  let_expr Std.WP.WP _ value _ _ _ _ := ← Sym.inferType inst | return goal
  let value ← shareCommon (← Sym.unfoldReducible value)
  if value == args[3]! then return goal
  goal.replaceTargetDefEqFast (← mkAppNS target.getAppFn (args |>.set! 3 value))

/-- Strategy 3: unfold a `Triple` target into the underlying lattice entailment. -/
def tripleUnfold? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  unless target.isAppOf ``Triple do return none
  return some (← unfoldTriple (← normalizeTripleValue goal target))

/-- Strategy 3b: turn a bare `wp` application target (a `Prop`) into `⊤ ⊑ wp …`. Entry-point
goals produced by the `of_run_eq_wp` lemmas have this shape. -/
def bareWPToLe? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let some _ := isWPApp? target | return none
  let newTarget ← mkAppM ``PartialOrder.rel #[← mkAppOptM ``Lean.Order.top #[mkSort 0, none], target]
  let newTarget ← shareCommon newTarget
  let g ← liftMetaM <| mkFreshExprSyntheticOpaqueMVar newTarget
  goal.assign (mkApp2 (mkConst ``Lean.Order.of_top_le_prop) target g)
  return some g.mvarId!

/-- Strategy 4: close a reflexive entailment `pre ⊑ pre` by applying `PartialOrder.rel_refl`.
Runs before the precondition lift so a spec handoff `pre ⊑ specPre` closes by unification rather
than an assumption search. The pattern matcher keeps synthetic-opaque invariant holes rigid, so
`⊤ ⊑ ?inv args` is left untouched. -/
def rfl? (goal : MVarId) : VCGenM (Option (List MVarId)) := do
  let .goals gs ← (← read).backwardRules.refl.apply goal | return none
  trace[Elab.Tactic.Do.vcgen] "Solved by rfl {goal}"
  return some gs

/-- The most recently lifted pure precondition (cached in `Scope.lastLiftedPre?`) whose type is
the same hash-consed expression as `e`, or `none`. Must run in `goal`'s context. -/
def liftedPreFor? (scope : Scope) (e : Expr) : VCGenM (Option LocalDecl) := do
  let some fvarId := scope.lastLiftedPre? | return none
  let some hyp := (← getLCtx).find? fvarId | return none
  unless isSameExpr e hyp.type do return none
  trace[Elab.Tactic.Do.vcgen] "Solved by lifted hypothesis {hyp.userName}"
  return some hyp

/-- Strategy 10: close `pre ⊑ φ` on the `Prop` lattice against the most recently lifted pure
precondition. Runs after lattice decomposition, so `φ` is an opaque proposition rather than a
lattice connective. This is one comparison against one hypothesis, not an assumption search. -/
def liftedHyp? (scope : Scope) (goal : MVarId) (α pre rhs : Expr) :
    VCGenM (Option (List MVarId)) :=
  goal.withContext do
    unless α.isProp do return none
    let some hyp ← liftedPreFor? scope rhs | return none
    goal.assign (← mkAppM ``Lean.Order.le_prop_of_right #[pre, rhs, hyp.toExpr])
    return some []

/-- Close a bare `Prop` residual, such as the subgoal of the `⌜φ⌝` lattice rule, against the
most recently lifted pure precondition. Runs when the target is not a lattice entailment,
just before it would be classified as a VC. -/
def liftedHypBare? (scope : Scope) (goal : MVarId) (target : Expr) :
    VCGenM (Option (List MVarId)) :=
  goal.withContext do
    let some hyp ← liftedPreFor? scope target | return none
    goal.assign hyp.toExpr
    return some []

/-- Replace the `i`-th argument of the application `e`, which has `n` arguments. -/
def setAppArg (e : Expr) (i n : Nat) (v : Expr) : Expr :=
  match e with
  | .app f a => if n == i + 1 then e.updateApp! f v else e.updateApp! (setAppArg f i (n-1) v) a
  | _ => e

/-- Instantiate an assigned metavariable in the program of the `wp` application `rhs`. -/
def instantiateWPProg? (rhs : Expr) : VCGenM (Option Expr) := do
  unless rhs.hasMVar do return none
  let n := rhs.getAppNumArgs
  unless n > 7 && rhs.getAppFn.isConstOf ``Std.WP.wp do return none
  let prog := rhs.getArg! 7 n
  let prog' ← instantiateMVarsIfMVarAppS prog
  if isSameExpr prog prog' then return none
  return some (← shareCommon (setAppArg rhs 7 n prog'))

/-- Instantiate assigned head metavariables in the goal's entailment, so the shape tests in the
following steps see the assigned form. -/
def instantiateGoal? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let_expr c@PartialOrder.rel α inst pre rhs := target | return none
  let α' ← reduceHead α
  let pre' ← reduceHead pre
  let rhs' ← reduceHead rhs
  let rhs' := (← instantiateWPProg? rhs').getD rhs'
  if isSameExpr α α' && isSameExpr pre pre' && isSameExpr rhs rhs' then return none
  return some (← goal.replaceTargetDefEqFast (← mkAppNS c #[α', inst, pre', rhs']))

/-- Strategy 5: cancel a redundant `P ⊓ ⊤` precondition via `meet_top_le_of_le`, leaving `P ⊑ rhs`.
Such a precondition arises when `himp_complete` splits `⊤ ⊑ a ⇨ b` into `a ⊓ ⊤ ⊑ b`. -/
def stripMeetTopPre? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr Lean.Order.meet _l _inst _P top := pre | return none
  unless top.isAppOf ``Lean.Order.top do return none
  let .goals [g] ← (← read).backwardRules.meetTop.applyChecked goal
    | throwError "Failed to cancel the `⊓ ⊤` precondition of {goal}"
  return some g

/-- Strategy 5: turn an embedded pure precondition `⌜φ⌝` into the hypothesis `φ`, leaving `⊤` as the
residual precondition. Runs before state-argument introduction, which would otherwise leave `⌜φ⌝`
applied to the introduced arguments. -/
def ofPropPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr CompleteLattice.ofProp _l _inst φ := pre | return none
  if φ.isTrue then return none
  return some (← introPre (← read).backwardRules.ofPropPreIntro goal)

/-- Strategy 5: turn the pure `φ` of a `⌜φ⌝ ⊓ P` precondition into the hypothesis `φ`, leaving
`P ⊑ rhs`. -/
def ofPropMeetPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr Lean.Order.meet _l _inst lhs _rest := pre | return none
  let_expr CompleteLattice.ofProp _l' _inst' _φ := lhs | return none
  return some (← introPre (← read).backwardRules.ofPropMeetPreIntro goal)

/-- Strategy 5: eliminate an `iSup` precondition via `iSup_le`, leaving the pointwise entailment
`∀ i, P i ⊑ rhs` for `∀`-introduction. -/
def iSupPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  unless pre.isAppOfArity ``Lean.Order.iSup 4 do return none
  let .goals [g] ← (← read).backwardRules.iSupPreIntro.applyChecked goal
    | throwError "Failed to eliminate the `iSup` precondition of {goal}"
  return some g

/-- Strategy 7: turn a bare `Prop` precondition `φ ⊑ rhs` into the hypothesis `φ` via
`le_of_imp_top_le`, leaving `φ → ⊤ ⊑ rhs`. Runs after `True` and `⊤` preconditions are handled, so
`φ` carries information worth keeping. -/
def barePreIntro? (goal : MVarId) (α pre : Expr) : VCGenM (Option MVarId) := do
  unless α.isProp do return none
  if pre.isAppOf ``Lean.Order.top then return none
  return some (← introPre (← read).backwardRules.propPreIntro goal)

/-- Strategy 7: replace a `True` precondition by `⊤` via `true_le_of_top_le`, or reduce a lifted
`⊤ s₁ … sₙ` precondition (the bare top applied to the state arguments introduced by
`le_of_forall_le`) to the bare `⊤` via a `top_apply` rewrite. Either way the goal follows the `⊤`
path instead of lifting into the local context, and a `⊤`-precondition VC reaches `elimTopPre` in the
bare form that `top_le_prop` can strip. -/
def normalizePreToTop? (goal : MVarId) (pre target : Expr) : VCGenM (Option (List MVarId)) := do
  if pre.isTrue then
    let .goals [g] ← (← read).backwardRules.truePreIntro.applyChecked goal
      | throwError "Failed to apply {.ofConstName ``Lean.Order.true_le_of_top_le} to{indentExpr target}"
    return some [g]
  if let some g ← reduceTopAppliedPre? goal target pre then
    return some [g]
  return none

/-- `MatcherApp.toExpr` with the `SymM` builders, so that the application shares its parts. -/
def _root_.Lean.Meta.MatcherApp.toExprS (m : MatcherApp) : SymM Expr := do
  mkAppNS (← mkConstS m.matcherName m.matcherLevels.toList)
    (m.params ++ #[m.motive] ++ m.discrs ++ m.alts ++ m.remaining)

/-- Reduce the matcher application `e` with a hypothesis `h : x = t` of `scope.eqs` for one of
its discriminants `x`, when the matcher reduces once `t` replaces `x`. Returns the reduct `e'` and a
proof of `e = e'`. -/
def reduceMatchByEq? (scope : Scope) (splitInfo : Lean.Elab.Tactic.Do.SplitInfo) (e : Expr) :
    VCGenM (Option (Expr × Expr)) := do
  let .matcher matcherApp := splitInfo | return none
  if scope.eqs.isEmpty || splitInfo.resTy.isNone then return none
  for h : i in [:matcherApp.discrs.size] do
    let x := matcherApp.discrs[i]
    let .fvar xId := x | continue
    let some (t, hId) := scope.eqs.get? xId | continue
    let withDiscr (d : Expr) : MatcherApp := { matcherApp with discrs := matcherApp.discrs.set! i d }
    let some e' ← reduceHead? (← (withDiscr t).toExprS) | continue
    let xTy ← Sym.inferType x
    let eTy ← Sym.inferType e
    let f := mkLambda `x .default xTy (withDiscr (.bvar 0)).toExpr
    let prf := mkApp6 (mkConst ``congrArg [← Sym.getLevel xTy, ← Sym.getLevel eTy])
      xTy eTy x t f (.fvar hId)
    return some (e', prf)
  return none

/-- Rewrite the target `C a` of `goal` to `target'`, which is `C a'`, by `congrArg C prf`, where
`prf : a = a'` and `C : α → Prop`. -/
def replaceTargetCongr (goal : MVarId) (α a a' C target' prf : Expr) : VCGenM MVarId := do
  let target ← goal.getType
  let g' ← liftMetaM <| mkFreshExprSyntheticOpaqueMVar target' (← goal.getTag)
  let hEq := mkApp6 (mkConst ``congrArg [← Sym.getLevel α, Level.one]) α (mkSort Level.zero) a a' C prf
  goal.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) target target' hEq g')
  return g'.mvarId!

/-- The binder domains of the first `n` binders of `ty`, when none of them depends on an earlier
one and the type after them depends on none of them. -/
def nonDependentDomains? (ty : Expr) (n : Nat) : Option (Array Expr) :=
  go ty n #[]
where
  go (ty : Expr) : Nat → Array Expr → Option (Array Expr)
    | 0, acc => some acc
    | n+1, acc => do
      let .forallE _ d b _ := ty | none
      if b.hasLooseBVars then none
      go b n (acc.push d)

/-- Strategies 5 and 8: split an `ite`/`dite`/`cond`/match application in the precondition (when
`inPre`) or on the right-hand side of `pre ⊑ rhs`. -/
def assertionMatch? (scope : Scope) (goal : MVarId) (target : Expr) (inPre : Bool) :
    VCGenM (Option (List MVarId)) := do
  let_expr c@PartialOrder.rel α inst pre rhs := target | return none
  let e := if inPre then pre else rhs
  let some splitInfo ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? e | return none
  if let some (e', prf) ← reduceMatchByEq? scope splitInfo e then
    let target' ← if inPre then mkAppNS c #[α, inst, e', rhs] else mkAppNS c #[α, inst, pre, e']
    let targetC := if inPre then mkApp4 c α inst (.bvar 0) rhs else mkApp4 c α inst pre (.bvar 0)
    return some [← replaceTargetCongr goal α e e' (mkLambda `a .default α targetC) target' prf]
  -- When every discriminant is closed, the `Sym.Simp.reduceControl` simproc of the verification
  -- condition simp set decides the split application.
  unless splitInfo.discriminants.any (·.hasFVar) do return none
  let some resTy := splitInfo.resTy | return none
  let numStates := splitInfo.extraArgs.size
  if (nonDependentDomains? resTy numStates).isNone then return none
  let rel ← mkAppNS c #[α, inst]
  let rule ← mkBackwardRuleForAssertionSplitCached splitInfo rel numStates inPre
  let .goals goals ← rule.applyChecked goal m!"split rule for{indentExpr e}"
    | throwError "Failed to apply split rule for {indentExpr e}"
  return some goals

/-- Introduce the hypothesis `φ` of the goal `φ → rhs` that a precondition-intro rule leaves, and
record the newest local in `Scope.lastLiftedPre?`. -/
def liftPre (scope : Scope) (goal : MVarId) : VCGenM (Scope × List MVarId) := do
  let n := (← goal.getDecl).lctx.numIndices
  let mut scope := scope
  let mut g := goal
  -- A `@[vcgen_rintro]` rule such as `And.forall_intro` leaves a `∀` to introduce.
  while (← g.getType).isForall do
    let some (scope', gs) ← forallIntro? scope g (← g.getType)
      | throwError "Failed to intro the lifted precondition of {goal}"
    scope := scope'
    let [g'] := gs | return (scope, gs)
    g := g'
  let lctx := (← g.getDecl).lctx
  if lctx.numIndices == n then return (scope, [g])
  return ({ scope with lastLiftedPre? := lctx.lastDecl.map (·.fvarId) }, [g])

/-- Phase 2: drive the precondition of `pre ⊑ rhs` toward `⊤`, lifting any pure content into the
local context so a later spec application sees a `⊤` precondition. In order: cancel a redundant
`⊓ ⊤`; lift an embedded `⌜φ⌝` (before state-argument introduction, which would otherwise leave
`⌜φ⌝` applied to the introduced state); lift the guard of a `⌜φ⌝ ⊓ P`; eliminate an `iSup`;
split an `ite`/`dite`/`cond`/match; introduce excess state arguments; drop a `True` precondition;
reduce a `⌜φ⌝` applied to state arguments to `⌜φ⌝`; lift a bare `Prop` precondition.
Returns the updated scope, recording any lifted hypothesis. -/
def normalizePre? (scope : Scope) (goal : MVarId) (α pre target : Expr) :
    VCGenM (Option (Scope × List MVarId)) := do
  if let some g ← stripMeetTopPre? goal pre then
    return some (scope, [g])
  if let some g ← ofPropPreIntro? goal pre then
    return some (← liftPre scope g)
  if let some g ← ofPropMeetPreIntro? goal pre then
    return some (← liftPre scope g)
  if let some g ← iSupPreIntro? goal pre then
    return some (scope, [g])
  if let some gs ← assertionMatch? scope goal target (inPre := true) then
    return some (scope, gs)
  if let some goal' ← introsExcessArgs goal then return some (scope, [goal'])
  if let some gs ← normalizePreToTop? goal pre target then
    return some (scope, gs)
  if let some g ← reduceOfPropAppliedPre? goal target pre then
    return some (scope, [g])
  if let some g ← barePreIntro? goal α pre then
    return some (← liftPre scope g)
  return none

/-- Replace the right-hand side of the entailment in `goal`'s target with `rhs` (which must be
definitionally equal). -/
def replaceRhsDefEq (goal : MVarId) (rhs : Expr) : VCGenM MVarId := do
  let target ← goal.getType
  let relArgs := target.getAppArgs
  goal.replaceTargetDefEqFast (← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs))

/-- Replace the program in `goal`'s target with `prog` (which must be definitionally equal). -/
def replaceProgDefEq (goal : MVarId) (info : WPApp) (prog : Expr) :
    VCGenM MVarId := do
  let wp ← mkAppNS info.head <| info.args.set! 7 prog
  replaceRhsDefEq goal (← mkAppNS wp info.excessArgs)

/-- Put `let name : type := val; body` in front of the entailment in `goal`'s target, where `body` is
the new right-hand side of the entailment, and introduce it as a local definition. -/
def introLet (goal : MVarId) (name : Name) (type val body : Expr) (nondep : Bool) :
    VCGenM (FVarId × MVarId) := do
  trace[Elab.Tactic.Do.vcgen] "let-intro: {name}"
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let target ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) body)
  let goal ← goal.replaceTargetDefEqFast (.letE name type val target nondep)
  let name ← if isProgramName name then pure name else Meta.mkFreshBinderNameForTactic name
  let .goal decls goal' ← Sym.intros goal #[name]
    | throwError "Failed to intro the `let` {name}"
  return (decls[0]!, goal')

/-- Simplify the value `val` of `goal`'s target `pre ⊑ have name : type := val; body` with
`runSimp`. Returns the new goal and the simplified value. The value of a dependent `let`
(`nondep = false`) stays as written, since `body` can depend on it definitionally. -/
def simpHaveValue (scope : Scope) (goal : MVarId) (name : Name) (type val body : Expr) (nondep : Bool) :
    VCGenM (MVarId × Expr) := do
  unless nondep do return (goal, val)
  let .step val' h .. ← runSimp scope Sym.Simp.simp val | return (goal, val)
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let rel ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) body)
  let target' ← mkAppNS target.getAppFn
    (relArgs.set! (relArgs.size - 1) (← mkHaveS name type val' body))
  let u ← Sym.getLevel type
  let h := mkApp6 (mkConst ``have_val_congr' [u, 1]) type (mkSort 0) val val' (.lam name type rel .default) h
  let .goal goal ← (Sym.Simp.Result.step target' h).toSimpGoalResult goal | return (goal, val)
  return (goal, val')

/-- Strip an `mdata` wrapper (such as the `save_info` annotation left by spec elaboration)
from the program in `goal`'s target, so the remaining strategies see the bare term. -/
def wpConsumeMData? (goal : MVarId) (info : WPApp) : VCGenM (Option MVarId) := do
  let .mdata .. := info.prog | return none
  return some (← replaceProgDefEq goal info info.prog.consumeMData)

def wpReduceHead? (goal : MVarId) (info : WPApp) : VCGenM (Option MVarId) := do
  let some prog ← reduceHead? info.prog | return none
  return some (← replaceProgDefEq goal info prog)

/-- Strategy 11a: introduce or zeta-substitute a `let` from the program head. Under `+jp`, an
introduced join point is registered, which adds the goal for its RHS. -/
def wpLet? (scope : Scope) (goal : MVarId) (info : WPApp) :
    VCGenM (Option (Scope × List MVarId)) := do
  let .letE name type val body nondep := info.prog.getAppFn | return none
  let appArgs := info.prog.getAppRevArgs
  let val ← reduceHead val
  if isDuplicable val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    let body' ← Sym.instantiateRevBetaS body #[val]
    return some (scope, [← replaceProgDefEq goal info (← mkAppRevS body' appArgs)])
  let wp ← mkAppNS info.head <| info.args.set! 7 (← mkAppRevS body appArgs)
  let (jp, goal) ← introLet goal name type val (← mkAppNS wp info.excessArgs) nondep
  if appArgs.isEmpty then
    if let some r ← registerJoinPoint scope goal jp val info then
      return some r
  return some (scope, [goal])

/-- Strategy 6: substitute or introduce a `let` or `have` at the head of the right-hand side of
`pre ⊑ rhs`. A spec precondition `fun s => have v := e s; P v s` gives such a right-hand side. The
value of a `have` is simplified first. -/
def rhsLet? (scope : Scope) (goal : MVarId) (rhs : Expr) : VCGenM (Option MVarId) := do
  let .letE name type val body nondep := rhs | return none
  let (goal, val) ← simpHaveValue scope goal name type (← reduceHead val) body nondep
  if isDuplicable val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    return some (← replaceRhsDefEq goal (← Sym.instantiateRevBetaS body #[val]))
  return some (← introLet goal name type val body nondep).2

/-- Simplify the arguments in `[start, stop)` of the `wp` application on the right-hand side of the
entailment `target`. -/
def simpWPArgs (start stop : Nat) (target : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  match h : target with
  | .app f rhs =>
    let ar ← Sym.Simp.simpAppArgRange rhs start stop
    Sym.Simp.mkCongr target f rhs .rfl ar h
  | _ => return .rfl

/-- Strategy 11b: fold the state arguments of the program's `wp` application, so the symbolic
state a spec application threads through the goal is normalized as it is produced rather than left
to the discharging tactic. Rewrites with `runSimp`; the program, the postcondition and the
precondition are left untouched. -/
def wpSimpStateArgs? (scope : Scope) (goal : MVarId) (info : WPApp) :
    VCGenM (Option (List MVarId)) := do
  if info.excessArgs.isEmpty then return none
  let start := info.args.size
  match ← scope.simpGoal (simpWPArgs start (start + info.excessArgs.size)) goal with
  | .closed => return some []
  | .goal g => return some [g]
  | .noProgress => return none

/-- Strategy 11b: split an `ite`/`dite`/`cond`/match program, or iota-reduce a matcher with a
concrete discriminant. -/
def wpMatch? (scope : Scope) (goal : MVarId) (info : WPApp) :
    VCGenM (Option (List MVarId)) := do
  let some splitInfo ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? info.prog | return none
  if let some (prog', prf) ← reduceMatchByEq? scope splitInfo info.prog then
    let_expr c@PartialOrder.rel α inst pre _ := (← goal.getType) | return none
    let rhs' ← mkAppNS (← mkAppNS info.head (info.args.set! 7 prog')) info.excessArgs
    let target' ← mkAppNS c #[α, inst, pre, rhs']
    let rhsC := mkAppN (mkAppN info.head (info.args.set! 7 (.bvar 0))) info.excessArgs
    let C := mkLambda `p .default info.Prog (mkApp4 c α inst pre rhsC)
    return some [← replaceTargetCongr goal info.Prog info.prog prog' C target' prf]
  let rule ← mkBackwardRuleForSplitCached splitInfo info
  let .goals goals ← rule.applyChecked goal m!"split rule for{indentExpr info.prog}"
    | throwError "Failed to apply split rule for {indentExpr info.prog}"
  return some goals

/-- Strategy 11c: zeta-unfold a local let-bound fvar used as the program head. -/
def wpFVarZeta? (goal : MVarId) (info : WPApp) :
    VCGenM (Option MVarId) := do
  let f := info.prog.getAppFn
  let some fvarId := f.fvarId? | return none
  let some val ← fvarId.getValue? | return none
  trace[Elab.Tactic.Do.vcgen] "fvar-zeta: {(← fvarId.getUserName)}"
  let prog ← shareCommonInc (val.betaRev info.prog.getAppRevArgs)
  return some (← replaceProgDefEq goal info prog)

/-- Stop or raise on a program with no applicable spec. With `errorOnMissingSpec` (default), raise a
hard error naming the program and the candidate specs; otherwise stop and emit the goal as a VC. -/
def stopOrErrorOnMissingSpec (prog monad : Expr) (thms : Array SpecTheorem) :
    VCGenM SolveResult := do
  unless (← read).errorOnMissingSpec do
    return .stop (.noSpecFound prog monad thms)
  if thms.isEmpty then
    throwError "No spec found for program {prog}."
  else
    throwError "No spec applicable to program {prog} in monad {monad}. \
      Candidates were {thms.map (·.proof)}."

/-- True iff the program matches the `until` pattern, in which case VC generation stops at this
goal. -/
def matchesUntilPattern (prog : Expr) : VCGenM Bool := do
  let some pat := (← read).untilPat? | return false
  if (← pat.match? prog).isSome then
    trace[Elab.Tactic.Do.vcgen] "`until` pattern matched program {prog}; stopping"
    return true
  return false

/-- `let`-declaration analogue of `withLocalDeclsDND`: brings each `name : type := value` into scope
(types and values mutually independent), then runs `k` with the new free variables. -/
@[inline]
def withLetDeclsDND (declInfos : Array (Name × Expr × Expr))
    (k : Array Expr → VCGenM Expr) : VCGenM Expr :=
  loop #[]
where
  loop (acc : Array Expr) : VCGenM Expr := do
    if h : acc.size < declInfos.size then
      let (name, type, value) := declInfos[acc.size]
      Meta.withLetDecl name type value fun fv => loop (acc.push fv)
    else
      k acc
  termination_by declInfos.size - acc.size

/-- Elaborate a matched `frames` alternative's frame term at the resource type `resourceTy` of the
applicable frame operator, with each named pattern variable bound to the subterm the pattern matched.
The bindings are introduced as `let`-declarations carrying the matched value, so the resulting frame
records the pattern-variable assignments and the user sees them in the side goals. -/
def elabFrame (resourceTy : Expr) (entry : FrameEntry) (res : Sym.MatchUnifyResult) :
    VCGenM Expr := do
  let mut decls : Array (Name × Expr × Expr) := #[]
  for nm? in entry.varNames, arg in res.args do
    if let some nm := nm? then
      decls := decls.push (nm, ← Meta.inferType arg, arg)
  Meta.withDefault <| withLetDeclsDND decls fun fvs => do
    let frameExpr ← Lean.Elab.Term.TermElabM.run' do
      let e ← Lean.Elab.Term.elabTermEnsuringType entry.frameStx (some resourceTy)
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      mkLetFVars fvs e
    shareCommon (← instantiateMVars frameExpr)

/-- Find an unretired `frames` alternative matching the program (earliest source order wins),
elaborate its frame at the resource type of `fp`'s operator, and retire it so it applies at most
once. -/
public def matchFrame? (fp : FrameProc) (info : WPApp) : VCGenM (Option Expr) := do
  let db := (← get).frameDB
  if db.entries.isEmpty then return none
  let mut best : Option (FrameEntry × Sym.MatchUnifyResult) := none
  for srcIdx in Sym.getMatch (← getMCtx) db.tree info.prog do
    let entry := db.entries[srcIdx]!
    if entry.retired then continue
    if let some res ← entry.pat.match? info.prog then
      match best with
      | none => best := some (entry, res)
      | some (b, _) => if entry.srcIdx < b.srcIdx then best := some (entry, res)
  let some (entry, res) := best | return none
  modify fun s =>
    let entries := s.frameDB.entries.set! entry.srcIdx { entry with retired := true }
    { s with frameDB := { s.frameDB with entries } }
  let frame ← elabFrame (← fp.mkResourceTy info) entry res
  trace[Elab.Tactic.Do.vcgen] "`frames` matched {info.prog}; frame:{indentExpr frame}"
  return some frame

/-- Apply `specRule` to a fresh target `?fp ⊑ wp prog ?Q E ?s⃗`.
Return the completed `FrameGoal` to pass to the frameproc. -/
def applySpecToFootprint (info : WPApp) (specRule : Sym.BackwardRule)
    (le W : Expr) (excessStates : Array Expr) (frame : MVarId)
    (splitLatticeOp? : MVarId → Grind.GrindM (Option (List MVarId))) :
    Grind.GrindM (Option (FrameGoal × List MVarId)) := do
  let le ← share le
  let W ← share W
  let fp ← share (← mkFreshExprMVar le.appFn!.appArg!)
  let rhs ← mkAppNS W excessStates
  let target ← share (← mkFreshExprSyntheticOpaqueMVar (← mkAppNS le #[fp, rhs]))
  let .goals sgs ← specRule.apply target.mvarId! | return none
  let some preVC ← sgs.findM? fun g => return (← g.getType).isAppOf ``Lean.Order.PartialOrder.rel
    | throwError "frame: spec rule left no precondition VC for{indentExpr info.prog}"
  let some framedApp := isWPApp? rhs
    | throwError "frame: the weakest footprint is not a `wp` application for{indentExpr info.prog}"
  let goal : FrameGoal :=
    { frame, footprint := fp.mvarId!, framedApp, specPre := (← preVC.getType).appArg!, preVC,
      specProof := target, splitLatticeOp? }
  return some (goal, sgs)

/-- Apply the frame rule to a copy of `goal`, and read the weakest footprint `W` off its split VC
`pre ⊑ (op ?F W) s⃗`. The copy keeps candidate fall-through possible: committing to the frame rule
has no undo, so a spec that turns out not to apply leaves the copy orphaned and the goal untouched. -/
def commitFrameRule (goal : MVarId) (info : WPApp) (fp : FrameProc) :
    VCGenM (Expr × FrameBackwardRule × Array MVarId × Expr) := do
  let frule ← mkFrameBackwardRuleCached fp info
  let copy ← mkFreshExprSyntheticOpaqueMVar (← goal.getType)
  let .goals goals ← frule.rule.applyChecked copy.mvarId! m!"frame rule for{indentExpr info.prog}"
    | throwError "frame: failed to apply rule for{indentExpr info.prog}"
  let goals := goals.toArray
  let vcType ← goals[frule.splitVCIdx]!.getType
  let_expr Lean.Order.PartialOrder.rel _ _ _ rhs := vcType
    | throwError "frame: split VC is not an entailment{indentExpr vcType}"
  return (copy, frule, goals, (rhs.stripArgsN info.excessArgs.size).appArg!)

/-- `splitLatticeOp?` as a `GrindM` callback for `FrameGoal`, closed over the rule cache. -/
def splitLatticeOpCallback : VCGenM (MVarId → Grind.GrindM (Option (List MVarId))) :=
  liftWith (m := Grind.GrindM) fun run => pure fun m => run do
    let ty ← m.getType
    let_expr Lean.Order.PartialOrder.rel _ _ _ rhs := ty | return none
    splitLatticeOp? m rhs

/-- The subgoals of applying the spec rule `rule` that continue with the code after the program: the
premises `?postImpl` and `?epostsImpl` that `mkSpecBackwardProof` introduces for the postconditions,
and a premise `exit` of the spec, such as the code after a loop that the spec covers together with
the loop. `goals` are the subgoals in the order of `rule.resultPos`. -/
def postSideGoals (rule : Sym.BackwardRule) (goals : List MVarId) : Array MVarId := Id.run do
  let mut names := #[]
  let mut e := rule.expr
  while let .lam n _ b _ := e do
    names := names.push n
    e := b
  let mut postSide := #[]
  for (pos, goal) in rule.resultPos.zip goals do
    if names[pos]? matches some `postImpl | some `epostsImpl | some `exit then
      postSide := postSide.push goal
  return postSide

/--
Apply the selected `@[spec]` theorem `thm` to a spec-ready program `info.prog`. `none` when no
backward rule fits the goal's monad, or when the rule does not apply.

A spec with a conjunctive precondition applies directly. Otherwise the frame procedure `fp` runs,
with `providedFrame?` carrying the frame a `frames` clause pinned (both selected once per goal in
`applySpecs`). On `decline` the spec applies directly as well. On `commit` the solver applies the
frame rule to a copy of the goal, applies the spec at the weakest footprint, and runs the commit
continuation; see `FrameProc.lean`. When the spec does not apply to the footprint, the copy is
dropped and the candidate falls through.
-/
def applySpec (scope : Scope) (goal : MVarId) (info : WPApp) (thm : SpecTheorem)
    (fp : FrameProc) (providedFrame? : Option Expr) : VCGenM (Option SolveResult) := do
  let some specRule ←
    try
      mkBackwardRuleFromSpecCached thm info |>.run
    catch ex =>
      throwError "Failed to construct rule {thm.proof} for {indentExpr info.prog}\n\
        error: {ex.toMessageData}\n\
        target:{indentExpr (← goal.getType)}\n\
        Pred:{indentExpr info.Pred}\n\
        excessArgs: {info.excessArgs}"
    | return none
  unless thm.conjunctivePre do
    let target ← goal.getType
    let inferInfo : FrameInferenceInfo :=
      { pre := target.appFn!.appArg!, le := target.stripArgsN 2
        unframedApp := info, providedFrame?, spec? := thm.global?,
        mkOpApp := do shareCommon (← fp.mkOpAppM info) }
    match ← fp.proc inferInfo with
    | .decline => pure ()
    | .commit excessStates k =>
      unless excessStates.size == info.excessArgs.size do
        throwError "frameproc: the spec must run at {info.excessArgs.size} state arguments \
          for now, got {excessStates.size}"
      let (copy, frule, goals, W) ← commitFrameRule goal info fp
      let some (fgoal, sgs) ←
          applySpecToFootprint info specRule inferInfo.le W excessStates goals[frule.frameIdx]!
            (← splitLatticeOpCallback)
        | return none
      let split ← k fgoal
      trace[Elab.Tactic.Do.vcgen] "`@[frameproc]` framed {info.prog}"
      goals[frule.splitVCIdx]!.assign split.splitVCProof
      goal.assign copy
      return some (.goals scope (goals.toList ++ fgoal.preVC :: sgs ++ split.subgoals)
        (spec? := info) (postSide := postSideGoals specRule sgs))
  trace[Elab.Tactic.Do.vcgen] "Applying spec {thm.proof} for {info.prog}. Excess args: {info.excessArgs}"
  let .goals goals ← specRule.applyChecked goal m!"spec rule for{indentExpr info.prog}"
    | return none
  return some (.goals scope goals (spec? := info) (postSide := postSideGoals specRule goals))

/--
Handle a spec-ready program `info.prog`: apply the highest-priority `@[spec]` theorem whose backward
rule applies to the goal.

A candidate is passed over when no rule fits the goal's monad or when the rule does not apply, so a
spec guarded by an instance the call site does not provide gives way to a less general one, as does a
spurious candidate of the over-approximating discrimination tree.
-/
def applySpecs (scope : Scope) (goal : MVarId) (info : WPApp) :
    VCGenM SolveResult := goal.withContext do
  let candidates ← SpecTheorems.findSpecs scope.specs info.prog
  let procs := (← read).frameProcs.byProg
  let fp := info.M.getAppFn.constName?.bind (procs[·]?) |>.getD meetFrameProc
  let providedFrame? ←
    if candidates.isEmpty then pure none else matchFrame? fp info
  for thm in candidates do
    if let some res ← applySpec scope goal info thm fp providedFrame? then
      return res
    trace[Elab.Tactic.Do.vcgen] "Failed to apply spec {thm.proof} for {info.prog}"
  if info.prog.hasAnyFVar scope.substs.contains then
    -- The program is the argument at index 7 of the `wp` application.
    let r ← goal.withContext do
      (← runSubsts scope (simpWPArgs 7 8) (← goal.getType)).toSimpGoalResult goal
    if let .goal g := r then
      burnOne
      return .goals scope [g]
  stopOrErrorOnMissingSpec info.prog info.M candidates

/--
The main VC generation step. Operates on a plain `MVarId` with no knowledge of grind.
Returns `.goals subgoals` when the goal was decomposed, or a classification result
(`.noEntailment`, `.noProgramOrLatticeFoundInTarget`, etc.) when no further decomposition is
possible.

The function performs the following steps in order:

1. **Forall introduction**: If the target is a `∀`, simp it and introduce binders.
2. **Target-let handling**: zeta-substitute duplicable top-level lets, otherwise introduce them.
3. **Triple unfolding**: If the target is `⦃P⦄ x ⦃Q; E⦄`, unfold into `P ⊑ wp x Q E`.
4. **Syntactic rfl**: close `pre ⊑ rhs` by `PartialOrder.rel_refl` when both sides unify.
5. **Embedded pure precondition introduction**: lift a `⌜φ⌝` precondition into the local
   context, before state-argument introduction would apply it to the introduced arguments.
   Split an `ite`/`dite`/`cond`/match precondition with `assertionMatch?`.
6. **State-argument introduction**: If the lattice carrier is a function type
   `σ₁ → ... → σₙ → Base`, introduce all excess state arguments.
7. **Bare pure precondition introduction**: on the `Prop` lattice, replace a `True`
   precondition by `⊤` and lift any other precondition into the local context.
8. **Lattice decomposition**: decompose a lattice connective on the RHS with `splitLatticeOp?`,
   or split an `ite`/`dite`/`cond`/match RHS with `assertionMatch?`.
9. **Lifted-hypothesis discharge**: close a residual `pre ⊑ ⌜φ⌝` entailment against the most
    recently lifted precondition `h : φ` in the local context, cached in `Scope.lastLiftedPre?`.
10. **WP decomposition**: when the RHS is `wp e post eposts s₁ ... sₙ`, in order:
    introduce/zeta program-head lets, split `ite`/`dite`/match, zeta-unfold fvar program heads,
    reduce projection heads, and finally apply a registered `@[spec]` theorem.
-/
public def solve (scope : Scope) (goal : MVarId) : VCGenM SolveResult := goal.withContext do
  checkSystem "vcgen"
  if ← outOfFuel then return .stop .outOfFuel
  let target ← goal.getType
  trace[Elab.Tactic.Do.vcgen] "🎯 Target: {target}"

  -- Phase 1: simplify `target` until it is of the form `pre ⊑ rhs`.
  if let some g ← consumeMData? goal target then return .goals scope [g]
  if let some g ← consumeBinderNameHint? goal target then return .goals scope [g]
  if let some (scope, gs) ← forallIntro? scope goal target then return .goals scope gs
  if let some g ← targetLetIntro? goal target then return .goals scope [g]
  if let some g ← tripleUnfold? goal target then return .goals scope [g]
  if let some g ← bareWPToLe? goal target then return .goals scope [g]
  if let some gs ← liftedHypBare? scope goal target then return .goals scope gs
  if let some g ← instantiateGoal? goal target then return .goals scope [g]

  let_expr PartialOrder.rel α _ pre rhs := target
    | return .stop (.noEntailment target)

  -- Phase 2: close reflexive goals, then drive `pre` toward `⊤`, lifting any pure content so a
  -- later spec application sees a `⊤` precondition.
  if let some gs ← rfl? goal then return .goals scope gs
  if let some (scope, gs) ← normalizePre? scope goal α pre target then return .goals scope gs

  -- Collect new local specs before any strategy that may emit multiple subgoals
  -- (`wpMatch?`, `splitLatticeOp?`) or apply a registered spec (`applySpec`).
  let scope ← scope.collectLocalSpecs goal

  -- Phase 3: shape the `rhs` (decompose a lattice connective, an `ite`/`dite`/`cond`/match or a
  -- forall, then discharge a residual entailment against the lifted hypothesis).
  if let some g ← rhsLet? scope goal rhs then return .goals scope [g]
  if let some gs ← splitLatticeOp? goal rhs then return .goals scope gs
  if let some gs ← assertionMatch? scope goal target (inPre := false) then return .goals scope gs
  if let some gs ← splitForallLe? goal rhs then return .goals scope gs
  if let some gs ← liftedHyp? scope goal α pre rhs then return .goals scope gs

  -- Phase 4: wp decomposition. The program-shape steps below all consume one unit of fuel
  -- (the `stepLimit` config option) when they make progress.
  if let some info := isWPApp? rhs then
    trace[Elab.Tactic.Do.vcgen] "📜 Program: {info.prog}"
    -- Stop if the program matches the `until` pattern.
    if ← matchesUntilPattern info.prog then
      return .stop (.untilPatternMatched info.M)
    if let some g ← wpConsumeMData? goal info then
      return .goals scope [g] (← noteParts? info.prog)
    if let some g ← wpReduceHead? goal info then
      burnOne
      return .goals scope [g]
    if let some (scope, gs) ← wpLet? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpSimpStateArgs? scope goal info then
      return .goals scope gs
    if let some gs ← wpMatch? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpJump? scope goal info then
      burnOne
      return .goals scope gs
    if let some g ← wpFVarZeta? goal info then
      burnOne
      return .goals scope [g]
    let f := info.prog.getAppFn
    if f.isConst || f.isFVar then
      burnOne
      return ← applySpecs scope goal info
    return ← stopOrErrorOnMissingSpec info.prog info.M #[]

  return .stop (.noProgress pre rhs)


end Lean.Elab.Tactic.VCGen
