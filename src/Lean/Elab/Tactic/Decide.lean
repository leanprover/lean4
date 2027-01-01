/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Elab.Tactic.Basic
public import Lean.Meta.Tactic.Cleanup
import Lean.Meta.Native
import Lean.Kernel.VM
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.ConfigEval

public section

namespace Lean.Elab.Tactic
open Meta

/--
Make sure `expectedType` does not contain free and metavariables.
It applies zeta and zetaDelta-reduction to eliminate let-free-vars.
-/
private def preprocessPropToDecide (expectedType : Expr) : TermElabM Expr := do
  let mut expectedType ← instantiateMVars expectedType
  if expectedType.hasFVar then
    expectedType ← zetaReduce expectedType
  if expectedType.hasMVar then
    throwError "Expected type must not contain metavariables{indentExpr expectedType}"
  if expectedType.hasFVar then
    throwError m!"Expected type must not contain free variables{indentExpr expectedType}"
      ++ .hint' m!"Use the `+revert` option to automatically clean up and revert free variables"
  return expectedType

/--
Given the Bool / Decidable expression `expr`, reduces it and returns a Bool / Decidable expression
in whnf that can be regarded as the reason for the failure of `expr` to fully reduce.
-/
private partial def blameDecideReductionFailure (expr : Expr) : MetaM Expr := withIncRecDepth do
  let expr ← whnf expr
  let numArgs := expr.getAppNumArgs
  -- If it's the Bool recursor or the Decidable recursor, then blame the major premise.
  if numArgs ≥ 4 ∧ (expr.isAppOf ``Bool.rec || expr.isAppOf ``Decidable.rec) then
    return ← blameDecideReductionFailure (expr.getArg! 3 numArgs)
  -- If it's the Decidable constructor, then blame the first parameter.
  if expr.isAppOfArity `Decidable.intro 3 then
    return ← blameDecideReductionFailure expr.appFn!.appArg!
  -- If it's decide (the first projection of Decidable), then blame the parameter
  if let .proj ``Decidable 0 e := expr then
    return ← blameDecideReductionFailure e
  -- If it is a matcher, look for a discriminant that's a Bool or a Decidable instance to blame.
  if let .const c _ := expr.getAppFn then
    if let some info ← getMatcherInfo? c then
      if info.arity ≤ numArgs then
        let args := expr.getAppArgs
        for i in *...info.numDiscrs do
          let expr' := args[info.numParams + 1 + i]!
          let type ← inferType expr'
          let type ← whnf type
          if type.isConstOf ``Bool then
            let expr'' ← whnf expr'
            unless expr''.isConstOf ``Bool.true || expr''.isConstOf ``Bool.false do
              return ← blameDecideReductionFailure expr''
          else if type.isAppOf ``Decidable then
            let expr'' ← whnf (.proj ``Decidable 0 expr')
            unless expr''.isConstOf ``Bool.true || expr''.isConstOf ``Bool.false do
              return ← blameDecideReductionFailure expr''
  return expr

def elabNativeDecideCore (tacticName : Name) (expectedType : Expr) : TacticM Expr := do
  let d ← mkDecide expectedType
  match (← nativeEqTrue tacticName d (axiomDeclRange? := (← getRef))) with
  | .notTrue =>
    throwError m!"\
      Tactic `{tacticName}` evaluated that the proposition\
      {indentExpr expectedType}\n\
      is false"
  | .success prf =>
    -- get instance from `d`
    let s := d.appArg!
    return mkApp3 (mkConst ``of_decide_eq_true) expectedType s prf

private inductive VMMode where
  | off | on | check
  deriving BEq, Inhabited

@[extern "lean_kernel_vm_mode"]
private opaque getVMMode : BaseIO VMMode

@[extern "lean_kernel_vm_max_bytes"]
private opaque getVMMaxBytes : BaseIO USize

private def decideVM (dec : Expr) : MetaM LBool := do
  let ctx ← readThe Meta.Context
  if ctx.customCanUnfoldPredicate?.isSome then return .undef
  let mcfg := ctx.config
  if !mcfg.beta || !mcfg.iota || !mcfg.zeta || !mcfg.zetaDelta || !mcfg.zetaHave ||
      mcfg.proj != .yesWithDelta || mcfg.etaStruct != .all || !mcfg.proofIrrelevance ||
      !mcfg.stringLitToCtor || mcfg.canUnfoldPredicateConfig.toBool then
    return .undef
  let maxExponent ← getRecordedOption exponentiation.threshold
  let maxShift ← getRecordedOption shiftLeft.threshold
  -- Word shortcuts can compute powers of two and shifts up to 64 bits directly.
  if maxExponent < 64 || maxShift < 64 then return .undef
  -- Going through toKernelEnv here would wait for all pending declarations
  -- and give us access to definitions hidden by the module system.
  let env ← getEnv
  let all := (← getTransparency) == .all
  let lookup := fun n => do
    let info ← env.find? n
    if !all && info.isDefinition && getReducibilityStatusCore env n == .irreducible then none
    else some info
  let avail ← Kernel.VM.getAvailableStackBytes
  let r ← Kernel.VM.evalDecisionM (.custom lookup maxExponent maxShift env.find?)
    dec (← getVMMaxBytes) avail (do Core.checkSystem "decide"; return false)
  Core.checkSystem "decide"
  return r

-- A benchmark may check the same proposition with and without the VM.
private builtin_initialize noVMLemmasExt : EnvExtension AuxLemmas ←
  registerEnvExtension (pure {}) (asyncMode := .local)

def evalDecideCore (tacticName : Name) (cfg : Parser.Tactic.DecideConfig) : TacticM Unit := do
  if cfg.revert then
    -- In revert mode: clean up the local context and then revert everything that is left.
    liftMetaTactic1 fun g => do
      let g ← g.cleanup
      let (_, g) ← g.revert (clearAuxDeclsInsteadOfRevert := true) (← g.getDecl).lctx.getFVarIds
      return g
  closeMainGoalUsing tacticName fun expectedType _ => do
    if cfg.kernel && cfg.native then
      throwError "Tactic `{tacticName}` failed: Cannot simultaneously set both `+kernel` and `+native`"
    let expectedType ← preprocessPropToDecide expectedType
    if cfg.native then
      elabNativeDecideCore tacticName expectedType
    else if cfg.kernel then
      doKernel expectedType
    else
      doElab expectedType
where
  mkProof (p dec : Expr) (useHint : Bool) : Expr :=
    -- Both `vmReduce` and the ordinary `id` hint request VM evaluation in the kernel.
    let refl := if !useHint then reflBoolTrue else
      let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) dec (mkConst ``Bool.true)
      if cfg.kernel then mkApp2 (mkConst ``vmReduce [0]) eq reflBoolTrue
      else mkExpectedPropHint reflBoolTrue eq
    mkApp3 (mkConst ``of_decide_eq_true) p dec.appArg! refl

  doElab (expectedType : Expr) : TacticM Expr := do
    let dec ← mkDecide expectedType
    let mode ← if cfg.vm then getVMMode else pure VMMode.off
    let mcfg ← getConfig
    let allowZeta := mcfg.zeta && mcfg.zetaDelta && mcfg.zetaHave
    -- Instance synthesis can introduce a local let even when the goal is closed.
    let candidate ← if mode != .off && allowZeta && dec.hasFVar then zetaReduce dec else pure dec
    let result ← if mode == .off then pure LBool.undef else decideVM candidate
    let r ← match mode, result with
      | .on, .true => pure (mkConst ``Bool.true)
      | .on, .false => pure (mkConst ``Bool.false)
      | _, _ => withAtLeastTransparency .default <| whnf dec
    if mode == .check && ((result == .true && !r.isConstOf ``true) ||
        (result == .false && !r.isConstOf ``false)) then
      throwError "VM disagrees with elaborator reduction for{indentExpr dec}"
    if r.isConstOf ``true then
      return mkProof expectedType dec cfg.vm
    else
      -- Diagnose the failure lazily, as the tactic may be used speculatively.
      throwError MessageData.ofLazyM (es := #[expectedType]) do
        diagnose expectedType dec r

  doKernel (expectedType : Expr) : TacticM Expr := do
    let dec ← mkDecide expectedType
    -- `decide` is available in the prelude before Init.Core defines the hint.
    let useHint := cfg.vm && (← getEnv).contains ``vmReduce
    let pf := mkProof expectedType dec useHint
    -- Reduce `decide p` to (hopefully!) `true` by passing `pf` to the kernel.
    -- The `mkAuxLemma` function caches the result in two ways:
    -- 1. First, the function makes use of a `type`-indexed cache per module.
    -- 2. Second, once the proof is added to the environment, the kernel doesn't need to check the proof again.
    let levelsInType := (collectLevelParams {} expectedType).params
    -- Level variables occurring in `expectedType`, in ambient order
    let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
    try
      let lemmaName ← withOptions (Elab.async.set · false) do
        mkAuxLemma lemmaLevels expectedType pf (cacheExt := if useHint then auxLemmasExt else noVMLemmasExt)
      return mkConst lemmaName (lemmaLevels.map .param)
    catch ex =>
      -- Diagnose the failure, lazily so that there is no performance impact if `decide` isn't being used interactively.
      throwError MessageData.ofLazyM (es := #[expectedType]) do
        -- Report original kernel exception if elab fails as well
        tryCatchRuntimeEx
          (do
            let r ← withAtLeastTransparency .default <| whnf dec
            if r.isConstOf ``true then
              return m!"\
                Tactic `{tacticName}` failed. The elaborator is able to reduce the \
                `{.ofConstName ``Decidable}` instance, but the kernel fails with:\n\
                {indentD ex.toMessageData}"
            diagnose expectedType dec r)
          (fun _ => return ex.toMessageData)

  diagnose (expectedType s : Expr) (r : Expr) : MetaM MessageData := do
    if r.isConstOf ``false then
      return m!"\
        Tactic `{tacticName}` proved that the proposition\
        {indentExpr expectedType}\n\
        is false"
    -- Re-reduce the instance and collect diagnostics, to get all unfolded Decidable instances
    let (reason, unfoldedInsts) ← withoutModifyingState <| withOptions (fun opt => diagnostics.set opt true) do
      modifyDiag (fun _ => {})
      let reason ← withAtLeastTransparency .default <| blameDecideReductionFailure s
      let unfolded := (← get).diag.unfoldCounter.foldl (init := #[]) fun cs n _ => cs.push n
      let unfoldedInsts ← unfolded |>.qsort Name.lt |>.filterMapM fun n => do
        let e ← mkConstWithLevelParams n
        if (← Meta.isClass? (← inferType e)) == ``Decidable then
          return m!"`{.ofConst e}`"
        else
          return none
      return (reason, unfoldedInsts)
    let stuckMsg :=
      if unfoldedInsts.isEmpty then
        m!"Reduction got stuck at{indentExpr reason}"
      else
        let instances := if unfoldedInsts.size == 1 then "instance" else "instances"
        m!"After unfolding the {instances} {.andList unfoldedInsts.toList}, \
        reduction got stuck at{indentExpr reason}"
    let hint :=
      if reason.isAppOf ``Eq.rec then
        .hint' m!"Reduction got stuck on `▸` ({.ofConstName ``Eq.rec}), \
          which suggests that one of the `{.ofConstName ``Decidable}` instances is defined using tactics such as `rw` or `simp`. \
          To avoid tactics, make use of functions such as \
          `{.ofConstName `inferInstanceAs}` or `{.ofConstName ``decidable_of_decidable_of_iff}` \
          to alter a proposition."
      else if reason.isAppOf ``Classical.choice then
        .hint' m!"Reduction got stuck on `{.ofConstName ``Classical.choice}`, \
          which indicates that a `{.ofConstName ``Decidable}` instance \
          is defined using classical reasoning, proving an instance exists rather than giving a concrete construction. \
          The `{tacticName}` tactic works by evaluating a decision procedure via reduction, \
          and it cannot make progress with such instances. \
          This can occur due to the `open scoped Classical` command, which enables the instance \
          `{.ofConstName ``Classical.propDecidable}`."
      else
        MessageData.nil
    return m!"\
      Tactic `{tacticName}` failed to reduce\
      {indentExpr (s.setPPExplicit true)}\n\
      to `{.ofConstName ``true}` or `{.ofConstName ``false}`.\n\n\
      {stuckMsg}{hint}"

declare_config_elab elabDecideConfig Parser.Tactic.DecideConfig

@[builtin_tactic Lean.Parser.Tactic.decide] def evalDecide : Tactic := fun stx => do
  let cfg ← elabDecideConfig stx[1]
  evalDecideCore `decide cfg

@[builtin_tactic Lean.Parser.Tactic.nativeDecide] def evalNativeDecide : Tactic := fun stx => do
  let cfg ← elabDecideConfig stx[1]
  let cfg := { cfg with native := true }
  evalDecideCore `native_decide cfg
