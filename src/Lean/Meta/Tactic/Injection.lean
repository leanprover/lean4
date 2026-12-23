/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Tactic.Subst

public section

namespace Lean.Meta

def getCtorNumPropFields (ctorInfo : ConstructorVal) : MetaM Nat := do
  forallTelescopeReducing ctorInfo.type fun xs _ => do
    let mut numProps := 0
    for i in *...ctorInfo.numFields do
      if (← isProp (← inferType xs[ctorInfo.numParams + i]!)) then
        numProps := numProps + 1
    return numProps

inductive InjectionResultCore where
  | solved
  | subgoal (mvarId : MVarId) (numNewEqs : Nat)

def injectionCore (mvarId : MVarId) (fvarId : FVarId) : MetaM InjectionResultCore :=
  mvarId.withContext do
    mvarId.checkNotAssigned `injection
    let decl ← fvarId.getDecl
    let type ← whnf decl.type
    let go (type prf : Expr) : MetaM InjectionResultCore := do
      match type.eq? with
      | none           => throwTacticEx `injection mvarId "equality expected"
      | some (_, a, b) =>
        let target ← mvarId.getType
        match (← isConstructorApp'? a), (← isConstructorApp'? b) with
        | some aCtor, some bCtor =>
          unless (← isLargeEliminating aCtor.induct) do
            throwTacticEx `injection mvarId m!"inductive type `{.ofConstName aCtor.induct}` only eliminates into `Prop`, so its constructors are not known to be injective or disjoint"
          -- We use the default transparency because `a` and `b` may be builtin literals.
          trace[Meta.Tactic.injection] "applying noConfusion to {← inferType prf} at\n{mvarId}"
          let val ← withTransparency .default <| mkNoConfusion target prf
          trace[Meta.Tactic.injection] "got no-confusion principle{indentExpr val}\nof type{indentExpr (← inferType val)}"
          if aCtor.name != bCtor.name then
            mvarId.assign val
            return InjectionResultCore.solved
          else
            let valType ← inferType val
            -- We use the default transparency setting here because `a` and `b` may be builtin literals
            -- that need to expanded into constructors.
            let valType ← whnfD valType
            match valType with
            | Expr.forallE _ newTarget _ _ =>
              let newTarget := newTarget.headBeta
              let tag ← mvarId.getTag
              let newMVar ← mkFreshExprSyntheticOpaqueMVar newTarget tag
              mvarId.assign (mkApp val newMVar)
              let mvarId ← newMVar.mvarId!.tryClear fvarId
              /- Recall that `noConfusion` does not include equalities for
                 propositions since they are trivial due to proof irrelevance. -/
              let numPropFields ← getCtorNumPropFields aCtor
              let numNonPropFields := aCtor.numFields - numPropFields
              trace[Meta.Tactic.injection] "subgoal with {numNonPropFields} fields:\n{mvarId}"
              return InjectionResultCore.subgoal mvarId numNonPropFields
            | _ =>
              trace[Meta.Tactic.injection] "ill-formed noConfusion auxiliary construction with type:{indentExpr valType}"
              throwTacticEx `injection mvarId "ill-formed noConfusion auxiliary construction"
        | _, _ => throwTacticEx `injection mvarId "equality of constructor applications expected"
    let prf := mkFVar fvarId
    if let some (α, a, β, b) := type.heq? then
      if (← isDefEq α β) then
        go (← mkEq a b) (← mkEqOfHEq prf)
      else
        go type prf
    else
      go type prf

inductive InjectionResult where
  | solved
  | subgoal (mvarId : MVarId) (newEqs : Array FVarId) (remainingNames : List Name)


def injectionIntro (mvarId : MVarId) (numEqs : Nat) (newNames : List Name) (tryToClear := true) : MetaM InjectionResult := do
  let rec go : Nat → MVarId → Array FVarId → List Name → MetaM InjectionResult
    | 0, mvarId, fvarIds, remainingNames =>
      return InjectionResult.subgoal mvarId fvarIds remainingNames
    | n+1, mvarId, fvarIds, name::remainingNames => do
      let (fvarId, mvarId) ← mvarId.intro name
      let (fvarId, mvarId) ← heqToEq mvarId fvarId tryToClear
      go n mvarId (fvarIds.push fvarId) remainingNames
    | n+1, mvarId, fvarIds, [] => do
      let (fvarId, mvarId) ← mvarId.intro1
      let (fvarId, mvarId) ← heqToEq mvarId fvarId tryToClear
      go n mvarId (fvarIds.push fvarId) []
  trace[Meta.Tactic.injection] "introducing {numEqs} new equalities at\n{mvarId}"
  go numEqs mvarId #[] newNames

def injection (mvarId : MVarId) (fvarId : FVarId) (newNames : List Name := []) : MetaM InjectionResult := do
  match (← injectionCore mvarId fvarId) with
  | .solved                => pure .solved
  | .subgoal mvarId numEqs => injectionIntro mvarId numEqs newNames

inductive InjectionsResult where
  /-- `injections` closed the input goal. -/
  | solved
  /--
  `injections` produces a new goal `mvarId`. `remainingNames` contains the user-facing names that have not been used.
  `forbidden` contains all local declarations to which `injection` has been applied.
  Recall that some of these declarations may not have been eliminated from the local context due to forward dependencies, and
  we use `forbidden` to avoid non-termination when using `injections` in a loop.
  -/
  | subgoal (mvarId : MVarId) (remainingNames : List Name) (forbidden : FVarIdSet)

/--
Applies `injection` to local declarations in `mvarId`. It uses `newNames` to name the new local declarations.
`maxDepth` is the maximum recursion depth. Only local declarations that are not in `forbidden` are considered.
Recall that some of local declarations may not have been eliminated from the local context due to forward dependencies, and
we use `forbidden` to avoid non-termination when using `injections` in a loop.
-/
partial def injections (mvarId : MVarId) (newNames : List Name := []) (maxDepth : Nat := 5) (forbidden : FVarIdSet := {}) : MetaM InjectionsResult :=
  mvarId.withContext do
    let fvarIds := (← getLCtx).getFVarIds
    go maxDepth fvarIds.toList mvarId newNames forbidden
where
  go (depth : Nat) (fvarIds : List FVarId) (mvarId : MVarId) (newNames : List Name) (forbidden : FVarIdSet) : MetaM InjectionsResult := do
    match depth, fvarIds with
    | 0,   _                 => throwTacticEx `injections mvarId "recursion depth exceeded"
    | _,   []                => return .subgoal mvarId newNames forbidden
    | d+1, fvarId :: fvarIds => do
      let cont := do
        go (d+1) fvarIds mvarId newNames forbidden
      if forbidden.contains fvarId then
        cont
      else if let some (_, lhs, rhs) ← matchEqHEq? (← fvarId.getType) then
        let lhs ← whnf lhs
        let rhs ← whnf rhs
        if lhs.isRawNatLit && rhs.isRawNatLit then
          cont
        else
          try
            commitIfNoEx do
              match (← injection mvarId fvarId newNames) with
              | .solved  => return .solved
              | .subgoal mvarId newEqs remainingNames =>
                mvarId.withContext <| go d (newEqs.toList ++ fvarIds) mvarId remainingNames (forbidden.insert fvarId)
          catch _ => cont
      else cont

end Lean.Meta

builtin_initialize
  Lean.registerTraceClass `Meta.Tactic.injection
