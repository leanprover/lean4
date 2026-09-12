/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module

prelude
import Lean.Parser.Tactic
public import Lean.Meta.Tactic.ElimInfo
public import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.FunIndCollect
import Init.Data.Nat.Order
import Init.Data.Order.Lemmas
import Lean.Elab.Binders
import Lean.Meta.Tactic.Generalize


public section

namespace Lean

register_builtin_option tactic.customEliminators : Bool := {
  defValue := true
  descr    := "enable using custom eliminators in the `induction` and `cases` tactics \
    defined using the `@[induction_eliminator]` and `@[cases_eliminator]` attributes"
}

end Lean

end

namespace Lean.Elab.Tactic
open Meta

/-
  Given an `inductionAlt` of the form
  ```
  syntax inductionAltLHS := "| " (group("@"? ident) <|> hole) (ident <|> hole)*
  syntax inductionAlt  := ppDedent(ppLine) inductionAltLHS+ (" => " (hole <|> syntheticHole <|> tacticSeq))?
  ```
  We assume that the syntax has been expanded. There is exactly one `inductionAltLHS`,
  and `" => " (hole <|> syntheticHole <|> tacticSeq)` is present
-/
def getAltLhses (alt : Syntax) : Syntax :=
  alt[0]
def getFirstAltLhs (alt : Syntax) : Syntax :=
  (getAltLhses alt)[0]
/-- Return `inductionAlt` name. It assumes `alt` does not have multiple `inductionAltLHS`. Returns `none` if the name is missing. -/
def getAltName? (alt : Syntax) : Option Name :=
  let head := (getFirstAltLhs alt)[1]
  if head.isOfKind ``Parser.Term.hole then
    if head[0].isMissing then none else some `_
  else
    let ident := head[1]
    if ident.isOfKind identKind then some ident.getId.eraseMacroScopes else none
/-- Returns true if the alternative is for a wildcard, and that the wildcard is not due to a syntax error. -/
def isAltWildcard (altStx : Syntax) : Bool :=
  getAltName? altStx == some `_
/-- Returns the `inductionAlt` `ident <|> hole` -/
def getAltNameStx (alt : Syntax) : Syntax :=
  let lhs := getFirstAltLhs alt
  if lhs[1].isOfKind ``Parser.Term.hole then lhs[1] else lhs[1][1]
/-- Return `true` if the first LHS of the given alternative contains `@`. -/
def altHasExplicitModifier (alt : Syntax) : Bool :=
  let lhs := getFirstAltLhs alt
  !lhs[1].isOfKind ``Parser.Term.hole && !lhs[1][0].isNone
/-- Return the variables in the first LHS of the given alternative. -/
def getAltVars (alt : Syntax) : Array Syntax :=
  let lhs := getFirstAltLhs alt
  lhs[2].getArgs
def hasAltRHS (alt : Syntax) : Bool :=
  alt[1].getNumArgs > 0
def getAltRHS (alt : Syntax) : Syntax :=
  alt[1][1]
def getAltDArrow (alt : Syntax) : Syntax :=
  alt[1][0]

-- Return true if `stx` is a term occurring in the RHS of the induction/cases tactic
def isHoleRHS (rhs : Syntax) : Bool :=
  rhs.isOfKind ``Parser.Term.syntheticHole || rhs.isOfKind ``Parser.Term.hole

def evalAlt (mvarId : MVarId) (alt : Syntax) (addInfo : TermElabM Unit) : TacticM Unit := do
  if !hasAltRHS alt then
    throwErrorAt alt "(internal error) RHS was not expanded"
  else
    let rhs := getAltRHS alt
    withCaseRef (getAltDArrow alt) rhs do
      let goals ← getGoals
      try
        setGoals [mvarId]
        let withInfo (m : TacticM Unit) :=
          withTacticInfoContext (mkNullNode #[getAltLhses alt, getAltDArrow alt]) do
            addInfo; m
        if isHoleRHS rhs then
          withInfo <| mvarId.withContext do
            let mvarDecl ← mvarId.getDecl
            -- Elaborate ensuring that `_` is interpreted as `?_`.
            let (val, gs') ← elabTermWithHoles rhs mvarDecl.type `induction (parentTag? := mvarDecl.userName) (allowNaturalHoles := true)
            mvarId.assign val
            setGoals gs'
        else
          -- Admit remaining goals outside the TacticInfo so that the infoview
          -- won't report "no goals" in incomplete proofs.
          closeUsingOrAdmit <| withInfo <| evalTactic rhs
      finally
        pushGoals goals

/-!
Helper method for creating an user-defined eliminator/recursor application.
-/
namespace ElimApp

public structure Alt where
  /-- The short name of the alternative, used in `| foo =>` cases -/
  name      : Name
  info      : ElimAltInfo
  /-- The subgoal metavariable for the alternative. -/
  mvarId    : MVarId
  deriving Inhabited

structure Context where
  elimInfo : ElimInfo
  targets  : Array Expr -- targets provided by the user

structure State where
  argPos    : Nat := 0 -- current argument position
  targetPos : Nat := 0 -- current target at targetsStx
  motive    : Option MVarId -- motive metavariable
  f         : Expr
  fType     : Expr
  alts      : Array Alt := #[]
  insts     : Array MVarId := #[]

abbrev M := ReaderT Context $ StateRefT State TermElabM

def addNewArg (arg : Expr) : M Unit :=
  modify fun s => { s with argPos := s.argPos+1, f := mkApp s.f arg, fType := s.fType.bindingBody!.instantiate1 arg }

/-- Return the binder name at `fType`. This method assumes `fType` is a function type. -/
def getBindingName : M Name := return (← get).fType.bindingName!
/-- Return the next argument expected type. This method assumes `fType` is a function type. -/
def getArgExpectedType : M Expr := return (← get).fType.bindingDomain!

def getFType : M Expr := do
  let fType ← whnfForall (← get).fType
  modify fun s => { s with fType := fType }
  pure fType

public structure Result where
  elimApp     : Expr
  elimArgs    : Array Expr
  motive      : MVarId
  alts        : Array Alt
  others      : Array MVarId
  complexArgs : Array Expr

/--
  Construct the an eliminator/recursor application. `targets` contains the explicit and implicit
  targets for the eliminator, not yet generalized.
  For example, the indices of builtin recursors are considered implicit targets.
  Remark: the method `addImplicitTargets` may be used to compute the sequence of implicit and
  explicit targets from the explicit ones.
-/
public partial def mkElimApp (elimInfo : ElimInfo) (targets : Array Expr) (tag : Name) : TermElabM Result := do
  let rec loop : M Unit := do
    match (← getFType) with
    | .forallE binderName _ _ c =>
      let ctx ← read
      let argPos := (← get).argPos
      if ctx.elimInfo.motivePos == argPos then
        let motive ← mkFreshExprMVar (← getArgExpectedType) MetavarKind.syntheticOpaque
        modify fun s => { s with motive := motive.mvarId! }
        addNewArg motive
      else if ctx.elimInfo.targetsPos.contains argPos then
        let s ← get
        let ctx ← read
        unless s.targetPos < ctx.targets.size do
          throwError "Insufficient number of targets for `{elimInfo.elimExpr}`"
        let target := ctx.targets[s.targetPos]!
        let expectedType ← getArgExpectedType
        let target ← withAssignableSyntheticOpaque <| Term.ensureHasType expectedType target
        modify fun s => { s with targetPos := s.targetPos + 1 }
        addNewArg target
      else match c with
        | .implicit =>
          let arg ← mkFreshExprMVar (← getArgExpectedType)
          addNewArg arg
        | .strictImplicit =>
          let arg ← mkFreshExprMVar (← getArgExpectedType)
          addNewArg arg
        | .instImplicit =>
          let arg ← mkFreshExprMVar (← getArgExpectedType) (kind := MetavarKind.synthetic) (userName := appendTag tag binderName)
          modify fun s => { s with insts := s.insts.push arg.mvarId! }
          addNewArg arg
        | _ =>
          let arg ← mkFreshExprSyntheticOpaqueMVar (← getArgExpectedType) (tag := appendTag tag binderName)
          let x   ← getBindingName
          modify fun s =>
            let info := elimInfo.altsInfo[s.alts.size]!
            { s with alts := s.alts.push ⟨x, info, arg.mvarId!⟩ }
          addNewArg arg
      loop
    | _ =>
      let s ← get
      let ctx ← read
      unless s.targetPos = ctx.targets.size do
        throwError "Unexpected number of targets for `{elimInfo.elimExpr}`"
      pure ()
  let (_, s) ← (loop).run { elimInfo := elimInfo, targets := targets }
    |>.run { f := elimInfo.elimExpr, fType := elimInfo.elimType, motive := none }
  let mut others := #[]
  for mvarId in s.insts do
    try
      unless (← Term.synthesizeInstMVarCore mvarId) do
        mvarId.setKind .syntheticOpaque
        others := others.push mvarId
    catch _ =>
      mvarId.setKind .syntheticOpaque
      others := others.push mvarId
  let alts ← s.alts.filterM fun alt => return !(← alt.mvarId.isAssigned)
  let some motive := s.motive |
      throwError "Internal error in mkElimApp: Motive not found"
  let complexArgs ← s.fType.withApp fun f motiveArgs => do
    unless f == mkMVar motive do
      throwError "Internal error in mkElimApp: Expected application of {motive}:{indentExpr s.fType}"
    -- Sanity-checking that the motive is applied to the targets.
    -- NB: The motive can take them in a different order than the eliminator itself
    for motiveArg in motiveArgs[*...targets.size] do
      unless targets.contains motiveArg do
        throwError "Internal error in mkElimApp: Expected first {targets.size} arguments of motive \
          in conclusion to be one of the targets:{indentExpr s.fType}"
    pure motiveArgs[targets.size...*]
  let elimApp ← instantiateMVars s.f
  -- `elimArgs` is the argument list that the offsets in `elimInfo` work with
  let elimArgs := elimApp.getAppArgs[elimInfo.elimExpr.getAppNumArgs...*]
  return { elimApp, elimArgs, alts, others, motive, complexArgs }

/--
Given a goal `... targets ... |- C[targets, complexArgs]` associated with `mvarId`,
where `complexArgs` are the complex (i.e. non-target) arguments to the motive in the conclusion
of the eliminator, construct `motiveArg := fun targets rs => C[targets, rs]`

This checks if the type of the complex arguments match what's expected by the motive, and
ignores them otherwise. This limits the ability of `cases` to use unfolding function
principles with dependent types, because after generalization of the targets, the types do
no longer match. This can likely be improved.
-/
public def setMotiveArg (mvarId : MVarId) (motiveArg : MVarId) (targets : Array FVarId) (complexArgs : Array Expr := #[]) : MetaM Unit := do
  let type ← inferType (mkMVar mvarId)

  let motiveType ← inferType (mkMVar motiveArg)
  let exptComplexArgTypes ← arrowDomainsN complexArgs.size (← instantiateForall motiveType (targets.map mkFVar))

  let mut absType := type
  for complexArg in complexArgs.reverse, exptComplexArgType in exptComplexArgTypes.reverse do
    trace[Elab.induction] "setMotiveArg: trying to abstract over {complexArg}, expected type {exptComplexArgType}"
    let complexArgType ← inferType complexArg
    if (← isDefEq complexArgType exptComplexArgType) then
      let absType' ← kabstract absType complexArg
      let absType' := .lam (← mkFreshUserName `x) complexArgType absType' .default
      if (← isTypeCorrect absType') then
        absType := absType'
      else
        trace[Elab.induction] "Not abstracting goal over {complexArg}, resulting term is not type correct:{indentExpr absType'} }"
        absType := .lam (← mkFreshUserName `x) complexArgType absType .default
    else
      trace[Elab.induction] "Not abstracting goal over {complexArg}, its type {complexArgType} does not match the expected {exptComplexArgType}"
      absType := .lam (← mkFreshUserName `x) exptComplexArgType absType .default

  let motive ← mkLambdaFVars (targets.map mkFVar) absType
  let motiverInferredType ← inferType motive
  unless (← isDefEqGuarded motiverInferredType motiveType) do
    throwError "Type mismatch when assigning motive{indentExpr motive}\n{← mkHasTypeButIsExpectedMsg motiverInferredType motiveType}"
  motiveArg.assign motive

def getAltNumFields (elimInfo : ElimInfo) (altName : Name) : TermElabM Nat := do
  for altInfo in elimInfo.altsInfo do
    if altInfo.name == altName then
      return altInfo.numFields
  throwError "Unknown alternative name `{altName}`"

def checkAltNames (alts : Array Alt) (altsSyntax : Array Syntax) : TacticM Unit := do
  let mut seenNames : Array Name := #[]
  let mut invalidNames : Array (Syntax × Name) := #[]
  for h : i in *...altsSyntax.size do
    let altStx := altsSyntax[i]
    if isAltWildcard altStx && i != altsSyntax.size - 1 then
      withRef altStx <| throwError "Invalid occurrence of the wildcard alternative `| _ => ...`: It must be the last alternative"
    if let some altName := getAltName? altStx then
      if altName != `_ then
        if seenNames.contains altName then
          throwOrLogErrorAt altStx m!"Duplicate alternative name `{altName}`"
        else
          seenNames := seenNames.push altName
          unless alts.any (·.name == altName) do
            invalidNames := invalidNames.push (altStx, altName)
    else
      invalidNames := invalidNames.push (altStx, .anonymous)
  unless invalidNames.isEmpty do
    let unhandledAlts := alts.filter fun alt => !seenNames.contains alt.name
    let unhandledAltsMessages := unhandledAlts.map (m!"`{·.name}`")
    let msg :=
      if unhandledAlts.isEmpty then
        m!"There are no unhandled alternatives"
      else
        m!"Expected {.orList unhandledAltsMessages.toList}"
    for (altStx, altName) in invalidNames do
      if altName.isAnonymous then
        throwOrLogErrorAt altStx m!"Missing alternative name: {msg}"
      else
        throwOrLogErrorAt altStx m!"Invalid alternative name `{altName}`: {msg}"

/-- Given the goal `altMVarId` for an alternative that introduces `numFields` new variables, return
    how many the user can name when the `@` modifier is absent: the explicit and the `let`-bound
    ones (`introN` names `let`-bound binders as explicit). -/
def getNumExplicitFields (altMVarId : MVarId) (numFields : Nat) : MetaM Nat :=
  withoutModifyingState do
    -- Introduce the fields as the subsequent `introN` will, so the two agree on which are nameable.
    let (fvarIds, altMVarId) ← altMVarId.introN numFields
    altMVarId.withContext do
      let mut numExplicit := 0
      for fvarId in fvarIds do
        if (← fvarId.getDecl).binderInfo.isExplicit then
          numExplicit := numExplicit + 1
      return numExplicit

def saveAltVarsInfo (altMVarId : MVarId) (altStx : Syntax) (fvarIds : Array FVarId) : TermElabM Unit :=
  withSaveInfoContext <| altMVarId.withContext do
    let useNamesForExplicitOnly := !altHasExplicitModifier altStx
    let mut i := 0
    let altVars := getAltVars altStx
    for fvarId in fvarIds do
      if !useNamesForExplicitOnly || (← fvarId.getDecl).binderInfo.isExplicit then
        if h : i < altVars.size then
          Term.addLocalVarInfo altVars[i] (mkFVar fvarId)
          i := i + 1

open Language in
def evalAlts (elimInfo : ElimInfo) (alts : Array Alt) (optPreTac : Syntax) (altStxs? : Option (Array Syntax))
    (mkInfo : TacticM Info) (tacStx : Syntax)
    (numEqs : Nat := 0) (generalized : Array FVarId := #[]) (toClear : Array FVarId := #[])
    (toTag : Array (Ident × FVarId) := #[]) : TacticM Unit := do
  let hasAlts := altStxs?.isSome
  -- We defer admitting goals for missing alternatives so that they can be captured by `mkInfo`.
  let toAdmit ←
    if hasAlts then
      -- HACK: because this node may have the same span as the original tactic,
      -- we need to take all the info trees we have produced so far and re-nest them
      -- inside this node as well
      let treesSaved ← getResetInfoTrees
      withInfoContext ((modifyInfoState fun s => { s with trees := treesSaved }) *> goWithInfo) mkInfo
    else
      goWithInfo
  toAdmit.forM fun mvarId => admitGoal mvarId
where
  -- continuation in the correct info context
  goWithInfo : TacticM (List MVarId) := do
    if let some altStxs := altStxs? then
      if let some tacSnap := (← readThe Term.Context).tacSnap? then
        -- incrementality: create a new promise for each alternative, resolve current snapshot to
        -- them, eventually put each of them back in `Context.tacSnap?` in `applyAltStx`
        let finished ← IO.Promise.new
        let altPromises ← altStxs.mapM fun _ => IO.Promise.new
        let cancelTk? := (← readThe Core.Context).cancelTk?
        tacSnap.new.resolve {
          transformed.raw := {
            -- save all relevant syntax here for comparison with next document version
            stx := mkNullNode altStxs
            diagnostics := .empty
            inner? := none
            finished := {
              stx? := mkNullNode altStxs, task := finished.resultD default, cancelTk?
              -- Do not cover up progress from `next` as no significant work happens after `next` and
              -- before `finished` is resolved.
              reportingRange := .skip
            }
          }
          next := Array.zipWith
            (fun stx prom => { stx? := some stx, task := prom.resultD default, cancelTk? })
            altStxs altPromises
        }
        let toAdmit ← goWithIncremental <| altPromises.mapIdx fun i prom => {
          old? := do
            let old ← tacSnap.old?
            -- waiting is fine here: this is the old version of the snapshot resolved above
            -- immediately at the beginning of the tactic
            -- (access to `raw` is fine here as there should be no transformation in this case
            -- anyway, see `resolve` above)
            let oldParsed := old.val.get.transformed.raw
            -- use old version of `mkNullNode altsSyntax` as guard, will be compared with new
            -- version and picked apart in `applyAltStx`
            return ⟨oldParsed.stx, (← old.val.get.next[i]?)⟩
          new := prom
        }
        finished.resolve {
          diagnostics := .empty
          state? := (← saveState)
          moreSnaps := (← Core.getAndEmptySnapshotTasks)
        }
        return toAdmit

    goWithIncremental #[]

  -- continuation in the correct incrementality context
  goWithIncremental (tacSnaps : Array (SnapshotBundle TacticParsedSnapshot)) : TacticM (List MVarId) := withRef tacStx do
    let hasAlts := altStxs?.isSome
    let altStxs := altStxs?.getD #[]

    -- initial sanity checks: named cases should be known, wildcards should be last
    checkAltNames alts altStxs

    -- `checkAltNames` may have looked at arbitrary alternatives, so we need to disable incremental
    -- processing of alternatives if it had any effect lest we end up with stale messages
    let tacSnaps := if (← MonadLog.hasErrors) then #[] else tacSnaps
    Term.withoutTacticIncrementality (cond := (← MonadLog.hasErrors)) do

    let mut alts := alts
    let mut toAdmit := []

    /-
    First process `altsSyntax` in order, removing covered alternatives from `alts`. Previously we
    did one loop through `alts`, looking up suitable alternatives from `altsSyntax`.
    Motivations for the change:

    1- It improves the effectiveness of incremental reuse. Consider the following example:
    ```lean
    example (h₁ : p ∨ q) (h₂ : p → x = 0) (h₃ : q → y = 0) : x * y = 0 := by
      cases h₁ with
      | inr h =>
        sleep 5000 -- sleeps for 5 seconds
        save
        have : y = 0 := h₃ h
        -- We can comfortably work here
      | inl h => stop ...
    ```
    If we iterated through `alts` instead of `altsSyntax`, the `inl` alternative would be executed
    first, making partial reuse in `inr` impossible (without support for reuse with position
    adjustments).

    2- The errors are produced in the same order the alternatives appear in the code. This is not
    super important when using IDEs.
    -/
    for h : altStxIdx in *...altStxs.size do
      let altStx := altStxs[altStxIdx]
      let some altName := getAltName? altStx | continue
      if let some i := alts.findFinIdx? (·.1 == altName) then
        -- cover named alternative
        applyAltStx tacSnaps altStxs altStxIdx altStx alts[i]
        alts := alts.eraseIdx i
      else if isAltWildcard altStx then
        if alts.isEmpty then
          throwOrLogErrorAt altStx m!"Wildcard alternative is not needed"
        else
          -- cover all remaining alternatives
          for alt in alts do
            applyAltStx tacSnaps altStxs altStxIdx altStx alt
          alts := #[]
      else
        -- Skip this alternative. We have already validated the alternatives in `checkAltNames`
        -- and thrown/logged errors.
        pure ()

    -- now process remaining alternatives; these might either be unreachable or we're in `induction`
    -- without `with`. In all other cases, remaining alternatives are flagged as errors.
    for { name := altName, info, mvarId := altMVarId } in alts do
      let numFields ← getAltNumFields elimInfo altName
      let mut (_, altMVarId) ← altMVarId.introN numFields
      let some (altMVarId', subst) ← Cases.unifyEqs? numEqs altMVarId {}
        | continue  -- alternative is not reachable
      altMVarId.withContext do
        for x in subst.domain do
          if let .fvar y := subst.get x then
            if let some decl ← x.findDecl? then
              Elab.pushInfoLeaf (.ofFVarAliasInfo { id := y, baseId := x, userName := decl.userName })
      altMVarId ← if info.provesMotive then
        let (generalized', altMVarId') ← altMVarId'.introNP generalized.size
        altMVarId'.withContext do
          for x in generalized, y in generalized' do
            Elab.pushInfoLeaf (.ofFVarAliasInfo { id := y, baseId := x, userName := ← y.getUserName })
        pure altMVarId'
      else
        pure altMVarId'
      for fvarId in toClear do
        altMVarId ← altMVarId.tryClear fvarId
      altMVarId.withContext do
        for (stx, fvar) in toTag do
          Term.addLocalVarInfo stx (subst.get fvar)
      let some altMVarIds ← applyPreTac altMVarId
        | continue
      appendGoals altMVarIds
      if hasAlts && !altMVarIds.isEmpty then
        throwOrLogErrorAt tacStx m!"Alternative `{altName}` has not been provided"
        toAdmit := altMVarIds ++ toAdmit
    return toAdmit

  /-- Applies syntactic alternative to alternative goal. -/
  applyAltStx tacSnaps altStxs altStxIdx altStx alt := withRef altStx do
    let { name := altName, info, mvarId := altMVarId } := alt
    -- also checks for unknown alternatives
    let numFields ← getAltNumFields elimInfo altName
    let altVars := getAltVars altStx
    let numFieldsToName ← if altHasExplicitModifier altStx then pure numFields else getNumExplicitFields altMVarId numFields
    if altVars.size > numFieldsToName then
      throwOrLogError m!"Too many variable names provided at alternative `{altName}`: {altVars.size} provided, but {numFieldsToName} expected"
    let mut (fvarIds, altMVarId) ← altMVarId.introN numFields (altVars.toList.map getNameOfIdent') (useNamesForExplicitOnly := !altHasExplicitModifier altStx)
    -- Delay adding the infos for the pattern LHS because we want them to nest
    -- inside tacticInfo for the current alternative (in `evalAlt`)
    let addInfo : TermElabM Unit := do
      if (← getInfoState).enabled then
        if let some declName := info.declName? then
          addConstInfo (getAltNameStx altStx) declName
        saveAltVarsInfo altMVarId altStx fvarIds
    let unusedAlt := do
      addInfo
      if !isAltWildcard altStx then
        throwOrLogError m!"Alternative `{altName}` is not needed"
    let some (altMVarId', subst) ← Cases.unifyEqs? numEqs altMVarId {}
      | unusedAlt
    altMVarId.withContext do
      for x in subst.domain do
        if let .fvar y := subst.get x then
          if let some decl ← x.findDecl? then
            Elab.pushInfoLeaf (.ofFVarAliasInfo { id := y, baseId := x, userName := decl.userName })
    altMVarId ← if info.provesMotive then
      let (generalized', altMVarId') ← altMVarId'.introNP generalized.size
      altMVarId'.withContext do
        for x in generalized, y in generalized' do
          Elab.pushInfoLeaf (.ofFVarAliasInfo { id := y, baseId := x, userName := ← y.getUserName })
      pure altMVarId'
    else
      pure altMVarId'
    for fvarId in toClear do
      altMVarId ← altMVarId.tryClear fvarId
    altMVarId.withContext do
      for (stx, fvar) in toTag do
        Term.addLocalVarInfo stx (subst.get fvar)
    let some altMVarIds ← applyPreTac altMVarId
      | return
    if altMVarIds.isEmpty then
      return (← unusedAlt)

    -- select corresponding snapshot bundle for incrementality of this alternative
    -- note that `tacSnaps[altStxIdx]?` is `none` if `tacSnap?` was `none` to begin with
    withTheReader Term.Context ({ · with tacSnap? := tacSnaps[altStxIdx]? }) do
    -- all previous alternatives have to be unchanged for reuse
    Term.withNarrowedArgTacticReuse (stx := mkNullNode altStxs) (argIdx := altStxIdx) fun altStx => do
    -- everything up to rhs has to be unchanged for reuse
    Term.withNarrowedArgTacticReuse (stx := altStx) (argIdx := 1) fun rhs? => do
    Term.withNarrowedArgTacticReuse (stx := rhs?) (argIdx := 1) fun _rhs => do
    -- disable reuse if rhs is run multiple times
    Term.withoutTacticIncrementality (altMVarIds.length != 1 || isAltWildcard altStx) do
      for altMVarId' in altMVarIds do
        evalAlt altMVarId' altStx addInfo

  /-- Applies `induction .. with $preTac | ..`, if any, to an alternative goal. -/
  applyPreTac (mvarId : MVarId) : TacticM (Option (List MVarId)) :=
    if optPreTac.isNone then
      return some [mvarId]
    else
      -- disable incrementality for the pre-tactic to avoid non-monotonic progress reporting; it
      -- would be possible to include a custom task around the pre-tac with an appropriate range in
      -- the snapshot such that it is cached as well if it turns out that this is valuable
      Term.withoutTacticIncrementality true do
        let go := evalTacticAt optPreTac[0] mvarId
        if (← read).recover then
          let saved ← saveState
          Tactic.tryCatch go fun ex => do
            logException ex
            let msgLog ← Core.getMessageLog
            saved.restore (restoreInfo := false)
            Core.setMessageLog msgLog
            admitGoal mvarId
            return none
        else
          go

end ElimApp

/-
  Recall that
  ```
  generalizingVars := optional (" generalizing " >> many1 ident)
  «induction»  := leading_parser nonReservedSymbol "induction " >> majorPremise >> usingRec >> generalizingVars >> optional inductionAlts
  ```
  `stx` is syntax for `induction` or `fun_induction`. -/
def getUserGeneralizingFVarIds (stx : Syntax) : TacticM (Array FVarId) :=
  withRef stx do
    let generalizingStx :=
    if stx.getKind == ``Lean.Parser.Tactic.induction then
      stx[3]
    else if stx.getKind == ``Lean.Parser.Tactic.funInduction then
      stx[2]
    else
      panic! "getUserGeneralizingFVarIds: Unexpected syntax kind {stx.getKind}"
    if generalizingStx.isNone then
      pure #[]
    else
      trace[Elab.induction] "{generalizingStx}"
      let vars := generalizingStx[1].getArgs
      getFVarIds vars

-- process `generalizingVars` subterm of induction Syntax `stx`.
def generalizeVars (mvarId : MVarId) (stx : Syntax) (targets : Array Expr) (elimExpr : Expr) : TacticM (Array FVarId × MVarId) :=
  mvarId.withContext do
    let userFVarIds ← getUserGeneralizingFVarIds stx
    let forbidden1 ← mkGeneralizationForbiddenSet targets
    let forbidden2 ← mkGeneralizationForbiddenSet #[elimExpr]
    let mut s ← getFVarSetToGeneralize targets (forbidden1.union forbidden2)
    for userFVarId in userFVarIds do
      if forbidden1.contains userFVarId then
        throwError "Variable `{mkFVar userFVarId}` cannot be generalized because the induction target depends on it"
      if forbidden2.contains userFVarId then
        throwError "Variable `{mkFVar userFVarId}` cannot be generalized because the induction principle depends on it"
      if s.contains userFVarId then
        throwOrLogError m!"Unnecessary `generalizing` argument: Variable `{mkFVar userFVarId}` is generalized automatically"
      s := s.insert userFVarId
    let fvarIds ← sortFVarIds s.toArray
    let (fvarIds, mvarId') ← mvarId.revert fvarIds
    return (fvarIds, mvarId')

/--
Given `inductionAlts` of the form
```
syntax inductionAlts := "with " (tactic)? withPosition( (colGe inductionAlt)*)
```
Return an array containing its alternatives.
-/
def getAltsOfInductionAlts (inductionAlts : Syntax) : Array Syntax :=
  inductionAlts[2].getArgs

/--
Given `inductionAlts` of the form
```
syntax inductionAlts := "with " (tactic)? withPosition( (colGe inductionAlt)*)
```
runs `cont (some alts)` where `alts` is an array containing all `inductionAlt`s while disabling incremental
reuse if any other syntax changed. If there's no `with` clause, then runs `cont none`.
-/
def withAltsOfOptInductionAlts (optInductionAlts : Syntax)
    (cont : Option (Array Syntax) → TacticM α) : TacticM α :=
  Term.withNarrowedTacticReuse (stx := optInductionAlts) (fun optInductionAlts =>
    if optInductionAlts.isNone then
      -- if there are no alternatives, what to compare is irrelevant as there will be no reuse
      (mkNullNode #[], mkNullNode #[])
    else
      -- if there are no alts, then use the `with` token for `inner` for a ref for messages
      let altStxs := optInductionAlts[0].getArg 2
      let inner := if altStxs.getNumArgs > 0 then altStxs else optInductionAlts[0][0]
      -- `with` and tactic applied to all branches must be unchanged for reuse
      (mkNullNode optInductionAlts[0].getArgs[*...2], inner))
    (fun alts? =>
      if optInductionAlts.isNone then      -- no `with` clause
        cont none
      else if alts?.isOfKind nullKind then -- has alts
        cont (some alts?.getArgs)
      else                                 -- has `with` clause, but no alts
        cont (some #[]))

/--
Check for the specific proof structure `induction h with n n_ih` that can arise from
Natural-Numbers-Game-style `induction` proofs being used in standard Lean style proofs.

These errors are provided with a custom error explanation.
-/
def checkForInductionWithNoAlts (tacticKind : String) (optInductionAlts : Syntax) : TacticM Unit := do
  if let (.node _ `null #[
    .node _ ``Parser.Tactic.inductionAlts #[
      .atom _ "with",
      .node _ `null #[.node _ ``Lean.Parser.Tactic.«unknown» #[var, .missing]]
    ]
  ]) := optInductionAlts then
    -- Usually errors are suppressed for syntax containing `.missing` nodes, but this named error is
    -- listed in `Lean.Core.getAndEmptySnapshotTasks` as an error that ignores suppression.
    throwNamedErrorAt optInductionAlts lean.inductionWithNoAlts
      m!"Invalid syntax for {tacticKind} tactic: The `with` keyword must be followed by a tactic or by an alternative (e.g. `| zero =>`), but here it is followed by the identifier `{var}`."

/--
Separate out the optional `with` tactics from the rest of the alternates
-/
def getOptPreTacOfOptInductionAlts (optInductionAlts : Syntax) : Syntax :=
  if optInductionAlts.isNone then mkNullNode else optInductionAlts[0][1]

/--
Returns true if the `Lean.Parser.Tactic.inductionAlt` either has more than one alternative
or has no RHS.
-/
def shouldExpandAlt (alt : Syntax) : Bool :=
  alt[0].getNumArgs > 1 || (1 < alt.getNumArgs && alt[1].getNumArgs == 0)

/--
Returns `some #[alt_1, ..., alt_n]` if `alt` has multiple LHSs or if `alt` has no RHS.
If there is no RHS, it is filled in with a hole.
-/
def expandAlt? (alt : Syntax) : Option (Array Syntax) := Id.run do
  if shouldExpandAlt alt then
    some <| alt[0].getArgs.map fun lhs =>
      let alt := alt.setArg 0 (mkNullNode #[lhs])
      if 1 < alt.getNumArgs && alt[1].getNumArgs == 0 then
        alt.setArg 1 <| mkNullNode #[mkAtomFrom lhs "=>", mkHole lhs]
      else
        alt
  else
    none

/--
Given `inductionAlts` of the form
```
syntax inductionAlts := "with " (tactic)? withPosition( (colGe inductionAlt)*)
```
Return `some inductionAlts'` if one of the alternatives has multiple LHSs or no RHS.
In the new `inductionAlts'` all alternatives have a single LHS.

Remark: the `RHS` of alternatives with multi LHSs is copied.
-/
def expandInductionAlts? (inductionAlts : Syntax) : Option Syntax := Id.run do
  let alts := getAltsOfInductionAlts inductionAlts
  if alts.any shouldExpandAlt then
    let mut altsNew := #[]
    for alt in alts do
      if let some alt' := expandAlt? alt then
        altsNew := altsNew ++ alt'
      else
        altsNew := altsNew.push alt
    some <| inductionAlts.setArg 2 (mkNullNode altsNew)
  else
    none

def inductionAltsPos (stx : Syntax) : Nat :=
  if stx.getKind == ``Lean.Parser.Tactic.induction then
    4
  else if stx.getKind == ``Lean.Parser.Tactic.cases then
    3
  else if stx.getKind == ``Lean.Parser.Tactic.funInduction then
    3
  else if stx.getKind == ``Lean.Parser.Tactic.funCases then
    2
  else
    panic! s!"inductionAltsSyntaxPos: Unexpected syntax kind {stx.getKind}"

/--
Expand
```
syntax "induction " term,+ (" using " ident)?  ("generalizing " (colGt term:max)+)? (inductionAlts)? : tactic
```
if `inductionAlts` has an alternative with multiple LHSs, and likewise for
`cases`, `fun_induction`, `fun_cases`.
-/
def expandInduction? (induction : Syntax) : Option Syntax := do
  let inductionAltsPos := inductionAltsPos induction
  let optInductionAlts := induction[inductionAltsPos]
  guard <| !optInductionAlts.isNone
  let inductionAlts' ← expandInductionAlts? optInductionAlts[0]
  return induction.setArg inductionAltsPos (mkNullNode #[inductionAlts'])

/--
  We may have at most one `| _ => ...` (wildcard alternative), and it must not set variable names.
  The idea is to make sure users do not write unstructured tactics. -/
def checkAltsOfOptInductionAlts (optInductionAlts : Syntax) : TacticM Unit :=
  unless optInductionAlts.isNone do
    let mut found := false
    for alt in getAltsOfInductionAlts optInductionAlts[0] do
      if isAltWildcard alt then
        unless (getAltVars alt).isEmpty do
          throwErrorAt alt "The wildcard alternative `| _ => ...` must not specify variable names"
        if found then
          throwErrorAt alt "More than one wildcard alternative `| _ => ...` used"
        found := true

def getInductiveValFromMajor (induction : Bool) (major : Expr) : TacticM InductiveVal :=
  liftMetaMAtMain fun mvarId => do
    let majorType ← inferType major
    let majorType ← whnf majorType
    matchConstInduct majorType.getAppFn
      (fun _ => do
        let tacticName := if induction then `induction else `cases
        let mut hint := m!"\n\nExplanation: the `{tacticName}` tactic is for constructor-based reasoning \
          as well as for applying custom {tacticName} principles with a 'using' clause or a registered '@[{tacticName}_eliminator]' theorem. \
          The above type neither is an inductive type nor has a registered theorem."
        if majorType.isProp then
          hint := m!"{hint}\n\n\
            Consider using the 'by_cases' tactic, which does true/false reasoning for propositions."
        else if majorType.isType then
          hint := m!"{hint}\n\n\
            Type universes are not inductive types, and type-constructor-based reasoning is not possible. \
            This is a strong limitation. According to Lean's underlying theory, the only provable distinguishing \
            feature of types is their cardinalities."
        Meta.throwTacticEx tacticName mvarId m!"major premise type is not an inductive type{indentExpr majorType}{hint}")
      (fun val _ => pure val)

/--
Elaborates the term in the `using` clause. We want to allow parameters to be instantiated
(e.g. `using foo (p := …)`), but preserve other parameters, like the motives, as parameters,
without turning them into MVars. So this uses `abstractMVars` at the end. This is inspired by
`Lean.Elab.Tactic.addSimpTheorem`.

It also elaborates without `heedElabAsElim` so that users can use constants that are marked
`elabAsElim` in the `using` clause`.
-/
def elabTermForElim (stx : Syntax) : TermElabM Expr := do
  -- Short-circuit elaborating plain identifiers
  if stx.isIdent then
    if let some e ← Term.resolveId? stx (withInfo := true) then
      return e
  Term.withoutErrToSorry <| Term.withoutHeedElabAsElim do
    let e ← Term.elabTerm stx none (implicitLambda := false)
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let e ← instantiateMVars e
    let e := e.eta
    if e.hasMVar then
      let r ← abstractMVars (levels := false) e
      return r.expr
    else
      return e

-- `optElimId` is of the form `("using" term)?`
def getElimNameInfo (optElimId : Syntax) (targets : Array Expr) (induction : Bool) : TacticM ElimInfo := do
  let getBaseName? (elimName : Name) : MetaM (Option Name) := do
    -- not a precise check, but covers the common cases of T.recOn / T.casesOn
    -- as well as user defined T.myInductionOn to locate the constructors of T
    let t := elimName.getPrefix
    if ← isInductive t then
      return some t
    else
      return none
  if optElimId.isNone then
    if tactic.customEliminators.get (← getOptions) then
      if let some elimName ← getCustomEliminator? targets induction then
        return ← getElimInfo elimName (← getBaseName? elimName)
    unless targets.size == 1 do
      throwMissingEliminator
    let indVal ← getInductiveValFromMajor induction targets[0]!
    if induction && indVal.all.length != 1 then
      throwUnsupportedInductionType indVal.name "mutually inductive"
    if induction && indVal.isNested then
      throwUnsupportedInductionType indVal.name "a nested inductive type"
    let elimName := if induction then mkRecName indVal.name else mkCasesOnName indVal.name
    getElimInfo elimName indVal.name
  else
    let elimTerm := optElimId[1]
    let elimExpr ← withRef elimTerm do elabTermForElim elimTerm
    let baseName? ← do
      let some elimName := elimExpr.getAppFn.constName? | pure none
      getBaseName? elimName
    withRef elimTerm <| getElimExprInfo elimExpr baseName?
where
  throwMissingEliminator :=
    let tacName := if induction then "induction" else "cases"
    throwError m!"Missing eliminator: An eliminator must be provided when multiple induction \
          targets are specified and no default eliminator has been registered"
          ++ .hint' m!"Write `using <eliminator-name>` to specify an eliminator, or register a default \
                        eliminator with the attribute `[{tacName}_eliminator]`"
  throwUnsupportedInductionType (name : Name) (kind : String) :=
    throwError m!"The `induction` tactic does not support the type `{name}` because it is {kind}"
        ++ .hint' "Consider using the `cases` tactic instead"

def shouldGeneralizeTarget (e : Expr) : MetaM Bool := do
  if let .fvar fvarId .. := e then
    return (← fvarId.getDecl).hasValue -- must generalize let-decls
  else
    return true


/-- View of `Lean.Parser.Tactic.elimTarget`. -/
public structure ElimTargetView where
  hIdent? : Option Ident
  term    : Syntax

/-- Interprets a `Lean.Parser.Tactic.elimTarget`. -/
public def mkTargetView (target : Syntax) : TacticM ElimTargetView := do
  match target with
  | `(Parser.Tactic.elimTarget| $[$hIdent?:ident :]? $term) =>
    return { hIdent?, term }
  | `(Parser.Tactic.elimTarget| _%$hole : $term) =>
    let hIdent? := some <| mkIdentFrom hole (canonical := true) (← mkFreshBinderNameForTactic `h)
    return { hIdent?, term }
  | _ => return { hIdent? := none, term := .missing }

/-- Elaborated `ElimTargetView`. -/
structure ElimTargetInfo where
  view : ElimTargetView
  expr : Expr
  arg? : Option GeneralizeArg

/--
Elaborates the targets (`Lean.Parser.Tactic.elimTarget`),
generalizing them if requested or if otherwise necessary.

Returns
1. the targets as fvars and
2. an array of identifier/fvarid pairs so that the `induction`/`cases` tactic can
   annotate any user-supplied target hypothesis names using `Term.addLocalVarInfo`.

Modifies the current goal when generalizing.
-/
-- This is public for now as it is used in Mathlib's `induction'` and `cases'` tactics,
-- which are no longer used in Mathlib, but are still prevalent in downstream projects.
public def elabElimTargets (targets : Array Syntax) : TacticM (Array Expr × Array (Ident × FVarId)) :=
  withMainContext do
    let infos : Array ElimTargetInfo ← targets.mapM fun target => do
      let view ← mkTargetView target
      let expr ← elabTerm view.term none
      let arg? : Option GeneralizeArg :=
        if let some hIdent := view.hIdent? then
          some { expr, hName? := hIdent.getId }
        else if ← shouldGeneralizeTarget expr then
          some { expr }
        else
          none
      pure { view, expr, arg? }
    if infos.all (·.arg?.isNone) then
      return (infos.map (·.expr), #[])
    else
      liftMetaTacticAux fun mvarId => do
        let (fvarIdsNew, mvarId) ← mvarId.generalize (infos.filterMap (·.arg?))
        -- note: `fvarIdsNew` contains the generalized variables followed by all the `h` variables
        let mut result := #[]
        let mut j := 0
        for info in infos do
          if info.arg?.isSome then
            result := result.push (mkFVar fvarIdsNew[j]!)
            j := j + 1
          else
            result := result.push info.expr
        -- note: `fvarIdsNew[j...*]` contains all the `h` variables
        let hIdents := infos.filterMap (·.view.hIdent?)
        assert! hIdents.size + j == fvarIdsNew.size
        return ((result, hIdents.zip fvarIdsNew[j...*]), [mvarId])

/--
Generalize targets in `fun_induction` and `fun_cases`. Should behave like `elabCasesTargets` with
no targets annotated with `h : _`.
-/
def generalizeTargets (exprs : Array Expr) : TacticM (Array Expr) := do
  withMainContext do
    let exprToGeneralize ← exprs.filterM (shouldGeneralizeTarget ·)
    if exprToGeneralize.isEmpty then
      return exprs
    liftMetaTacticAux fun mvarId => do
      let (fvarIdsNew, mvarId) ← mvarId.generalize (exprToGeneralize.map ({ expr := · }))
      assert! fvarIdsNew.size == exprToGeneralize.size
      let mut result := #[]
      let mut j := 0
      for expr in exprs do
        if (← shouldGeneralizeTarget expr) then
          result := result.push (mkFVar fvarIdsNew[j]!)
          j := j+1
        else
          result := result.push expr
      return (result, [mvarId])

-- This is public for now as it is used in Mathlib's `induction'` tactic,
-- which is no longer used in Mathlib, but still prevalent in downstream projects.
public def checkInductionTargets (targets : Array Expr) : MetaM Unit := do
  let mut foundFVars : FVarIdSet := {}
  for target in targets do
    unless target.isFVar do
      throwError "Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead){indentExpr target}"
    if foundFVars.contains target.fvarId! then
      throwError "Invalid target: Target (or one of its indices) occurs more than once{indentExpr target}"
    foundFVars := foundFVars.insert target.fvarId!

/--
If `stx` has a `with` clause, runs `m` within a tactic info node on `induction/cases ... with`.
The action `m` returns a list of metavariables to admit. The purpose of this is to let the remaining after goals be recorded
in the tactic info, while preserving the semantics that when there is a `with` clause, all unhandled alternatives are admitted.
-/
def mkInitialTacticInfoForInduction (stx : Syntax) : TacticM (TacticM Info) := do
  let altsPos := inductionAltsPos stx
  let range := mkNullNode <| stx.getArgs.extract 0 altsPos |>.push stx[altsPos][0][0]
  mkInitialTacticInfo range

/--
The code path shared between `induction` and `fun_induct`; when we already have an `elimInfo`
and the `targets` contains the implicit targets
-/
def evalInductionCore (stx : Syntax) (elimInfo : ElimInfo) (targets : Array Expr)
    (mkInitInfo : TacticM Info) (toTag : Array (Ident × FVarId) := #[]) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tag ← mvarId.getTag
  mvarId.withContext do
    checkInductionTargets targets
    let targetFVarIds := targets.map (·.fvarId!)
    let (generalized, mvarId) ← generalizeVars mvarId stx targets elimInfo.elimExpr
    mvarId.withContext do
      let result ← withRef stx[1] do -- use target position as reference
        ElimApp.mkElimApp elimInfo targets tag
      trace[Elab.induction] "elimApp: {result.elimApp}"
      ElimApp.setMotiveArg mvarId result.motive targetFVarIds result.complexArgs
      -- drill down into old and new syntax: allow reuse of an rhs only if everything before it is
      -- unchanged
      -- everything up to the alternatives must be unchanged for reuse
      Term.withNarrowedArgTacticReuse (stx := stx) (argIdx := inductionAltsPos stx) fun optInductionAlts => do
      checkForInductionWithNoAlts "induction" optInductionAlts
      withAltsOfOptInductionAlts optInductionAlts fun alts? => do
        let optPreTac := getOptPreTacOfOptInductionAlts optInductionAlts
        mvarId.assign result.elimApp
        ElimApp.evalAlts elimInfo result.alts optPreTac alts? mkInitInfo stx[0]
          (generalized := generalized) (toClear := targetFVarIds) (toTag := toTag)
        appendGoals result.others.toList

/--
A variant of the forall telescope that preserves binder names.
Declares the fields of the instantiated constructor type `ctorType`.
-/
private def withFieldDecls {α} (ctorType : Expr) (numFields : Nat) (rename : Nat → Name → MetaM Name)
    (k : Array Expr → MetaM α) : MetaM α :=
  go ctorType #[]
where
  go (type : Expr) (ys : Array Expr) : MetaM α := do
    if ys.size < numFields then
      -- The kernel counts fields syntactically, so the binders are visible without reduction.
      let .forallE n d b _ := type | throwError "unexpected constructor type{indentExpr ctorType}"
      withLocalDeclD (← rename ys.size n) d fun y => go (b.instantiate1 y) (ys.push y)
    else
      k ys
  termination_by numFields - ys.size

/--
Matches `⟨y.f₁, …, y.fₙ⟩`, given as the constructor `ctorVal` applied to `params` and the projections
`projs`, and returns `y`. Proof fields are ignored (proof irrelevance), so `⟨y.val, h⟩` matches too.
-/
private def foldCtorOfProjs (ctorVal : ConstructorVal) (us : List Level) (params projs : Array Expr)
    (isProof : Array Bool) (y : Expr) (e : Expr) : Option Expr := do
  let e := e.cleanupAnnotations
  guard <| e.isAppOfArity ctorVal.name (ctorVal.numParams + ctorVal.numFields)
  let .const _ us' := e.getAppFn | none
  guard <| us' == us
  let args := e.getAppArgs
  guard <| (Array.range ctorVal.numParams).all fun i => args[i]!.cleanupAnnotations == params[i]!
  guard <| (Array.range ctorVal.numFields).all fun i =>
    isProof[i]! || args[ctorVal.numParams + i]!.cleanupAnnotations == projs[i]!
  return y

/--
Matches `⟨y₁, …, yₙ⟩.fᵢ`, where the constructor application is exactly `ctorApp`, given as `Expr.proj`
or as an application of the projection function `projFns[i]`, and returns `yᵢ`.
-/
private def foldProjOfCtor (ctorVal : ConstructorVal) (projFns : Array (Option Name)) (ctorApp : Expr)
    (ys : Array Expr) (e : Expr) : Option Expr := do
  let e := e.cleanupAnnotations
  match e with
  | .proj structName i x =>
    guard <| structName == ctorVal.induct && x.cleanupAnnotations == ctorApp
    ys[i]?
  | .app .. =>
    let .const declName _ := e.getAppFn | none
    let some i := projFns.findIdx? (· == some declName) | none
    guard <| e.getAppNumArgs == ctorVal.numParams + 1 && e.appArg!.cleanupAnnotations == ctorApp
    ys[i]?
  | _ => none

/-- The type of the single field of the structure constructor `ctorVal` applied to `params`. -/
private def oneFieldType (ctorVal : ConstructorVal) (us : List Level) (params : Array Expr) :
    MetaM Expr := do
  let ctorType := (ctorVal.type.instantiateLevelParams ctorVal.levelParams us)
    |>.getForallBodyMaxDepth ctorVal.numParams |>.instantiateRev params
  -- The kernel counts fields syntactically, so the binder is visible without reduction.
  let .forallE _ fieldType _ _ := ctorType | throwError "unexpected constructor type{indentExpr ctorType}"
  return fieldType

/--
Replaces `x : S params` by `⟨y⟩`, where `y` is a fresh variable named like `x`. The projections
`⟨y⟩.f` created by the substitution fold back to `y`.
-/
private def replaceByCtor (mvarId : MVarId) (x : FVarId) (ctorVal : ConstructorVal) (us : List Level)
    (params : Array Expr) : MetaM (Option ChangeVarsResult) := do
  withLocalDeclD (← x.getUserName) (← oneFieldType ctorVal us params) fun y => do
    let xVal := mkAppN (mkConst ctorVal.name us) (params.push y)
    let yVal ← mkProjFn ctorVal us params 0 (mkFVar x)
    let projFn := (getStructureInfo? (← getEnv) ctorVal.induct).bind (·.getProjFn? 0)
    mvarId.changeVars #[x] #[y] #[xVal] #[yVal] (foldProjOfCtor ctorVal #[projFn] xVal #[y])

/--
Replaces `x` by `y.f`, where `y : S params` is a fresh variable named like `x`. The constructor
applications `⟨y.f⟩` created by the substitution fold back to `y`.
-/
private def replaceByProj (mvarId : MVarId) (x : FVarId) (ctorVal : ConstructorVal) (us : List Level)
    (params : Array Expr) : MetaM (Option ChangeVarsResult) := do
  withLocalDeclD (← x.getUserName) (mkAppN (mkConst ctorVal.induct us) params) fun y => do
    let xVal ← mkProjFn ctorVal us params 0 y
    let yVal := mkAppN (mkConst ctorVal.name us) (params.push (mkFVar x))
    let isProof ← Meta.isProof (mkFVar x)
    mvarId.changeVars #[x] #[y] #[xVal] #[yVal] (foldCtorOfProjs ctorVal us params #[xVal] #[isProof] y)

/--
The goal of `induction` together with the expressions that have to be kept in sync with it while
the indices of the targets are turned into variables.
-/
private structure IndexState where
  mvarId   : MVarId
  targets  : Array Expr
  elimInfo : ElimInfo
  toTag    : Array (Ident × FVarId)

/-- Transports `s` along a change of variables of `s.mvarId`. -/
private def IndexState.apply (s : IndexState) (r : ChangeVarsResult) : IndexState where
  mvarId   := r.mvarId
  targets  := s.targets.map r.transport
  elimInfo := { s.elimInfo with
    elimExpr := r.transport s.elimInfo.elimExpr, elimType := r.transport s.elimInfo.elimType }
  toTag    := s.toTag.map fun (id, x) => (id, (r.transport (mkFVar x)).fvarId!)

private structure IndexBijection where
  isCtor : Bool
  ctorVal : ConstructorVal
  us : List Level
  params : Array Expr

@[match_pattern]
private def IndexBijection.ctor (ctorVal : ConstructorVal) (us : List Level) (params : Array Expr) :
    IndexBijection :=
  { isCtor := true, ctorVal, us, params }

@[match_pattern]
private def IndexBijection.proj (ctorVal : ConstructorVal) (us : List Level) (params : Array Expr) :
    IndexBijection :=
  { isCtor := false, ctorVal, us, params }

private structure BijectionTower where
  fvarId : FVarId
  bijectionsInsideOut : List IndexBijection

private partial def bijectionTower? (e : Expr) (outerBijections : List IndexBijection := []) :
    MetaM (Option BijectionTower) := do
  let e := e.cleanupAnnotations
  let env ← getEnv
  match e with
  | .fvar fvarId =>
    -- Only a variable that is going to be replaced is restricted; a let-bound one stays in the
    -- context as a definition, see `changeVars`.
    if !outerBijections.isEmpty && (← fvarId.getDecl).isImplementationDetail then return none
    return some { fvarId, bijectionsInsideOut := outerBijections }
  | .proj structName i x =>
    let some ctorVal := getNonRecStructureCtor? env structName | return none
    if ctorVal.numFields ≠ 1 then return none
    let xType ← whnfD (← inferType x) -- TODO: is this the right Transparency?
    let .const _ us := xType.getAppFn | return none
    let params := xType.getAppArgs
    let outerBijections := .proj ctorVal us params :: outerBijections
    bijectionTower? x outerBijections
  | .app .. =>
    let .const declName us := e.getAppFn | return none
    let args := e.getAppArgs
    if let some projInfo := env.getProjectionFnInfo? declName then
      let some ctorVal ← isCtor? projInfo.ctorName | return none
      if ctorVal.numFields ≠ 1 then return none
      if args.size ≠ projInfo.numParams + 1 ∨ !isNonRecStructure env ctorVal.induct then return none
      let params := args.extract 0 projInfo.numParams
      let outerBijections := .proj ctorVal us params :: outerBijections
      bijectionTower? args[projInfo.numParams]! outerBijections
    else
      let some ctorVal ← isCtor? declName | return none
      if ctorVal.numFields ≠ 1 then return none
      if args.size ≠ ctorVal.numParams + ctorVal.numFields ∨ !isNonRecStructure env ctorVal.induct then return none
      let params := args.extract 0 ctorVal.numParams
      let field := args[ctorVal.numParams]!
      let outerBijections := .ctor ctorVal us params :: outerBijections
      bijectionTower? field outerBijections
  | _ =>
    return none

/--
Turns the index subterm `e` into a variable by a definitional change of variables if `e` is a
structure constructor application `⟨x₁, …, xₙ⟩` (`xᵢ ↦ y.fᵢ`) or a projection `x.f`
(`x ↦ ⟨y₁, …, yₙ⟩`) of variables; otherwise recurses into the first non-variable argument.
Variables that are targets themselves are left alone, replacing them would make another target
non-atomic. The expressions `others` are transported to the new goal, see `MVarId.changeVars`.
-/
private partial def changeStructIndexVars? (mvarId : MVarId) (targets others : Array Expr) (bijectionTower : BijectionTower) :
    MetaM (Option ChangeVarsResult) := do
  match bijectionTower with
  | .proj structName us params innerTower =>
    projStep structName us params innerTower -- TODO, UNDER CONSTRUCTION
  | .app .. | .const .. =>
    let .const declName us := e.getAppFn | return none
    let args := e.getAppArgs
    if let some projInfo := env.getProjectionFnInfo? declName then
      let ctorVal ← getConstInfoCtor projInfo.ctorName
      unless args.size == projInfo.numParams + 1 && isNonRecStructure env ctorVal.induct do return none
      projStep ctorVal us (args.extract 0 projInfo.numParams) projInfo.i args.back!
    else
      let some (.ctorInfo ctorVal) := env.find? declName | return none
      unless args.size == ctorVal.numParams + ctorVal.numFields && isNonRecStructure env ctorVal.induct do
        return none
      let params := args.extract 0 ctorVal.numParams
      let fields := args.extract ctorVal.numParams
      for field in fields do
        unless ← isCandidate field do return ← recurse field
      unless fields.allDiff do return none
      let yName ← if h : fields.size = 1 then fields[0].fvarId!.getUserName else mkFreshUserName `x
      withLocalDeclD yName (mkAppN (mkConst ctorVal.induct us) params) fun y => do
        let xsVals ← (Array.range fields.size).mapM (mkProjFn ctorVal us params · y)
        let isProof ← fields.mapM (Meta.isProof ·)
        let fold := foldCtorOfProjs ctorVal us params xsVals isProof y
        mvarId.changeVars (fields.map (·.fvarId!)) #[y] xsVals #[e] fold others
  | _ => return none
where
  isCandidate (x : Expr) : MetaM Bool := do
    unless x.isFVar do return false
    if targets.contains x then return false
    let decl ← x.fvarId!.getDecl
    return !decl.isLet && !decl.isAuxDecl
  recurse (x : Expr) : MetaM (Option ChangeVarsResult) :=
    if x.isFVar then pure none else changeStructIndexVars? mvarId targets others x
  projStep (ctorVal : ConstructorVal) (us : List Level) (params : Array Expr) (innerTower : BijectionTower) :
      MetaM (Option ChangeVarsResult) := do
    unless ← isCandidate x do return ← recurse x
    let ctorType := (ctorVal.type.instantiateLevelParams ctorVal.levelParams us)
      |>.getForallBodyMaxDepth ctorVal.numParams |>.instantiateRev params
    let rename j n := if j == i then x.fvarId!.getUserName else mkFreshUserName n
    withFieldDecls ctorType ctorVal.numFields rename fun ys => do
      let xVal := mkAppN (mkAppN (mkConst ctorVal.name us) params) ys
      let ysVals ← (Array.range ys.size).mapM (mkProjFn ctorVal us params · x)
      let structInfo? := getStructureInfo? (← getEnv) ctorVal.induct
      let projFns := (Array.range ys.size).map fun j => structInfo?.bind (·.getProjFn? j)
      let fold := foldProjOfCtor ctorVal projFns xVal ys
      mvarId.changeVars #[x.fvarId!] ys #[xVal] ysVals fold others

/--
Makes the implicit targets (the indices of the explicit `targets`) variables where a definitional
change of variables suffices, see `changeStructIndexVars?`. Returns all targets and the updated
`toTag` and `elimInfo`.
-/
private def changeStructIndexVars (elimInfo : ElimInfo) (targets : Array Expr)
    (toTag : Array (Ident × FVarId)) :
    TacticM (Array Expr × Array (Ident × FVarId) × ElimInfo) := do
  let mut elimInfo := elimInfo
  let mut toTag := toTag
  let mut allTargets ← withMainContext <| addImplicitTargets elimInfo targets
  let n := allTargets.size
  let mut bijectionTowers : Array BijectionTower := #[]
  for h : i in *...n do
    let target := allTargets[i]
    let some bijectionTower ← bijectionTower? target | sorry -- error
    -- Two targets over the same variable can never become independent variables.
    if let some j := bijectionTowers.findIdx? (·.fvarId == bijectionTower.fvarId) then
      throwError "Invalid target: The variable `{mkFVar bijectionTower.fvarId}` occurs in more than one \
        target (or index), consider using the `cases` tactic instead{indentExpr allTargets[j]!}\n{indentExpr target}"
    bijectionTowers := bijectionTowers.push bijectionTower
  for bijectionTower in bijectionTowers do
    if bijectionTower.bijectionsInsideOut.isEmpty then continue
    for bijection in bijectionTower.bijectionsInsideOut do
      -- TODO
    let substitutionTargets := allTargets ++ #[elimInfo.elimExpr, elimInfo.elimType]
    let some result ← withMainContext do -- TODO: move withMainContext out to the top?
      changeStructIndexVars? (← getMainGoal) allTargets substitutionTargets target | break
    toTag := toTag.map fun (id, fvarId) => (id, (result.substitutions.get fvarId).fvarId!) -- TODO: can there be multiple substitutions at once?
    allTargets := result.others.extract 0 n
    elimInfo := { elimInfo with elimExpr := result.others[n]!, elimType := result.others[n + 1]! }
  return (allTargets, toTag, elimInfo)

@[builtin_tactic Lean.Parser.Tactic.induction, builtin_incremental]
def evalInduction : Tactic := fun stx =>
  match expandInduction? stx with
  | some stxNew => withMacroExpansion stx stxNew <| evalTactic stxNew
  | _ => focus do
    -- save initial info before the goal is transformed while elaborating the targets
    let mkInitInfo ← mkInitialTacticInfoForInduction stx
    -- Disable tactic incrementality during setup to prevent nested `by` blocks (e.g. in `using`)
    -- from consuming the snapshot meant for `evalAlts`.
    let (targets, toTag, elimInfo) ← Term.withoutTacticIncrementality true do
      let (targets, toTag) ← elabElimTargets stx[1].getSepArgs
      let elimInfo ← withMainContext <| getElimNameInfo stx[2] targets (induction := true)
      changeStructIndexVars elimInfo targets toTag
    evalInductionCore stx elimInfo targets mkInitInfo toTag


register_builtin_option tactic.fun_induction.unfolding : Bool := {
  defValue := true
  descr    := "if set to `true`, then `fun_induction` and `fun_cases` will use the \"unfolding \
    functional induction (resp. cases) principle\" (`….induct_unfolding`/`….fun_cases_unfolding`), \
    which will attempt to replace the function goal of interest in the goal with the appropriate \
    right-hand-side in each case. If `false`, the regular \"functional induction principle\" \
    (`….induct`/`….fun_cases`) is used."
}

/--
Elaborates the `foo args` of `fun_induction` or `fun_cases`, inferring the args if omitted from the goal
-/
def elabFunTargetCall (cases : Bool) (stx : Syntax) : TacticM Expr := do
  match stx with
  | `($id:ident) =>
    let fnName ← realizeGlobalConstNoOverloadWithInfo id
    let unfolding := tactic.fun_induction.unfolding.get (← getOptions)
    let some funIndInfo ← getFunIndInfo? (cases := cases) (unfolding := unfolding) fnName |
      let theoremKind := if cases then "cases" else "induction"
      throwError "No functional {theoremKind} theorem for `{.ofConstName fnName}`, or the function is mutually recursive"
    let candidates ← FunInd.collect funIndInfo (← getMainGoal)
    if candidates.isEmpty then
      throwError "Could not find suitable call of `{.ofConstName fnName}` in the goal"
    if candidates.size > 1 then
      throwError "Found more than one suitable call of `{.ofConstName fnName}` in the goal. \
        Please include the desired arguments."
    pure candidates[0]!
  | _ =>
    -- The call is one that is already in the goal, so deprecated constants are not reported.
    Term.withoutCheckDeprecated <| elabTerm stx none

/--
Elaborates the `foo args` of `fun_induction` or `fun_cases`, returning the `ElabInfo` and targets.
-/
def elabFunTarget (cases : Bool) (stx : Syntax) : TacticM (ElimInfo × Array Expr) := do
  withRef stx <| withMainContext do
    let funCall ← elabFunTargetCall cases stx
    funCall.withApp fun fn funArgs => do
    let .const fnName fnUs := fn |
      throwError "Expected application headed by a function constant"
    let unfolding := tactic.fun_induction.unfolding.get (← getOptions)
    let some funIndInfo ← getFunIndInfo? (cases := cases) (unfolding := unfolding) fnName |
      let theoremKind := if cases then "cases" else "induction"
      throwError "No functional {theoremKind} theorem for `{.ofConstName fnName}`, or the function is mutually recursive"
    if funArgs.size != funIndInfo.params.size then
      throwError "Expected fully applied application of `{.ofConstName fnName}` with \
        {funIndInfo.params.size} arguments, but found {funArgs.size} arguments"
    let mut params := #[]
    let mut targets := #[]
    let mut us := #[]
    for u in fnUs, b in funIndInfo.levelMask do
      if b then
        us := us.push u
    for a in funArgs, kind in funIndInfo.params do
      match kind with
      | .dropped => pure ()
      | .param => params := params.push a
      | .target => targets := targets.push a
    if cases then
      trace[Elab.cases] "us: {us}\nparams: {params}\ntargets: {targets}"
    else
      trace[Elab.induction] "us: {us}\nparams: {params}\ntargets: {targets}"

    let elimExpr := mkAppN (.const funIndInfo.funIndName us.toList) params
    let elimInfo ← getElimExprInfo elimExpr
    unless targets.size = elimInfo.targetsPos.size do
      let tacName := if cases then "fun_cases" else "fun_induction"
      throwError "{tacName} got confused trying to use \
        `{.ofConstName funIndInfo.funIndName}`. Does it take {targets.size} or \
        {elimInfo.targetsPos.size} targets?"
    return (elimInfo, targets)

@[builtin_tactic Lean.Parser.Tactic.funInduction, builtin_incremental]
def evalFunInduction : Tactic := fun stx =>
  match expandInduction? stx with
  | some stxNew => withMacroExpansion stx stxNew <| evalTactic stxNew
  | _ => focus do
    let mkInitInfo ← mkInitialTacticInfoForInduction stx
    let (elimInfo, targets) ← Term.withoutTacticIncrementality true do
      let (elimInfo, targets) ← elabFunTarget (cases := false) stx[1]
      let targets ← generalizeTargets targets
      return (elimInfo, targets)
    evalInductionCore stx elimInfo targets mkInitInfo

/--
The code path shared between `cases` and `fun_cases`; when we already have an `elimInfo`
and the `targets` contains the implicit targets
-/
def evalCasesCore (stx : Syntax) (elimInfo : ElimInfo) (targets : Array Expr)
    (mkInitInfo : TacticM Info) (toTag : Array (Ident × FVarId) := #[]) : TacticM Unit := do
  let targetRef := stx[1]
  let mvarId ← getMainGoal
  let tag ← mvarId.getTag
  mvarId.withContext do
    let result ← withRef targetRef <| ElimApp.mkElimApp elimInfo targets tag
    let elimArgs := result.elimArgs
    let targets ← elimInfo.targetsPos.mapM fun i => instantiateMVars elimArgs[i]!
    let motiveType ← inferType elimArgs[elimInfo.motivePos]!
    let mvarId ← generalizeTargetsEq mvarId motiveType targets
    let (targetsNew, mvarId) ← mvarId.introN targets.size
    mvarId.withContext do
      ElimApp.setMotiveArg mvarId elimArgs[elimInfo.motivePos]!.mvarId! targetsNew result.complexArgs
      -- drill down into old and new syntax: allow reuse of an rhs only if everything before it is
      -- unchanged
      -- everything up to the alternatives must be unchanged for reuse
      Term.withNarrowedArgTacticReuse (stx := stx) (argIdx := inductionAltsPos stx) fun optInductionAlts => do
      checkForInductionWithNoAlts "case analysis" optInductionAlts
      withAltsOfOptInductionAlts optInductionAlts fun alts? => do
        let optPreTac := getOptPreTacOfOptInductionAlts optInductionAlts
        mvarId.assign result.elimApp
        ElimApp.evalAlts elimInfo result.alts optPreTac alts? mkInitInfo stx[0]
          (numEqs := targets.size) (toClear := targetsNew) (toTag := toTag)

@[builtin_tactic Lean.Parser.Tactic.cases, builtin_incremental]
def evalCases : Tactic := fun stx =>
  match expandInduction? stx with
  | some stxNew => withMacroExpansion stx stxNew <| evalTactic stxNew
  | _ => focus do
    let mkInitInfo ← mkInitialTacticInfoForInduction stx
    -- syntax (name := cases) "cases " elimTarget,+ (" using " term)? (inductionAlts)? : tactic
    let (targets, toTag, elimInfo) ← Term.withoutTacticIncrementality true do
      let (targets, toTag) ← elabElimTargets stx[1].getSepArgs
      let elimInfo ← withMainContext <| getElimNameInfo stx[2] targets (induction := false)
      let targets ← withMainContext <| addImplicitTargets elimInfo targets
      return (targets, toTag, elimInfo)
    evalCasesCore stx elimInfo targets mkInitInfo toTag

@[builtin_tactic Lean.Parser.Tactic.funCases, builtin_incremental]
def evalFunCases : Tactic := fun stx =>
  match expandInduction? stx with
  | some stxNew => withMacroExpansion stx stxNew <| evalTactic stxNew
  | _ => focus do
    let mkInitInfo ← mkInitialTacticInfoForInduction stx
    let (elimInfo, targets) ← Term.withoutTacticIncrementality true do
      let (elimInfo, targets) ← elabFunTarget (cases := true) stx[1]
      let targets ← generalizeTargets targets
      return (elimInfo, targets)
    evalCasesCore stx elimInfo targets mkInitInfo

builtin_initialize
  registerTraceClass `Elab.cases
  registerTraceClass `Elab.induction

end Lean.Elab.Tactic
