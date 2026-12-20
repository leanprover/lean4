/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic
import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver
import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function
import Std.Tactic.BVDecide.EPR.BitVec
import Std.Tactic.BVDecide.Bitblast.Substitute
import Lean.Meta.Tactic.BVDecide.EPR.InstSets
import Lean.Util.ForEachExprWhere

/-!
This module contains the implementation of EPR handling via MBQI.
-/

namespace Lean.Meta.Tactic.BVDecide

open Std.Tactic.BVDecide

namespace Cegar

/--
A Z3 style projection of an argument of a predicate or function onto the values of its instantiation
set. Values in `values` are mapped to themselves, all other values are mapped to `elseValue`, which is
in `values`.
-/
structure Projection where
  /--
  All values of the inst set for the argument position this projection applies to.
  -/
  values : Array BVExpr.PackedBitVec
  /--
  The default value chosen by the projection if the input is not in `values`.
  -/
  elseValue : BVExpr.PackedBitVec

def mkEqConst (atom : (w : Nat) × BVExpr w) (val : BVExpr.PackedBitVec) : BVLogicalExpr :=
  if h : val.w = atom.1 then .literal (.eq atom.2 (.const (h ▸ val.bv))) else unreachable!

/--
Produce a reified expression equivalent to `proj arg = input`.
-/
def mkInputCheck (proj? : Option Projection) (arg : (w : Nat) × BVExpr w)
    (input : BVExpr.PackedBitVec) : BVLogicalExpr :=
  match proj? with
  | none => mkEqConst arg input
  | some proj =>
    if h : proj.elseValue.w = input.w then
      let memInstSet := .not <| proj.values.foldl (init := .const true) fun acc normalVal =>
        .and acc (.not <| mkEqConst arg normalVal)
      let defaultCheck := mkEqConst arg input
      let projectedCheck := .const <| (proj.elseValue.bv.cast h) == input.bv
      -- if arg ∈ instSet then arg == input else elseValue == input
      .ite memInstSet defaultCheck projectedCheck
    else
      unreachable!

/--
Produce a reified expression equivalent to `∀ i, input[i] = proj arg[i]`
-/
def mkInputsCheck (proj : Array (Option Projection)) (args : Array ((w : Nat) × BVExpr w))
    (inputs : Array BVExpr.PackedBitVec) : BVLogicalExpr := Id.run do
  let mut check := .const true
  for h : idx in 0...args.size do
    check := .and check (mkInputCheck proj[idx]! args[idx] inputs[idx]!)
  return check

namespace FunModel

/--
Given a `model` and a `pred`icate application, as well as potential `proj`ections on the
`pred`'s arguments, we compute a total predicate consistent with the current model, applied to these
the arguments of `pred`, using projections on arguments as available.
-/
def predCompletion (model : FunModel) (pred : EprTemplate.PredAtom) (proj : Array (Option Projection)) :
    BVLogicalExpr := Id.run do
  -- Predicates that only occur below quantifiers have no entry yet.
  let entry := model.model[(⟨pred.pattern⟩ : Sym.ExprPtr)]?.getD {}
  let mut zeroCount := 0
  let mut oneCount := 0
  for (_, (output, _)) in entry.map do
    if output.bv.toNat == 0 then
      zeroCount := zeroCount + 1
    else if output.bv.toNat == 1 then
      oneCount := oneCount + 1

  let defaultValue := if zeroCount ≤ oneCount then true else false
  let mut completedPred := .const false
  for ⟨input, ⟨output, _⟩⟩ in entry.map do
    if (output.bv.toNat == 1) == defaultValue then continue
    completedPred := .or completedPred (mkInputsCheck proj pred.args input)
  completedPred := if defaultValue == true then .not completedPred else completedPred
  return completedPred

/--
Given a `model` and a `func`tion application, as well as potential `proj`ections on the
`func`'s arguments, we compute a predicate that specifies the application to be equal to a total
function consistent with the current model.
-/
def funCompletion (model : FunModel) (func : EprTemplate.FunApp) (proj : Array (Option Projection))
    (default : BVExpr.PackedBitVec) : BVLogicalExpr := Id.run do
  -- Functions that only occur below quantifiers have no entry yet.
  let entry := model.model[(⟨func.pattern⟩ : Sym.ExprPtr)]?.getD {}
  let mut counts : Std.HashMap BVExpr.PackedBitVec Nat := {}
  for (_, (output, _)) in entry.map do
    counts := counts.alter output (some <| ·.getD 0 + 1)
  let (elseValue, _) := counts.fold (init := (default, 0)) fun (best, bestCount) value count =>
    if count > bestCount then (value, count) else (best, bestCount)
  let mut completion := mkEqConst func.atom elseValue
  for (inputs, (output, _)) in entry.map do
    if output == elseValue then continue
    completion := .ite (mkInputsCheck proj func.args inputs) (mkEqConst func.atom output) completion
  return completion

end FunModel

/--
The model dependent information about the elements of a sort that have been introduced into the
problem.
-/
structure RoundSortInfo where
  /--
  The values of the elements, without duplicates.
  -/
  values : Array BVExpr.PackedBitVec
  /--
  For each value the `BitVec` encoding of the first element that has it.
  -/
  inv : Std.HashMap BVExpr.PackedBitVec Expr
  deriving Inhabited

/--
The values of `terms` under `eval` without duplicates, together with the first term for each value.
-/
def invertTerms (terms : Array Expr) (eval : Expr → BVExpr.PackedBitVec) :
    Array BVExpr.PackedBitVec × Std.HashMap BVExpr.PackedBitVec Expr := Id.run do
  let mut values := #[]
  let mut inv := {}
  for term in terms do
    let value := eval term
    unless inv.contains value do
      values := values.push value
      inv := inv.insert value term
  return (values, inv)

/--
The model dependent information about a class of the instantiation set analysis that is not
unrestricted.
-/
structure RoundInstSetInfo where
  /--
  The values of the terms in the instantiation set, without duplicates.
  -/
  values : Array BVExpr.PackedBitVec
  /--
  For each value the `BitVec` encoding of the first term in the instantiation set that has it.
  -/
  inv : Std.HashMap BVExpr.PackedBitVec Expr
  /--
  The else value of the projection, if the class is used for projections.
  -/
  else? : Option BVExpr.PackedBitVec := none

/--
The projection of argument `idx` of the EPR predicate or function `f` in the round described by
`round`, if any.
-/
def Projection.of? (instSets : EPR.InstSets) (round : Std.HashMap Nat RoundInstSetInfo)
    (f : Expr) (idx : Nat) : Option Projection := do
  let root ← instSets.posRoot[(f, idx)]?
  let cls ← round[root]?
  return { values := cls.values, elseValue := ← cls.else? }

structure EprCtx where
  /--
  The model we are currently validating.
  -/
  cex : CegarM.CounterExample
  /--
  The model dependent information about the classes of the instantiation sets.
  -/
  round : Std.HashMap Nat RoundInstSetInfo
  /--
  The model dependent information about the introduced elements of each sort.
  -/
  sorts : Std.HashMap EPR.SortId RoundSortInfo
  /--
  For each instantiation constant the restriction of its value to the values of the introduced
  elements of its sort, shared between all quantifiers that use the constant.
  -/
  instConstRestrictions : Std.HashMap Expr BVLogicalExpr

structure EprState where
  /--
  Here we record quantifiers and the `BitVec` encodings of the introduced elements we want to
  instantiate them with.
  -/
  instances : Array (EPR.BvQuantifiedFact × Array Expr) := #[]

abbrev EprM := SubsolverT <| ReaderT EprCtx StateRefT EprState CegarM

def mkInstConsts (hyp : EPR.BvQuantifiedFact) : CegarM (Array Expr) := do
  let mut consts := Array.emptyWithCapacity hyp.boundSorts.size
  let eprProblem := (← getThe BVDecide.State).theoryState.eprState.problem
  for h : varIdx in 0...hyp.boundSorts.size do
    let sort := hyp.boundSorts[varIdx]
    let sortInfo := eprProblem.sortInfo[sort]!
    /-
    This construction means we share instConsts across multiple quantifiers, e.g. in
    ```
    h1 : ∀ (x y : BitVec w), InImage x → InImage y → body x y
    h2 : ∀ (x : BitVec w), InImage x → body x
    ```
    Both `x` will be represented by the same `instConst`. This allows us to share at least the sort
    domain restriction on `x` and potentially parts of the body, should they overlap.
    -/
    let const ← Sym.share <|
      mkApp3 (mkConst ``EPR.BitVec.instConst) (toExpr sortInfo.width) (toExpr sort.idx) (toExpr varIdx)
    consts := consts.push const
  return consts

def mkAssumption (type : Expr) : Sym.SymM Normalize.Hyp := do
  let type ← Sym.shareCommon type
  return {
    name := .anonymous
    type
    value := ← mkSorry type true
    source := .epr
  }

namespace EprTemplate

def reifyArgs (args : Array Expr) (mask : Array Bool) :
    LemmaM (Option (Array ((w : Nat) × BVExpr w))) := do
  let mut reified := #[]
  for arg in args, m in mask do
    unless m do continue
    let some arg ← ReifiedBVExpr.of arg | return none
    reified := reified.push ⟨arg.width, arg.bvExpr⟩
  return some reified

/--
Collect the `Bool` UF atoms registered while reifying the template. Their patterns are the keys of
the same predicates in the `FunModel` of the main problem.
-/
def collectPredAtoms : ReifyM (Std.HashMap Nat EprTemplate.PredAtom) := do
  let funState := (← get).theoryState.funState
  let mut predAtoms := {}
  for funAtom in funState.atoms, mask in funState.masks, pattern in funState.patterns do
    unless funAtom.isBoolAtom do continue
    let some atomNumber ← ReifyM.getAtomNumber (← funAtom.atomExpr) | continue
    let (some args, lemmas) ← LemmaM.run (reifyArgs funAtom.funExpr.getAppArgs mask) | continue
    unless lemmas.isEmpty do continue
    predAtoms := predAtoms.insert atomNumber { pred? := (EPR.toBvPredApp? funAtom.funExpr).map (·.1), pattern, args }
  return predAtoms

/--
Collect the applications of EPR functions in the reified `body`. Their patterns are the keys of the
same functions in the `FunModel` of the main problem.
-/
def collectFunApps (funInfo : Std.HashMap Expr EPR.FunInfo) (body : Expr) :
    ReifyM (Array EprTemplate.FunApp) := do
  let visit : StateRefT (Std.HashSet Expr) ReifyM Unit :=
    body.forEachWhere (EPR.toBvFunApp? · |>.isSome) fun e => modify (·.insert e)
  let (_, occurring) ← visit.run {}
  if occurring.isEmpty then return #[]
  let funState := (← get).theoryState.funState
  let mut funApps := #[]
  for funAtom in funState.atoms, mask in funState.masks, pattern in funState.patterns do
    let expr := funAtom.funExpr
    unless occurring.contains expr do continue
    let some (f, _) := EPR.toBvFunApp? expr | continue
    let some info := funInfo[f]? | throwError m!"Unknown EPR function {f}, this is a bug."
    -- Lemmas should've already been collected in the reified body
    let (reified?, _) ← LemmaM.run do
      let some atom ← ReifiedBVExpr.of expr | return none
      let some args ← reifyArgs expr.getAppArgs mask | return none
      return some ((⟨atom.width, atom.bvExpr⟩ : (w : Nat) × BVExpr w), args)
    let some (atom, args) := reified? | throwError m!"Failed to reify EPR function application {expr}"
    funApps := funApps.push { expr, fn := f, atom, pattern, args, sort := info.resultSort }
  return funApps

/--
Instantiate each quantified fact with `instConsts` and reify the bounds of the `instConsts` together
with its negated body.
-/
def build : CegarM EprTemplate :=
  withTraceNode `Meta.Tactic.bv.epr (fun _ => return m!"Reifying quantified facts") do
  let ctx ← CegarM.getTacticContext
  let goal := (← read).goal
  let eprProblem := (← getThe BVDecide.State).theoryState.eprState.problem
  SubsolverT.run ctx goal (trackFunAtoms := true) do
    let mut quants := Array.emptyWithCapacity eprProblem.quantifiedFacts.size
    for fact in eprProblem.quantifiedFacts do
      let instConsts ← mkInstConsts fact
      let body := fact.instantiateBody instConsts
      let guards := fact.boundSorts.zipWith (bs := instConsts) fun sort instConst =>
        eprProblem.sortInfo[sort]!.mkGuard instConst
      let negatedBody := negate body
      let hyps ← (guards.push negatedBody).mapM (mkAssumption ·)
      let exprs ← SubsolverT.reifyNormalized hyps
      let instConstAtoms ← SubsolverT.liftReifyM do
        let (atoms, _) ← LemmaM.run do
          instConsts.mapM fun instConst => do
            let some reified ← ReifiedBVExpr.of instConst
              | throwError m!"Failed to reify MBQI constant {instConst}"
            return (⟨reified.width, reified.bvExpr⟩ : (w : Nat) × BVExpr w)
        return atoms
      let funApps ← SubsolverT.liftReifyM <| collectFunApps eprProblem.funInfo negatedBody
      quants := quants.push { fact, instConsts, instConstAtoms, exprs, funApps }
    let predAtoms ← SubsolverT.liftReifyM collectPredAtoms
    return { reifyState := ← SubsolverT.getReifyState, quants, predAtoms }
where
  negate (body : Expr) : Expr := Id.run do
    match_expr (meta := false) body with
    | False => mkConst ``True
    | True => mkConst ``false
    | _ =>
      let some (ty@(.const ``Bool []), lhs, rhs@(.const ``Bool.true [])) := body.eq? | unreachable!
      mkApp3 (mkConst ``Eq [1]) ty (mkApp (mkConst ``Bool.not) lhs) rhs

structure Substitution where
  /--
  The EPR problem we are working on.
  -/
  template : EprTemplate
  /--
  The BitVec model we want to substitute in.
  -/
  cex : CegarM.CounterExample
  /--
  The UF model we want to substitute in.
  -/
  funModel : FunModel
  /--
  The projection of argument `idx` of the EPR predicate or function `f` as `proj f idx`.
  -/
  proj : Expr → Nat → Option Projection

def atomExpr? (template : EprTemplate) (idx : Nat) : Option Expr := do
  -- `build` fills this cache through `SubsolverT.getReifyState`.
  let (_, expr, _) ← (← template.reifyState.atomsAssignmentMapCache)[idx]?
  return expr

instance : AtomSubstitution Substitution where
  bvAtom subst w idx := do
    let value ← subst.cex.exprCex[← subst.template.atomExpr? idx]?
    if h : value.w = w then some (.const (h ▸ value.bv)) else none
  boolAtom s idx := do
    let atom ← s.template.predAtoms[idx]?
    let expr ← s.template.atomExpr? idx
    /-
    We only bother computing the completion if this particular model doesn't have a concrete value
    for this predicate application already.
    -/
    guard <| !s.cex.exprCex.contains expr
    let projs := atom.args.mapIdx fun idx _ => atom.pred?.bind (s.proj · idx)
    return s.funModel.predCompletion atom projs

end EprTemplate

/--
We pre-process and reify all quantifiers once, then substitute the models in on the reified
expression level during MBQI checks.
-/
def getEprTemplate : CegarM EprTemplate := do
  if let some template := (← CegarM.getTheoryState).eprState.template then
    return template
  let template ← EprTemplate.build
  CegarM.modifyTheoryState fun s => { s with eprState.template := some template }
  return template

def getIntroduced : CegarM (Std.HashMap EPR.SortId EPR.IntroducedElements) :=
  return (← CegarM.getTheoryState).eprState.introduced

def getInstSets : CegarM EPR.InstSets := do
  unless (← CegarM.getTacticContext).config.eprProjections do return {}
  if let some instSets := (← CegarM.getTheoryState).eprState.instSets then
    return instSets
  initializeInstSets
where
  initializeInstSets : CegarM EPR.InstSets := do
    let problem := (← getThe BVDecide.State).theoryState.eprState.problem
    let introduced ← getIntroduced
    let mut instSets ← EPR.InstSets.build problem introduced
    for hyp in (← readThe BVDecide.Context).hypotheses do
      instSets ← instSets.addGround introduced hyp.type
    instSets.traceAnalysis (EPR.displayIntroduced introduced)
    CegarM.modifyTheoryState fun s => { s with eprState.instSets := some instSets }
    return instSets

def takeInstSets : CegarM EPR.InstSets := do
  let sets ← getInstSets
  CegarM.modifyTheoryState fun s => { s with eprState.instSets := none }
  return sets

def setInstSets (instSets : EPR.InstSets) : CegarM Unit := do
  CegarM.modifyTheoryState fun s => { s with eprState.instSets := some instSets }

def addGroundToInstSets (e : Expr) : CegarM Unit := do
  unless (← CegarM.getTacticContext).config.eprProjections do return
  let instSets ← takeInstSets
  let instSets ← instSets.addGround (← getIntroduced) e
  setInstSets instSets

namespace EprM

def run (template : EprTemplate) (ctx : EprCtx) (x : EprM α) : CegarM (α × EprState) := do
  let tacticCtx ← CegarM.getTacticContext
  let goal := (← read).goal
  let x := SubsolverT.run tacticCtx goal x (reifyState := template.reifyState)
  StateRefT'.run (ReaderT.run x ctx) {}

def recordInstance (hyp : EPR.BvQuantifiedFact) (args : Array Expr) : EprM Unit := do
  modifyThe EprState fun s => { s with instances := s.instances.push (hyp, args) }

/--
Record an instance of `hyp` with the values that `quantCex` assigns to `instConsts`. Whenever the
value is in `invs` for a variable we use the associated term of the instantiation set, otherwise the
first introduced element of the sort that has the value.
-/
def recordCounterInst (hyp : EPR.BvQuantifiedFact) (quantCex : CegarM.CounterExample)
    (instConsts : Array Expr) (invs : Array (Option (Std.HashMap BVExpr.PackedBitVec Expr))) :
    EprM Unit := do
  let sorts := (← read).sorts
  let introduced ← getIntroduced
  let mut assignment := #[]
  for instConst in instConsts, sort in hyp.boundSorts, inv? in invs do
    let instConstVal := quantCex.exprCex[instConst]!
    if let some term := inv?.bind (·[instConstVal]?) then
      assignment := assignment.push term
    else if let some term := sorts[sort]!.inv[instConstVal]? then
      assignment := assignment.push term
    else
      throwError m!"Failed to recover sort value for {instConstVal.bv}, this is a bug."
  let display := assignment.zipWith (bs := hyp.boundSorts) fun term sort =>
    EPR.displayIntroduced introduced sort term
  withTraceNode `Meta.Tactic.bv.epr (fun _ => return m!"New instance with: {display}") do
    recordInstance hyp assignment

/--
`atom == v₁ || ... || atom == vₙ`.
-/
def mkRestriction (atom : (w : Nat) × BVExpr w) (values : Array BVExpr.PackedBitVec) :
    BVLogicalExpr :=
  values[1...*].foldl (init := mkEqConst atom values[0]!) fun disj value =>
    .or disj (mkEqConst atom value)

/--
Check whether the model violates `quant` at index `quantIdx`, given the reified expressions of
`quant` with the model substituted in.
-/
def checkQuant (quantIdx : Nat) (quant : EprTemplate.Quant) (exprs : Array BVLogicalExpr) :
    EprM Unit := do
  let hyp := quant.fact
  let instConsts := quant.instConsts
  withTraceNode `Meta.Tactic.bv.epr (fun _ => return m!"MBQI check for {hyp.hyp.type}") do
  let { round, instConstRestrictions, .. } ← read
  let instSets ← getInstSets
  -- If a round configuration does not contain an entry we assume the variable to be unrestricted
  -- Without `eprProjections` there are no classes.
  let classes := match instSets.varRoots[quantIdx]? with
    | some roots => roots.map (round[·]?)
    | none => hyp.boundSorts.map fun _ => none
  withTraceNode `Meta.Tactic.bv.epr (fun _ => return m!"Running consistency check") do
    -- Restricting the inst consts to values that the sort has in this round
    SubsolverT.pushReified <| instConsts.map (instConstRestrictions[·]!)
    -- The quantifier itself. Note that we push the bounds of the inst consts by the size of their
    -- sort as we measured they slightly improve performance when being present in addition to the
    -- instConstRestrictions.
    SubsolverT.pushReified exprs
    let res ← SubsolverT.check
    match res with
    | .ok .. =>
      trace[Meta.Tactic.bv.epr] m!"Quantifier is consistent"
    | .error quantCex =>
      trace[Meta.Tactic.bv.epr] m!"Detected quantifier violation"
      /-
      We will now try to restrict the counterexample to the instantiation sets which will help guide
      the search closer towards already existing ground hypotheses.
      -/
      let invs := classes.map (·.map (·.inv))
      -- No need to perform a restricted check if the violation happens to be in the inst sets.
      if inInstSets instConsts classes quantCex then
        recordCounterInst hyp quantCex instConsts invs
      else
        let mut instSetRestrictions := #[]
        for atom in quant.instConstAtoms, cls? in classes do
          let some cls := cls? | continue
          instSetRestrictions := instSetRestrictions.push <| mkRestriction atom cls.values
        SubsolverT.pushReified instSetRestrictions
        let restrictedRes ← SubsolverT.check
        SubsolverT.pop
        match restrictedRes with
        | .ok .. =>
          -- If the restricted check did not manage to find a refined instance, return the
          -- unrestricted one.
          trace[Meta.Tactic.bv.epr] m!"No violation within the instantiation sets"
          recordCounterInst hyp quantCex instConsts invs
        | .error restrictedCex =>
          -- If the restricted check manage to find a refined instance, return that instance.
          recordCounterInst hyp restrictedCex instConsts invs
    SubsolverT.pop
where
  inInstSets (instConsts : Array Expr) (classes : Array (Option RoundInstSetInfo))
      (quantCex : CegarM.CounterExample) : Bool := Id.run do
    for instConst in instConsts, cls? in classes do
      let some cls := cls? | continue
      if !cls.inv.contains quantCex.exprCex[instConst]! then return false
    return true

end EprM

def checkModel (template : EprTemplate) : EprM Unit := do
  let funModel := (← getThe CegarM.State).theoryState.funState.currentModel
  let { round, cex, sorts, .. } ← read
  let subst : EprTemplate.Substitution :=
    { template, cex, funModel, proj := Projection.of? (← getInstSets) round }
  let quantExprs := template.quants.map fun quant => Id.run do
    let mut exprs := quant.exprs
    for app in quant.funApps do
      -- Applications that have a concrete value in this particular model are substituted directly.
      if cex.exprCex.contains app.expr then continue
      /-
      Unlike predicates we do not substitute in the completed functions directly. This is necessary
      as the reified BitVec language does not support mutual recursion between the Bool and BitVec
      fragment of the language. Thus, we instead push a constraint that fully specifies each
      application.
      -/
      let projs := app.args.mapIdx fun idx _ => subst.proj app.fn idx
      exprs := exprs.push <| funModel.funCompletion app projs sorts[app.sort]!.values[0]!
    return exprs
  let exprs := BVLogicalExpr.substituteAll subst quantExprs.flatten
  let mut offset := 0
  for h : idx in 0...template.quants.size do
    let quant := template.quants[idx]
    let next := offset + quantExprs[idx]!.size
    EprM.checkQuant idx quant exprs[offset...next].toArray
    offset := next

/--
Compute the model dependent information about the instantiation sets. Like Z3 an empty
instantiation set is treated as if it contained the default element of its sort.
-/
def mkRoundInstSets (instSets : EPR.InstSets) (cex : CegarM.CounterExample)
    (introduced : Std.HashMap EPR.SortId EPR.IntroducedElements)
    (sorts : Std.HashMap EPR.SortId RoundSortInfo) : Std.HashMap Nat RoundInstSetInfo := Id.run do
  let eval (e : Expr) : BVExpr.PackedBitVec := cex.exprCex[e]!
  let mut round := {}
  for (root, cls) in instSets.classes do
    if cls.full then continue
    let terms := if cls.terms.isEmpty then #[introduced[cls.sort]!.elems[0]!.bv] else cls.terms
    let (values, inv) := invertTerms terms eval
    -- If the instantiation set covers the whole sort, projections and restrictions are the identity.
    let covers := sorts[cls.sort]!.values.all inv.contains
    if covers then continue
    round := round.insert root { values, inv }
  /-
  We now attempt to find an else value for each predicate position that has a variable occuring in
  it. This must respect:
  1. The else value MUST be one of the values assigned to a member of the equivalence class of that
     position.
  2. The else value SHOULD not take the same value as one of the values for the ground terms
     recorded in the exception set.
  3. The else value SHOULD not take the same value as one of the else values of the classes recorded
     in the avoid set. As this imposes an implicit dependency graph onto the else values, we try
     to make this computation more deterministic by iterating in a somewhat predictable order.
  If the optional criteria cannot be met, we just choose the value of the first member of the
  equivalence class.
  -/
  let projRoots := Std.HashSet.ofArray instSets.posRoot.valuesArray |>.toArray.qsort (· < ·)
  for root in projRoots do
    let some roundCls := round[root]? | continue
    let cls := instSets.classes[root]!
    let mut avoid : Std.HashSet BVExpr.PackedBitVec := {}
    for exception in cls.exceptions do
      let value := eval exception
      avoid := avoid.insert value
    for other in cls.avoid do
      if let some otherRoundCls := round[other]? then
        if let some value := otherRoundCls.else? then
          avoid := avoid.insert value
    let elseValue := roundCls.values.find? (!avoid.contains ·) |>.getD roundCls.values[0]!
    round := round.insert root { roundCls with else? := some elseValue }
  return round

/--
Compute the model dependent information about the introduced elements of each sort.
-/
def mkRoundSorts (cex : CegarM.CounterExample)
    (introduced : Std.HashMap EPR.SortId EPR.IntroducedElements) :
    Std.HashMap EPR.SortId RoundSortInfo :=
  introduced.map fun _ elems =>
    let (values, inv) := invertTerms (elems.elems.map (·.bv)) (cex.exprCex[·]!)
    { values, inv }

/--
Restrict every instantiation constant of `template` to the values of the introduced elements of its
sort.
-/
def mkInstConstRestrictions (template : EprTemplate) (sorts : Std.HashMap EPR.SortId RoundSortInfo) :
    Std.HashMap Expr BVLogicalExpr := Id.run do
  let mut restrictions := {}
  for quant in template.quants do
    for instConst in quant.instConsts, atom in quant.instConstAtoms,
        sort in quant.fact.boundSorts do
      unless restrictions.contains instConst do
        restrictions := restrictions.insert instConst (EprM.mkRestriction atom sorts[sort]!.values)
  return restrictions

/--
Instantiate `hyp` with the introduced elements `args` of the sorts.
-/
def instantiate (hyp : EPR.BvQuantifiedFact) (args : Array EPR.IntroducedElement) :
    CegarM Normalize.Hyp := do
  let bvs := args.map (·.bv)
  let proofs := args.map (·.imageProof)
  return {
    name := hyp.hyp.name ++ `inst
    type := ← Sym.shareCommon <| hyp.instantiateBody bvs
    value := mkAppN hyp.hyp.value (bvs ++ proofs)
    source := hyp.hyp.source
  }

/--
Introduce the elements that the instance of `hyp` with `args` introduces into the problem, unless
they have been introduced before. Returns the bounds of the new elements by the size of their sort.
-/
def introduceElements (hyp : EPR.BvQuantifiedFact) (args : Array EPR.IntroducedElement) :
    CegarM (Array Normalize.Hyp) := do
  if hyp.introductionTemplates.isEmpty then return #[]
  let problem := (← getThe BVDecide.State).theoryState.eprState.problem
  let mut bounds := #[]
  for template in hyp.introductionTemplates do
    let elem ← template.instantiate args
    if EPR.isIntroduced (← getIntroduced) template.sort elem.bv then continue
    trace[Meta.Tactic.bv.epr] m!"New element: {elem.display}"
    CegarM.modifyTheoryState fun s =>
      { s with eprState.introduced := s.eprState.introduced.modify template.sort (·.insert elem) }
    let sortInfo := problem.sortInfo[template.sort]!
    bounds := bounds.push {
      name := .anonymous
      type := ← Sym.shareCommon <| sortInfo.mkGuard elem.bv
      value := sortInfo.mkGuardProof elem.bv elem.imageProof
      source := .epr
    }
  return bounds

public def checkEpr (cex : CegarM.CounterExample) : CegarM Bool :=
  withTraceNode `Meta.Tactic.bv (fun _ => return m!"EPR MBQI") do
  let config := (← CegarM.getTacticContext).config
  unless config.epr do return false
  if !config.uf then throwError m!"bv_decide's EPR support also requires enabling its UF support."
  let introduced ← getIntroduced
  let instSets ← getInstSets
  if config.eprProjections then
    instSets.traceSets (EPR.displayIntroduced introduced)
  let sorts := mkRoundSorts cex introduced
  let round := mkRoundInstSets instSets cex introduced sorts
  let template ← getEprTemplate
  let instConstRestrictions := mkInstConstRestrictions template sorts
  let (_, s) ← EprM.run template { cex, round, sorts, instConstRestrictions } do
    checkModel template
  let pushHyp (hyp : Normalize.Hyp) : CegarM Unit :=
    CegarM.pushNewHyp {
      hyp
      tacticProof := throwError m!"Squeezing EPR proofs has not been implemented yet."
      grindProof := throwError m!"Squeezing EPR proofs has not been implemented yet."
      isNormalized := true
    }
  for (hyp, args) in s.instances do
    let args ← args.zipWithM (bs := hyp.boundSorts) fun arg sort => do
      let some elem := (← getIntroduced)[sort]!.get? arg
        | throwError m!"Failed to find the introduced element {arg}, this is a bug."
      return elem
    (← introduceElements hyp args).forM pushHyp
    let inst ← instantiate hyp args
    trace[Meta.Tactic.bv.epr] m!"Instance: {inst}"
    addGroundToInstSets inst.type
    pushHyp inst
  return !s.instances.isEmpty

end Cegar

end Lean.Meta.Tactic.BVDecide
