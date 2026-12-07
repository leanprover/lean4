/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Meta.Tactic.BVDecide.Normalize.Basic
public import Lean.Meta.Tactic.BVDecide.EPR.BitVec
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.SynthInstance
import Lean.Meta.Tactic.BVDecide.EPR.SortInference
import Lean.Meta.Tactic.BVDecide.EPR.Stratification

/-!
This module implements the EPR detection pass which encodes a many-sorted EPR problem in the hypotheses into
`BitVec`.
-/

namespace Lean.Meta.Tactic.BVDecide.EPR

open Normalize

/--
Information about a candidate for an EPR sort.
-/
structure SortCandidate where
  /--
  The Lean level type of the sort.
  -/
  type : Expr
  /--
  The universe level of `type`
  -/
  level : Level
  /--
  The potential elements of the aspiring sort.
  -/
  elements : Array Expr := #[]
  deriving Inhabited

public structure DetectResult where
  problem : EprProblem
  /--
  The hyps that are not part of `problem`.
  -/
  remainingHyps : Array Hyp

structure DetectState where
  /--
  Information about current sort candidates.
  -/
  sorts : Std.HashMap SortId SortCandidate := {}
  /--
  Map from types to their respective sort.
  -/
  sortIds : Std.HashMap Sym.ExprPtr SortId := {}
  /--
  Name generator for sorts.
  -/
  nextSortId : Nat := 0
  /--
  Map from sort elements (fvars from the local context) to their respective sort.
  -/
  elements : Std.HashMap Sym.ExprPtr SortId := {}
  /--
  Information about current predicate candidates.
  -/
  preds : Std.HashMap Sym.ExprPtr PredInfo := {}
  /--
  Information about current function candidates.
  -/
  funs : Std.HashMap Sym.ExprPtr FunInfo := {}
  /--
  Sort elements mentioned by the facts that are part of the problem.
  -/
  usedElements : Std.HashSet Sym.ExprPtr := {}
  /--
  Functions mentioned by the facts that are part of the problem.
  -/
  usedFuns : Std.HashSet Sym.ExprPtr := {}
  groundFacts : Array Hyp := #[]
  quantifiedFacts : Array QuantifiedFact := #[]
  /--
  The hyps that are not part of the problem.
  -/
  remainingHyps : Array Hyp := #[]

abbrev DetectM := StateRefT DetectState Sym.SymM

namespace DetectM

@[inline]
def run (x : DetectM α) : Sym.SymM α :=
  StateRefT'.run' x {}

@[inline]
def getSort? (type : Expr) : DetectM (Option SortId) :=
  let ptr : Sym.ExprPtr := ⟨type⟩
  return (← get).sortIds[ptr]?

def registerSort (type : Expr) (level : Level) : DetectM Unit := do
  let type ← Sym.share type
  modify fun s =>
    let id := ⟨s.nextSortId⟩
    { s with
      sorts := s.sorts.insert id { type, level }
      sortIds := s.sortIds.insert ⟨type⟩ id
      nextSortId := s.nextSortId + 1
    }

def registerElement (elem : Expr) (sort : SortId) : DetectM Unit := do
  modify fun s =>
    { s with
      sorts := s.sorts.modify sort fun info => { info with elements := info.elements.push elem }
      elements := s.elements.insert ⟨elem⟩ sort
    }

def registerPred (pred : Expr) (argumentSorts : Array SortId) (encoding : PredEncoding) :
    DetectM Unit := do
  let pred ← Sym.share pred
  modify fun s => { s with preds := s.preds.insert ⟨pred⟩ { argumentSorts, encoding } }

def registerFun (f : Expr) (argumentSorts : Array SortId) (resultSort : SortId) : DetectM Unit := do
  let f ← Sym.share f
  modify fun s => { s with funs := s.funs.insert ⟨f⟩ { argumentSorts, resultSort } }

/--
The codomain of a predicate or function over EPR sorts.
-/
inductive Codomain where
  | pred (encoding : PredEncoding)
  | sort (sort : SortId)

/--
Check whether `type` is a non-dependent function of the shape `α₁ → ... → αₙ → β` with `n > 0`
where all `α` are EPR sorts and `β` is `Prop`, `Bool` or an EPR sort.
-/
def signature? (type : Expr) : DetectM (Option (Array SortId × Codomain)) :=
  go type #[]
where
  go (type : Expr) (acc : Array SortId) : DetectM (Option (Array SortId × Codomain)) := do
    match type with
    | .forallE _ dom body _ =>
      if body.hasLooseBVars then return none
      let some sort ← getSort? dom | return none
      go body (acc.push sort)
    | _ =>
      if acc.isEmpty then return none
      match type with
      | .sort .zero => return some (acc, .pred .prop)
      | .const ``Bool [] => return some (acc, .pred .bool)
      | _ => return (← getSort? type).map (acc, .sort ·)

/--
Try to identify potential candidates for EPR sorts, their elements and predicates.

We say a type `α` is a potential candidate if `α : Type u` for some level `u`.

We say a `p` is an EPR predicate if `p : α₁ → ... → αₙ → Prop` with `n > 0` where all `α` are
candidates, and an EPR function if `p : α₁ → ... → αₙ → β` where `β` is a candidate as well.
-/
def processLocalDecl (decl : LocalDecl) : DetectM Unit := do
  if decl.isImplementationDetail || decl.isLet then return
  let type ← Sym.instantiateMVarsS decl.type
  if let .sort (.succ u) := type then
    registerSort (← Sym.share decl.toExpr) u
  else if let some sort ← getSort? type then
    registerElement (← Sym.share decl.toExpr) sort
  else if let some (argumentSorts, codomain) ← signature? type then
    match codomain with
    | .pred encoding => registerPred (← Sym.share decl.toExpr) argumentSorts encoding
    | .sort resultSort => registerFun (← Sym.share decl.toExpr) argumentSorts resultSort

structure ScanContext where
  /--
  If we have an hypothesis with leading quantifiers, these are the sorts of the quantifiers.
  -/
  boundSorts : Array SortId

structure ScanState where
  /--
  Whether the analyzed fact mentions an element, predicate or function of a sort.
  -/
  mentionsSort : Bool := false
  /--
  The sort elements mentioned by the analyzed fact.
  -/
  usedElements : Std.HashSet Sym.ExprPtr := {}
  /--
  The functions mentioned by the analyzed fact.
  -/
  usedFuns : Std.HashSet Sym.ExprPtr := {}
  /--
  Cache for `checkProp`.
  -/
  cache : Std.HashSet (Sym.ExprPtr × Nat) := {}

abbrev ScanM := ReaderT ScanContext StateRefT ScanState DetectM

namespace ScanM

@[inline]
def markMentionsSort : ScanM Unit :=
  modify fun s => { s with mentionsSort := true }

partial def checkTerm (e : Expr) (depth : Nat) : ScanM (Option SortId) := do
  match e with
  | .bvar idx =>
    if idx < depth then return none
    let boundSorts := (← read).boundSorts
    let idx := idx - depth
    return boundSorts[boundSorts.size - 1 - idx]?
  | _ =>
    let ptr : Sym.ExprPtr := ⟨e⟩
    if let some sort := (← getThe DetectState).elements[ptr]? then
      markMentionsSort
      modify fun s => { s with usedElements := s.usedElements.insert ptr }
      return some sort
    e.withApp fun f args => do
      let fPtr : Sym.ExprPtr := ⟨f⟩
      let some info := (← getThe DetectState).funs[fPtr]? | return none
      if args.size != info.argumentSorts.size then return none
      for arg in args, sort in info.argumentSorts do
        let some argSort ← checkTerm arg depth | return none
        if argSort != sort then return none
      -- The encoding requires an element for every sort.
      if (← getThe DetectState).sorts[info.resultSort]!.elements.isEmpty then return none
      markMentionsSort
      modify fun s => { s with usedFuns := s.usedFuns.insert fPtr }
      return some info.resultSort

def checkEq (α lhs rhs : Expr) (depth : Nat) : ScanM Bool := do
  let some sort ← getSort? α | return false
  let some lhsSort ← checkTerm lhs depth | return false
  let some rhsSort ← checkTerm rhs depth | return false
  return lhsSort == sort && rhsSort == sort

def checkPredApp (e : Expr) (depth : Nat) : ScanM Bool := do
  e.withApp fun pred args => do
    let predPtr : Sym.ExprPtr := ⟨pred⟩
    let some info := (← getThe DetectState).preds[predPtr]? | return false
    if args.size != info.argumentSorts.size then return false
    for arg in args, sort in info.argumentSorts do
      let some argSort ← checkTerm arg depth | return false
      if argSort != sort then return false
    markMentionsSort
    return true

@[inline]
def withCheckCache (e : Expr) (depth : Nat) (k : Expr → Nat → ScanM Bool) : ScanM Bool := do
  if (← get).cache.contains (⟨e⟩, depth) then
    return true
  else
    let value ← k e depth
    if value then
      modify fun s => { s with cache := s.cache.insert (⟨e⟩, depth) }
      return true
    else
      return false

mutual

partial def checkBool (e : Expr) (depth : Nat) : ScanM Bool := do
  withCheckCache e depth go
where
  go (e : Expr) (depth : Nat) : ScanM Bool := do
    match_expr e with
    | Bool.true => return true
    | Bool.false => return true
    | Bool.not p => checkBool p depth
    | Bool.and p q => checkBool p depth <&&> checkBool q depth
    | Bool.or p q => checkBool p depth <&&> checkBool q depth
    | Bool.xor p q => checkBool p depth <&&> checkBool q depth
    | BEq.beq α _ lhs rhs =>
      if α.isConstOf ``Bool then
        checkBool lhs depth <&&> checkBool rhs depth
      else
        return false
    | decide p _ => checkProp p depth
    | cond _ c p q =>
      checkBool c depth <&&> checkBool p depth <&&> checkBool q depth
    | ite _ c _ p q =>
      checkProp c depth <&&> checkBool p depth <&&> checkBool q depth
    | _ => checkPredApp e depth <||> isBoolAtom e

  isBoolAtom (e : Expr) : ScanM Bool := do
    match e with
    | .fvar fvarId => return (← fvarId.getType).isConstOf ``Bool
    | _ => return false

/--
Check that `e` is approximately a quantifier free EPR expression. `depth` is the amount of `forallE`
we are under.
-/
partial def checkProp (e : Expr) (depth : Nat) : ScanM Bool := do
  withCheckCache e depth go
where
  go (e : Expr) (depth : Nat) : ScanM Bool := do
    match e with
    | .forallE _ dom body _ =>
      if body.hasLooseBVar 0 then return false
      checkProp dom depth <&&> checkProp body (depth + 1)
    | _ =>
      match_expr e with
      | True => return true
      | False => return true
      | Not p => checkProp p depth
      | And p q => checkProp p depth <&&> checkProp q depth
      | Or p q => checkProp p depth <&&> checkProp q depth
      | Iff p q => checkProp p depth <&&> checkProp q depth
      | Eq α lhs rhs =>
        if α.isProp then
          checkProp lhs depth <&&> checkProp rhs depth
        else if α.isConstOf ``Bool then
          checkBool lhs depth <&&> checkBool rhs depth
        else
          checkEq α lhs rhs depth
      | cond _ c p q =>
        checkBool c depth <&&> checkProp p depth <&&> checkProp q depth
      | ite _ c _ p q =>
        checkProp c depth <&&> checkProp p depth <&&> checkProp q depth
      | _ => checkPredApp e depth <||> isPropAtom e

  isPropAtom (e : Expr) : ScanM Bool := do
    match e with
    | .fvar fvarId => return (← fvarId.getType).isProp
    | _ => return false
end

end ScanM

/--
Check whether `hyp` is a, potentially universally quantified, EPR hypothesis.
-/
def checkFact? (hyp : Hyp) : DetectM (Option (Array SortId)) := do
  let (boundSorts, body) ← stripQuantifiers hyp.type #[]
  let sorts := (← get).sorts
  if boundSorts.any (sorts[·]!.elements.isEmpty) then
    trace[Meta.Tactic.bv.epr] m!"Discarding fact as it mentions empty sorts: {hyp.type}"
    return none
  let (ok, { mentionsSort, usedElements, usedFuns, .. }) ←
    ScanM.checkProp body 0 |>.run { boundSorts } |>.run {}
  if !ok || (boundSorts.isEmpty && !mentionsSort) then
    return none
  else
    modify fun s => { s with
      usedElements := s.usedElements.union usedElements
      usedFuns := s.usedFuns.union usedFuns
    }
    return some boundSorts
where
  stripQuantifiers (type : Expr) (acc : Array SortId) : DetectM (Array SortId × Expr) := do
    let .forallE _ dom body _ := type | return (acc, type)
    let some sort ← getSort? dom | return (acc, type)
    stripQuantifiers body (acc.push sort)

def processHyp (hyp : Hyp) : DetectM Unit := do
  match ← checkFact? hyp with
  | none => modify fun s => { s with remainingHyps := s.remainingHyps.push hyp }
  | some #[] => modify fun s => { s with groundFacts := s.groundFacts.push hyp }
  | some boundSorts =>
    modify fun s => { s with quantifiedFacts := s.quantifiedFacts.push { hyp, boundSorts } }

/--
Infers an element from a `Nonempty` instance for each sort that does not have any elements yet.
-/
def ensureHasElement : DetectM Unit := do
  for (sort, info) in (← get).sorts do
    unless info.elements.isEmpty do continue
    let u := .succ info.level
    let query ← Sym.share (mkApp (mkConst ``Nonempty [u]) info.type)
    if let some inst ← Sym.synthInstance? query then
      let elem ← Sym.share <| mkApp2 (mkConst ``Classical.ofNonempty [u]) info.type inst
      registerElement elem sort

def pruneUnusedElements : DetectM Unit := do
  let { sorts, usedElements, .. } ← get
  for (sort, info) in sorts do
    let used := info.elements.filter (usedElements.contains ⟨·⟩)
    let elements := if used.isEmpty then info.elements.extract 0 1 else used
    modify fun s => { s with sorts := s.sorts.insert sort { info with elements } }

def assemble : DetectM DetectResult := do
  let s ← get
  let mut problem : EprProblem := { groundFacts := s.groundFacts, quantifiedFacts := s.quantifiedFacts }
  for (sort, info) in s.sorts do
    if info.elements.isEmpty then continue
    problem := { problem with
      sortInfo := problem.sortInfo.insert sort {
        type := info.type
        level := info.level
        elements := info.elements
      }
      sortMap := info.elements.foldl (init := problem.sortMap) (·.insert · sort) }
  for (pred, info) in s.preds do
    if info.argumentSorts.all problem.sortInfo.contains then
      problem := { problem with predInfo := problem.predInfo.insert pred.expr info }
  for (f, info) in s.funs do
    if s.usedFuns.contains f then
      problem := { problem with funInfo := problem.funInfo.insert f.expr info }
  return { problem, remainingHyps := s.remainingHyps }

end DetectM

public def detectEprProblem (hyps : Array Hyp) : Sym.SymM DetectResult := do
  DetectM.run do
    (← getLCtx).forM DetectM.processLocalDecl
    DetectM.ensureHasElement
    hyps.forM DetectM.processHyp
    DetectM.pruneUnusedElements
    DetectM.assemble

def traceProblem (problem : EprProblem) : MetaM Unit := do
  withTraceNode `Meta.Tactic.bv.epr (fun _ => return m!"Detected EPR problem") do
    let sorts := problem.sortInfo.toArray.qsort (·.1.idx < ·.1.idx)
    for (sortId, info) in sorts do
      trace[Meta.Tactic.bv.epr] m!"sort {sortId.idx} : {info.type} with elements {info.elements}"
    let preds := problem.predInfo.toArray.qsort (·.1.lt ·.1)
    for (pred, info) in preds do
      let argumentSorts := info.argumentSorts.map fun s => (s.idx, problem.sortInfo[s]!.type)
      trace[Meta.Tactic.bv.epr] m!"predicate {pred} over {argumentSorts}"
    let funs := problem.funInfo.toArray.qsort (·.1.lt ·.1)
    for (f, info) in funs do
      let sort (s : SortId) := (s.idx, problem.sortInfo[s]!.type)
      trace[Meta.Tactic.bv.epr] m!"function {f} over {info.argumentSorts.map sort} to {sort info.resultSort}"
    for fact in problem.groundFacts do
      trace[Meta.Tactic.bv.epr] m!"ground fact: {fact.type}"
    for fact in problem.quantifiedFacts do
      trace[Meta.Tactic.bv.epr] m!"quantified fact {fact.boundSorts.map (·.idx)} : {fact.hyp.type}"

def detectAndEncode (g : MVarId) (hyps : Array Hyp) (symBreak : Elab.Tactic.BVDecide.EprSymBreak)
    (repairStratification : Bool) : Sym.SymM (Option (Array Hyp × EprBvProblem)) := g.withContext do
  let { problem, remainingHyps } ← detectEprProblem hyps
  if problem.groundFacts.isEmpty && problem.quantifiedFacts.isEmpty then return none
  let problem ← problem.inferSorts
  traceProblem problem
  /-
  It is crucial that we perform this check after sort inference. Sort inference may turn a cycle
  of the shape `f : α → β`, `g : β → α` into `f : α₁ → β` `g : β → α₂` and thus make the problem
  stratified.
  -/
  let (problem, dropped) ←
    if repairStratification then
      problem.stratify
    else
      if let .error e ← problem.checkStratified then
        throwError e
      pure (problem, #[])
  if problem.groundFacts.isEmpty && problem.quantifiedFacts.isEmpty then return none
  let bvProblem ← epr2BitVec problem g symBreak
  return some (remainingHyps ++ dropped, bvProblem)

public def eprDetectPass : Pass where
  name := `eprDetectPass
  run' := do
    let g ← PreProcessM.getTargetMVarId
    let cfg ← PreProcessM.getConfig
    let some (remainingHyps, bvProblem) ←
        detectAndEncode g (← PreProcessM.getHyps) cfg.eprSymBreak cfg.eprRepairStratification
      | return false
    modify fun s => { s with hypotheses := remainingHyps, eprBvProblem := bvProblem }
    PreProcessM.addHyps bvProblem.groundFacts
    return false

end Lean.Meta.Tactic.BVDecide.EPR
