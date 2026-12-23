/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Grind.Types
public import Lean.Meta.Sym.Arith.Types
import Init.Grind.Util
import Init.Grind.Injective
import Init.Grind.PP
import Lean.Meta.Tactic.Grind.Arith.CommRing.PP
import Lean.Meta.Tactic.Grind.Arith.Linear.PP
import Lean.Meta.Tactic.Grind.AC.PP
import Lean.Meta.Tactic.Grind.CastLike
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
public section

namespace Lean.Meta.Grind

/-- Helper function for pretty printing the state for debugging purposes. -/
def Goal.ppENodeRef (goal : Goal) (e : Expr) : MetaM MessageData := do
  let some n := goal.getENode? e | return "_"
  let type ← inferType e
  let u ← getLevel type
  let d := mkApp3 (mkConst ``Grind.node_def [u]) (toExpr n.idx) type e
  return m!"{d}"

@[inherit_doc Goal.ppENodeRef]
def ppENodeRef (e : Expr) : GoalM MessageData := do
  (← get).ppENodeRef e

/-- Helper function for pretty printing the state for debugging purposes. -/
private def Goal.ppENodeDeclValue (goal : Goal) (e : Expr) : MetaM MessageData := do
  if e.isApp && !(← isLitValue e) then
    e.withApp fun f args => do
      let r ← if f.isConst then
        pure m!"{f}"
      else
        goal.ppENodeRef f
      let mut r := r
      for arg in args do
        r := r ++ " " ++ (← goal.ppENodeRef arg)
      return r
  else
    ppExpr e

/-- Helper function for pretty printing the state for debugging purposes. -/
private def Goal.ppENodeDecl (goal : Goal) (e : Expr) : MetaM MessageData := do
  let mut r := m!"{← goal.ppENodeRef e} := {← goal.ppENodeDeclValue e}"
  let n ← goal.getENode e
  unless isSameExpr e n.root do
    r := r ++ m!" ↦ {← goal.ppENodeRef n.root}"
  if n.interpreted then
    r := r ++ ", [val]"
  if n.ctor then
    r := r ++ ", [ctor]"
  if grind.debug.get (← getOptions) then
    if let some target := goal.getTarget? e then
      r := r ++ m!" ↝ {← goal.ppENodeRef target}"
  return r

/-- Pretty print goal state for debugging purposes. -/
def Goal.ppState (goal : Goal) : MetaM MessageData := do
  let mut r := m!"Goal:"
  for e in goal.exprs do
    let node ← goal.getENode e
    r := r ++ "\n" ++ (← goal.ppENodeDecl node.self)
  let eqcs := goal.getEqcs (sort := true)
  for eqc in eqcs do
    if eqc.length > 1 then
      r := r ++ "\n" ++ "{" ++ (MessageData.joinSep (← eqc.mapM goal.ppENodeRef) ", ") ++  "}"
  return r

def ppGoals (goals : List Goal) : MetaM MessageData := do
  let mut r := m!""
  for goal in goals do
    let m ← goal.ppState
    r := r ++ Format.line ++ m
  return r

private abbrev M := ReaderT Goal (StateT (Array MessageData) MetaM)

private def pushMsg (m : MessageData) : M Unit :=
  modify fun s => s.push m

def ppExprArray (cls : Name) (header : String) (es : Array Expr) (clsElem : Name := Name.mkSimple "_") (collapsed : Bool := true) : MessageData :=
  let es := es.map (toTraceElem · clsElem)
  .trace { cls, collapsed } header es

section EqcFilter
/-!
Functions for deciding whether an expression is a support application or not
when displaying equivalence classes.
This is hard-coded for now. We will probably make it extensible in the future.
-/
private def isGadget (declName : Name) : Bool :=
  declName == ``Grind.nestedDecidable || declName == ``Grind.leftInv

private def isBuiltin (declName : Name) : Bool :=
  declName == ``ite || declName == ``dite || declName == ``cast

/-- Result for helper function `isArithOfCastLike` -/
private inductive Result where
  | num | cast | no
  deriving Inhabited

@[macro_inline] private def Result.and : Result → Result → Result
  | .no,   _ | _, .no   => .no
  | .cast, _ | _, .cast => .cast
  | .num, .num => .num

/--
Returns `true` if `e` is an expression constructed using numerals,
`grind` cast-like operations, and arithmetic terms. Moreover, the
expression contains at least one cast-like application.
This kind of term is constructed by `grind` satellite solvers.
-/
private partial def isArithOfCastLike (e : Expr) : Bool :=
  go e matches .cast
where
  go (e : Expr) : Result :=
    match_expr e with
    | HAdd.hAdd _ _ _ _ a b => go a |>.and (go b)
    | HSub.hSub _ _ _ _ a b => go a |>.and (go b)
    | HMul.hMul _ _ _ _ a b => go a |>.and (go b)
    | HDiv.hDiv _ _ _ _ a b => go a |>.and (go b)
    | HMod.hMod _ _ _ _ a b => go a |>.and (go b)
    | HPow.hPow _ _ _ _ a _ => go a
    | Neg.neg _ _ a         => go a
    | OfNat.ofNat _ _ _     => .num
    | _ => if isCastLikeApp e then .cast else .no

/--
Returns `true` if `e` is a support-like application.
Recall that equivalence classes that contain only support applications are displayed in the "others" category.
-/
def isSupportApp (e : Expr) : MetaM Bool := do
  if isArithOfCastLike e then return true
  let .const declName _ := e.getAppFn | return false
  -- Check whether `e` is the projection of a constructor
  if let some info ← getProjectionFnInfo? declName then
    if e.getAppNumArgs == info.numParams + 1 then
      if (← isConstructorApp e.appArg!) then
        return true
  return isCastLikeDeclName declName || isGadget declName || isBuiltin declName || isMatcherCore (← getEnv) declName

end EqcFilter

def ppEqc (eqc : List Expr) (children : Array MessageData := #[]) : MessageData :=
  .trace { cls := `eqc } (.group ("{" ++ (MessageData.joinSep (eqc.map toMessageData) ("," ++ Format.line)) ++  "}")) children

private def ppEqcs (collapsedProps := true) : M Unit := do
   let mut trueEqc?  : Option MessageData := none
   let mut falseEqc? : Option MessageData := none
   let mut regularEqcs : Array MessageData := #[]
   let mut otherEqcs : Array MessageData := #[]
   let goal ← read
   for eqc in goal.getEqcs (sort := true) do
     if Option.isSome <| eqc.find? (·.isTrue) then
       let eqc := eqc.filter fun e => !e.isTrue
       unless eqc.isEmpty do
         trueEqc? := ppExprArray `eqc  "True propositions" eqc.toArray `prop (collapsed := collapsedProps)
     else if Option.isSome <| eqc.find? (·.isFalse) then
       let eqc := eqc.filter fun e => !e.isFalse
       unless eqc.isEmpty do
         falseEqc? := ppExprArray `eqc "False propositions" eqc.toArray `prop (collapsed := collapsedProps)
     else if let e :: _ :: _ := eqc then
       -- We may want to add a flag to pretty print equivalence classes of nested proofs
       unless (← isProof e) do
         let mainEqc ← eqc.filterM fun e => return !(← isSupportApp e)
         if mainEqc.length <= 1 then
           otherEqcs := otherEqcs.push <| ppEqc eqc
         else
           let supportEqc ← eqc.filterM fun e => isSupportApp e
           if supportEqc.isEmpty then
             regularEqcs := regularEqcs.push <| ppEqc mainEqc
           else
             regularEqcs := regularEqcs.push <| ppEqc mainEqc #[ppEqc supportEqc]

   unless otherEqcs.isEmpty do
     regularEqcs := regularEqcs.push <| .trace { cls := `eqc } "others" otherEqcs
   if let some trueEqc := trueEqc? then pushMsg trueEqc
   if let some falseEqc := falseEqc? then pushMsg falseEqc
   unless regularEqcs.isEmpty do
     pushMsg <| .trace { cls := `eqc } "Equivalence classes" regularEqcs

private def ppEMatchTheorem (thm : EMatchTheorem) (anchor? : Option String := none) : MetaM MessageData := do
  let origin := if let some anchor := anchor? then m!"#{anchor} {thm.origin.pp}" else thm.origin.pp
  let m := m!"{origin}: {thm.patterns.map ppPattern}"
  return .trace { cls := `thm } m #[]

/--
Formats E-matching theorems and their patterns as a trace tree.
If `anchors[i]` is `some a`, the `i`-th theorem is labelled with the anchor `#a`.
-/
def ppEMatchTheorems (thms : Array EMatchTheorem) (collapsed := true)
    (anchors : Array (Option String) := #[]) : MetaM MessageData := do
  let msgs ← thms.mapIdxM fun i thm => ppEMatchTheorem thm anchors[i]?.join
  return .trace { cls := `ematch, collapsed } "E-matching patterns" msgs

private def ppActiveTheoremPatterns : M Unit := do
  let goal ← read
  let thms := goal.ematch.thms.toArray ++ goal.ematch.newThms.toArray
  unless thms.isEmpty do
    pushMsg (← ppEMatchTheorems thms)

def Arith.Cutsat.pp? (goal : Goal) : MetaM (Option MessageData) := do
  let s ← Arith.Cutsat.cutsatExt.getStateCore goal
  let nodes := s.varMap
  if nodes.isEmpty then return none
  -- The assignment is partial (and does not satisfy the constraints) if the search
  -- was interrupted because the `liaSteps` threshold was reached.
  if s.assignment.size < s.vars.size then return none
  let model ← Arith.Cutsat.mkModel goal
  if model.isEmpty then return none
  let mut ms := #[]
  for (e, val) in model do
    ms := ms.push <| .trace { cls := `assign } m!"{Arith.quoteIfArithTerm e} := {val}" #[]
  return some <| .trace { cls := `cutsat } "Assignment satisfying linear constraints" ms

private def ppCutsat : M Unit := do
  let some msg ← Arith.Cutsat.pp? (← read) | return ()
  pushMsg msg

private def ppCommRing (rings : Array Sym.Arith.CommRing) : M Unit := do
  let some msg ← Arith.CommRing.pp? (← read) rings | return ()
  pushMsg msg

private def ppLinarith : M Unit := do
  let some msg ← Arith.Linear.pp? (← read) | return ()
  pushMsg msg

private def ppAC : M Unit := do
  let some msg ← AC.pp? (← read) | return ()
  pushMsg msg

/-- A `Grind.Config` threshold that a goal has reached. -/
structure ThresholdReached where
  /-- Name of the `Grind.Config` field. -/
  name  : String
  value : Nat
  /-- What the threshold bounds, e.g., `"number of case-splits"`. -/
  descr : String

def ThresholdReached.toConfigItem (t : ThresholdReached) : MessageData :=
  m!"`({t.name} := {t.value})`"

/--
Returns the thresholds in `c` that `goal` has reached. `numBranches` is the number of branches
created by case-splits in the run, see `Grind.State.numBranches`.
-/
def getThresholdsReached (goal : Goal) (c : Grind.Config) (numBranches : Nat) : IO (Array ThresholdReached) := do
  let maxGen := goal.exprs.foldl (init := 0) fun g e =>
    if let some n := goal.getENode? e then
      Nat.max g n.generation
    else
      g
  let mut ts := #[]
  if goal.ematch.numInstances ≥ c.instances then
    ts := ts.push { name := "instances", value := c.instances, descr := "number of instances generated by E-matching" }
  if goal.numExtInstances ≥ c.extInstances then
    ts := ts.push { name := "extInstances", value := c.extInstances, descr := "number of extensionality theorem instances" }
  if goal.ematch.num ≥ c.ematch then
    ts := ts.push { name := "ematch", value := c.ematch, descr := "number of E-matching rounds" }
  if numBranches ≥ c.branches then
    ts := ts.push { name := "branches", value := c.branches, descr := "number of branches created by case-splits" }
  if maxGen ≥ c.gen then
    ts := ts.push { name := "gen", value := c.gen, descr := "term generation" }
  if (← Arith.CommRing.ringStepsReached goal c) then
    ts := ts.push { name := "ringSteps", value := c.ringSteps, descr := "number of ring steps" }
  if (← Arith.Cutsat.cutsatExt.getStateCore goal).steps ≥ c.liaSteps then
    ts := ts.push { name := "liaSteps", value := c.liaSteps, descr := "number of steps performed by the `lia` solver" }
  return ts

private def ppThresholds (c : Grind.Config) (numBranches : Nat) : M Unit := do
  let ts ← getThresholdsReached (← read) c numBranches
  unless ts.isEmpty do
    let msgs := ts.map fun t =>
      .trace { cls := `limit } m!"maximum {t.descr} has been reached, threshold: {t.toConfigItem}" #[]
    pushMsg <| .trace { cls := `limits } "Thresholds reached" msgs

private def ppCasesTrace : M Unit := do
  let goal ← read
  unless goal.split.trace.isEmpty do
    let mut msgs := #[]
    for { expr, i , num, source } in goal.split.trace.reverse do
      msgs := msgs.push <| .trace { cls := `cases } m!"[{i+1}/{num}]: {expr}" #[
        .trace { cls := `cases } m!"source: {source.toMessageData}" #[]
      ]
    pushMsg <| .trace { cls := `cases } "Case analyses" msgs

/--
`rings` are the `Sym.Arith` ring records of the run (see `Result.rings`). The goal itself
stores only the ring solver state. Similarly, `numBranches` is the number of branches created by
case-splits in the run (see `Result.numBranches`).
-/
def goalDiagToMessageData (goal : Goal) (config : Grind.Config) (rings : Array Sym.Arith.CommRing) (numBranches : Nat)
    (header := "Goal diagnostics") (collapsedMain := true) : MetaM MessageData := do
  let (_, m) ← go goal |>.run #[]
  let gm := MessageData.trace { cls := `grind, collapsed := false } header m
  return gm
where
  go : M Unit := do
    pushMsg <| ppExprArray `facts "Asserted facts" goal.facts.toArray `prop (collapsed := collapsedMain)
    unless goal.relevance.skipped.isEmpty do
      let skipped := goal.relevance.skipped.reverse.toArray.map (·.prop)
      pushMsg <| ppExprArray `skipped "Irrelevant facts skipped, use `-filterFacts` to process them" skipped `prop
    ppEqcs (collapsedProps := collapsedMain)
    ppCasesTrace
    ppActiveTheoremPatterns
    ppCutsat
    ppLinarith
    ppCommRing rings
    ppAC
    ppThresholds config numBranches

def goalToMessageData (goal : Goal) (config : Grind.Config) (rings : Array Sym.Arith.CommRing) (numBranches : Nat) : MetaM MessageData := goal.withContext do
  if config.verbose then
    let gm ← goalDiagToMessageData goal config rings numBranches
    let r := m!"{.ofGoal goal.mvarId}\n{gm}"
    addMessageContextFull r
  else
    return .ofGoal goal.mvarId

end Lean.Meta.Grind
