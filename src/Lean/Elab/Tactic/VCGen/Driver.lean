/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Elab.Tactic.Meta
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Solve
public import Lean.Meta.Sym.Grind
import Lean.Elab.Do.Basic
import Lean.Elab.Tactic.RenameInaccessibles

open Lean Meta Elab Tactic Sym Sym.Internal Lean.Order
open Lean.Elab.Tactic.Do.SpecAttr

namespace Lean.Elab.Tactic.VCGen

/-!
Worklist driver for `vcgen`. Wraps `solve` with a queue of pending goals
and emits VCs (or invariant holes) for those `solve` cannot decompose further.
-/


/--
Elaborate the `invariants` alternative of the invariant hole `mv` with number `n`, if there is one,
and assign `mv`. In `| inv1 a b => e`, the names `a b` rename the inaccessible hypotheses of `mv`.
Reports elaboration errors and returns whether `mv` is assigned.
-/
public def elabInvariant (ctx : Context) (n : Nat) (mv : MVarId) : SymM Bool := do
  let some alt := ctx.invariantAlts[n]? | return false
  let (names, rhs) ← match alt with
    | `(Lean.Parser.Tactic.invariantDotAlt| · $rhs) => pure (#[], rhs)
    | `(Lean.Parser.Tactic.invariantCaseAlt| | $_tag $names* => $rhs) => pure (names, rhs)
    | _ => return false
  let elabRhs : TermElabM Expr := do
    let mv ← withRef alt[1] <| renameInaccessibles mv names
    mv.withContext <| Term.withSynthesize <| Term.elabTermEnsuringType rhs (← mv.getType)
  try
    -- The surrounding grind context forces reducible transparency, under which the type of `mv`
    -- is not unfolded enough to elaborate `rhs`.
    let val ← Meta.withDefault <| elabRhs.run' ctx.termCtx { levelNames := ctx.levelNames }
    mv.assign (← shareCommon (← unfoldReducible (← instantiateMVars val)))
    return true
  catch ex =>
    logException ex
    return false

/-- Pull invariant subgoals out of `subgoals`: register each in `State.invariants` (1-based stable
index) and elaborate its `invariants` alternative. Returns the remaining non-invariant subgoals for
`work` to enqueue, and the alternatives of the invariant subgoals, each as a node of its header and
its right-hand side. Elaborating here ensures dependent VCs see `?inv` assigned by the time they
reach `emitVC`. -/
def handleInvariantSubgoals (subgoals : List MVarId) :
    VCGenM (Array MVarId × Array (Syntax × MVarId)) := do
  let env ← getEnv
  let mut others : Array MVarId := #[]
  let mut alts : Array (Syntax × MVarId) := #[]
  for sg in subgoals do
    if isSpecInvariantType env (← sg.getType) then
      let n := (← get).invariants.size + 1
      modify fun s => { s with invariants := s.invariants.push sg }
      if let some alt := (← read).invariantAlts[n]? then
        alts := alts.push
          (mkNullNode #[mkNullNode alt.getArgs.pop, alt[alt.getNumArgs - 1]], sg)
      unless ← elabInvariant (← read) n sg do
        sg.setKind .syntheticOpaque
    else
      others := others.push sg
  return (others, alts)

/-- Simplify the target of a verification condition with `Context.simpMethods`. -/
def simpVC (goal : MVarId) : VCGenM Sym.SimpGoalResult := goal.withContext do
  let some methods := (← read).simpMethods | return .noProgress
  let target ← goal.getType
  (← runSimp methods (Sym.Simp.simp target)).toSimpGoalResult goal

/-- The annotation of the note ref `ref` that the verification condition `goal` belongs to: the
first annotation after the first whose term occurs in the target of `goal`, and otherwise the first
annotation. -/
def notePart (ref : Nat) (goal : MVarId) : VCGenM Nat := do
  if ref == 0 then return 0
  let some noteRef := (← get).noteRefs[ref - 1]? | return 0
  if noteRef.parts.size ≤ 1 then return 0
  let target ← instantiateMVarsS (← goal.getType)
  for h : i in 1...noteRef.parts.size do
    let term ← instantiateMVarsS noteRef.parts[i].2
    if (target.find? (· == term)).isSome then return i
  return 0

/-- Record the range of the annotation `ref` (see `State.vcRefs`) on the target of the verification
condition `goal`, where `vcgen_report_unproved` reports `goal` when it stays unproved. -/
def markVCRange (goal : MVarId) (ref : Nat × Nat) : VCGenM MVarId := do
  if ref.1 == 0 then return goal
  let some noteRef := (← get).noteRefs[ref.1 - 1]? | return goal
  let some (stx, _) := noteRef.parts[ref.2]? | return goal
  let target ← Lean.Elab.Do.mkVCGenNote #[stx] (← goal.getType)
  goal.replaceTargetDefEqFast (← shareCommon target)

/--
Called when decomposing the goal further did not succeed; in this case we emit a VC for the goal.
`simp` rewrites the VC only when `reason` says that nothing is left to decompose, so a VC that
`until`, a missing spec or the step limit leaves behind keeps its program as written.
Invariant subgoals are handled separately by `handleInvariantSubgoals` directly inside `work`,
so they never reach this path.
-/
public def emitVC (goal : Grind.Goal) (reason : SolveResult.StopReason) (ref : Nat) :
    VCGenM Unit := do
  -- The annotation is chosen before `simp` rewrites the target, which can remove the term of the
  -- annotation.
  let ref := (ref, ← notePart ref goal.mvarId)
  let mut goal := { goal with mvarId := ← elimTopPre goal.mvarId }
  if reason matches .noEntailment .. | .noProgress .. then
    -- An invariant from an `invariants` alternative is assigned while the target is built, as in
    -- `?inv pref suff (a, b)`. Instantiating it lets `simp` reduce the body of the invariant.
    let target ← goal.mvarId.getType
    let target' ← instantiateMVarsS target
    unless isSameExpr target target' do
      goal := { goal with mvarId := ← goal.mvarId.replaceTargetDefEqFast target' }
    match ← simpVC goal.mvarId with
    | .closed => return
    | .goal mvarId => goal := { goal with mvarId }
    | .noProgress => pure ()
  goal ← processHypotheses goal
  if goal.inconsistent then return
  let some mvarId ← cleanupVC goal.mvarId | return
  let mvarId ← markVCRange mvarId ref
  mvarId.setKind .syntheticOpaque
  modify fun s => { s with vcs := s.vcs.push { goal with mvarId }, vcRefs := s.vcRefs.push ref }

structure WorkItem where
  goal : Grind.Goal
  scope : Scope
  /-- The note ref of the goal: `0`, or `i + 1` for `State.noteRefs[i]`. -/
  ref : Nat := 0
  /-- The note ref of the code after the program of the goal, set when the goal opened a note ref.
  The next spec application gives it to its subgoals of the post side. -/
  contRef? : Option Nat := none
  /-- The note ref of the second conjunct of the goal `pre ⊑ P ⊓ Q`, set by a spec such as that of
  `assert` whose precondition `P ⊓ Q` requires the assertion `P` and, by `Q`, the code after the
  program. The step that splits the conjunction gives it to the second subgoal. -/
  meetRef? : Option Nat := none

/-- Open a note ref that shows the verification conditions of `goal` at the annotations `parts`, and
return it. -/
def openNoteRef (parts : Array (Syntax × Expr)) (goal : MVarId) : VCGenM Nat := do
  let mctx ← getMCtx
  modify fun s => { s with noteRefs := s.noteRefs.push { parts, goal, mctx } }
  return (← get).noteRefs.size

/-- The arguments of the program `prog` without their `do` notes, each with the annotations of its
note, if it has one. A step that makes an argument the program of a subgoal, such as a spec
application or the split of an `if`, removes the note from it. -/
def notedArgs (prog : Expr) : MetaM (Array (Expr × Option (Array (Syntax × Expr)))) :=
  prog.getAppArgs.mapM fun arg => return (arg.consumeMData, ← noteParts? arg)

/-- The annotations `clauses` of a loop together with the `invariants` alternatives `alts` of its
holes. The invariant comes first and the measure last, as `NoteRef.parts` requires. -/
def mergeParts (alts : Array (Syntax × MVarId)) (clauses : Array (Syntax × Expr)) :
    MetaM (Array (Syntax × Expr)) := do
  let mut invs := #[]
  let mut variants := #[]
  for (alt, hole) in alts do
    if (← hole.getType).isAppOf ``Std.WP.Variant then
      variants := variants.push (alt, .mvar hole)
    else
      invs := invs.push (alt, .mvar hole)
  return invs ++ clauses ++ variants

/-- Whether the postcondition `post` states the `wp` of the code after a program, as in
`fun a => wp (k a) Q E`. -/
def isCodePost (post : Expr) : Bool := Id.run do
  let mut body := post.consumeMData
  while let .lam _ _ b _ := body do
    body := b.consumeMData
  if body.isAppOf ``binderNameHint then
    body := body.appArg!.consumeMData
  return (isWPApp? body).isSome

/-- Whether the target of `goal` has the form `pre ⊑ (P ⊓ Q) s₁ … sₙ`. -/
def isMeetGoal (goal : MVarId) : MetaM Bool := do
  let_expr PartialOrder.rel _ _ _ rhs := (← goal.getType) | return false
  return rhs.isAppOf ``Lean.Order.meet

/-- The program of the goal `∀ xs, pre ⊑ wp prog post eposts s₁ … sₙ`, where the binders `xs` are
the hypotheses of a branch. -/
def wpProg? (goal : MVarId) : MetaM (Option Expr) := do
  let mut target := (← goal.getType).consumeMData
  while let .forallE _ _ body _ := target do
    target := body.consumeMData
  let_expr PartialOrder.rel _ _ _ rhs := target | return none
  return (isWPApp? rhs).map (·.prog)

public def work (scope : Scope) (goal : Grind.Goal) : VCGenM Unit := do
  let mvarId ← preprocessMVar goal.mvarId
  let mut worklist : Array WorkItem := #[{ goal := { goal with mvarId }, scope }]
  while let some s := worklist.back? do
    worklist := worklist.pop
    if ← s.goal.mvarId.isAssigned then continue
    let goal ← processHypotheses { s.goal with mvarId := ← finalizeJoinPoint s.goal.mvarId }
    if goal.inconsistent then continue
    match ← solve s.scope goal.mvarId with
    | .stop reason =>
      emitVC goal reason s.ref
    | .goals scope subgoals note? spec? postSide =>
      -- Handle invariant subgoals eagerly here, so that VC subgoals popped
      -- from the worklist later see the invariant MVar already assigned.
      -- Non-invariant subgoals go to the worklist as usual and will eventually go through `emitVC`.
      let (subgoals, alts) ← handleInvariantSubgoals subgoals
      let mut ref := s.ref
      let mut contRef? := s.contRef?
      if let some parts := note? then
        contRef? := contRef? <|> some ref
        ref ← openNoteRef parts goal.mvarId
      let progs ← subgoals.mapM fun g => wpProg? g
      let mut args ← if let some prog ← wpProg? goal.mvarId then notedArgs prog else pure #[]
      if spec?.isSome then
        -- A spec can cover a noted argument together with the code after it, so that no subgoal has
        -- the argument as its program. The note then belongs to the subgoals of the spec.
        let covered? := args.findSome? fun (arg, parts?) =>
          if progs.contains (some arg) then none else parts?
        if let some parts := covered? then
          contRef? := contRef? <|> some ref
          ref ← openNoteRef (← mergeParts alts parts) goal.mvarId
        else unless alts.isEmpty do
          if contRef?.isSome then
            -- The program carries the note of `ref`.
            let parts ← mergeParts alts (((← get).noteRefs[ref - 1]?.map (·.parts)).getD #[])
            modify fun st => { st with
              noteRefs := st.noteRefs.modify (ref - 1) ({ · with parts }) }
          else
            contRef? := some ref
            ref ← openNoteRef (← mergeParts alts #[]) goal.mvarId
      let mut items : Array WorkItem := #[]
      for (mv, prog?) in subgoals.zip progs do
        let mut item : WorkItem :=
          { goal := { goal with mvarId := mv }, scope, ref, contRef?, meetRef? := s.meetRef? }
        if let some info := spec? then
          item := { item with contRef? := none, meetRef? := none }
          if let some contRef := contRef? then
            if postSide.contains mv then
              item := { item with ref := contRef }
            else if info.prog.isAppOf ``Pure.pure then
              -- A `return` owns the postcondition of its value, but not the code after its block.
              if isCodePost info.post then
                item := { item with ref := contRef }
              else
                item := { item with contRef? }
            else if ← pure postSide.isEmpty <&&> isMeetGoal mv then
              item := { item with meetRef? := contRef }
        if let some prog := prog? then
          if let some k := args.findIdx? (·.1 == prog) then
            if let some parts := args[k]!.2 then
              item := { item with
                ref := ← openNoteRef parts mv, contRef? := item.contRef? <|> some item.ref }
            args := args.eraseIdx! k
        items := items.push item
      if spec?.isNone then
        if let (some meetRef, #[fst, snd]) := (s.meetRef?, items) then
          items := #[{ fst with meetRef? := none }, { snd with ref := meetRef, meetRef? := none }]
      worklist := worklist ++ items.reverse

public structure Result where
  /-- All invariant goals emitted during VC generation, in emit order. The MVarId at
  index `i` carries tag `inv{i+1}`, so callers can treat the array index as the
  invariant number. The entries with an `invariants` alternative are assigned; the caller is
  responsible for filtering before discharging. -/
  invariants : Array MVarId
  /-- Unassigned VCs. Each shares the parent `Grind.Goal`'s state. -/
  vcs : Array Grind.Goal
  /-- The note ref and the annotation of each entry of `vcs`, at the same index (see
  `State.vcRefs`). -/
  vcRefs : Array (Nat × Nat) := #[]
  /-- The note refs that VC generation opened. -/
  noteRefs : Array NoteRef := #[]
  /-- Frame terms of `frames` alternatives whose program pattern matched no program. -/
  unmatchedFrames : Array Syntax := #[]

/--
Generate verification conditions for a goal of the form `pre ⊑ wp e post eposts s₁ ... sₙ` by repeatedly
decomposing `e` using registered `@[spec]` theorems.
Return the VCs and invariant goals.

`stepLimit?`, when `some n`, seeds the fuel counter to `n`; when `none`, fuel is unlimited.
-/
public partial def run (goal : Grind.Goal) (ctx : Context) (scope : Scope)
    (stepLimit? : Option Nat := none) (frameDB : FrameDB := {}) :
    Grind.GrindM Result := do
  let initState : State :=
    { fuel := match stepLimit? with | some n => .limited n | none => .unlimited, frameDB }
  -- VCGen temporarily violates the `SymM` folded-projections invariant: `reduceHead?`
  -- exposes kernel projections in intermediate terms and restores the invariant in its
  -- final result, so the `shareCommon` kernel-projection check is disabled.
  let ((), state) ← Sym.withoutFoldProjsCheck <| StateRefT'.run (ReaderT.run (work scope goal) ctx) initState
  _ ← state.invariants.mapIdxM fun idx mv => do
    mv.setTag (Name.mkSimple ("inv" ++ toString (idx + 1)))
  _ ← state.vcs.mapIdxM fun idx g => do
    g.mvarId.setTag (Name.mkSimple ("vc" ++ toString (idx + 1)) ++ (← g.mvarId.getTag).eraseMacroScopes)
  let (vcs, vcRefs) := Array.unzip <|
    ← (state.vcs.zip state.vcRefs).filterM fun (g, _) => not <$> g.mvarId.isAssigned
  let unmatchedFrames := state.frameDB.entries.filterMap fun e =>
    if e.retired then none else some e.frameStx
  return {
    invariants := state.invariants,
    vcs,
    vcRefs,
    noteRefs := state.noteRefs,
    unmatchedFrames }


end Lean.Elab.Tactic.VCGen
