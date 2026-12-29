module
import Lean

/-!
Compare the effects of the two info tree visitors on shared subtrees, holes, nested contexts,
pruned nodes and exceptions, including a child array that spans several leaves.
-/

open Lean Elab

private abbrev Event := Bool × Name × Nat × Name × Option Name × Nat × Nat
private abbrev VisitM := ExceptT Name (StateM (Array Event))

private def visit (tree : InfoTree) (ctx? : Option ContextInfo) (stop? : Option Name)
    (unit : Bool) : Option Name × Array Event :=
  let record (before : Bool) (ctx : ContextInfo) (i : Info) (cs : PersistentArray InfoTree) :
      VisitM Unit := do
    let id := i.stx.getId
    modify (·.push (before, id, cs.size, ctx.currNamespace, ctx.parentDecl?,
      ctx.autoImplicits.size, ctx.mctx.depth))
    if before && stop? == some id then throw id
  let pre := fun ctx i cs => do
    record true ctx i cs
    return i.stx.getId != `prune
  let post := record false
  let action : VisitM Unit := if unit then tree.visitM' pre post ctx? else
    discard <| tree.visitM pre (fun ctx i cs _ => post ctx i cs) ctx?
  let (result, events) := action.run.run #[]
  match result with
  | .ok _ => (none, events)
  | .error id => (some id, events)

private def node (id : Name) (cs : Array InfoTree := #[]) : InfoTree :=
  .node (.ofCommandInfo { elaborator := `test, stx := mkIdent id }) cs.toPArray'

run_meta do
  let cmd : CommandContextInfo := { env := ← getEnv, fileMap := ← getFileMap, ngen := {} }
  let shared := node `shared #[.hole ⟨`hole⟩, node `leaf]
  let tac : TacticInfo := { (default : TacticInfo) with stx := mkIdent `tac, mctxAfter := { depth := 42 } }
  let tree := node `root #[
    .context (.parentDeclCtx `foo) <| .context (.autoImplicitCtx #[mkConst ``Nat]) <|
      .node (.ofTacticInfo tac) #[shared, node `prune #[node `skipped]].toPArray',
    .context (.commandCtx { cmd with currNamespace := `inner }) shared,
    node `wide ((Array.range 99).map fun n => node (.num `child n)),
    shared]
  for stop? in [none, some `skipped, some `leaf, some (.num `child 67)] do
    for (t, ctx?) in [(.context (.commandCtx cmd) tree, none), (tree, some { cmd with })] do
      let expected := visit t ctx? stop? false
      let actual := visit t ctx? stop? true
      unless actual == expected do
        throwError "visitors disagree at {stop?}"
