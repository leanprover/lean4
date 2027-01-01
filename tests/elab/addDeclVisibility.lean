module

import Lean

/-!
Check the private, exported and kernel views of fully elaborated declarations,
including nested async declarations and recovery after a kernel error.
-/

open Lean

private def checkViews (async : Bool) : CoreM Unit := do
  withOptions (Elab.async.set · async) do
    let name := if async then `asyncDecl else `syncDecl
    let defn := Declaration.defnDecl {
      name, type := mkConst ``Nat, value := mkRawNatLit 42, levelParams := [],
      hints := .abbrev, safety := .safe }
    withoutExporting <| addDecl defn
    let thmName := name ++ `thm
    addDecl <| .thmDecl {
      name := thmName, type := mkConst ``True, value := mkConst ``True.intro, levelParams := [] }
    let exposedName := name ++ `exposed
    addDecl (.thmDecl {
      name := exposedName, type := mkConst ``True, value := mkConst ``True.intro, levelParams := [] })
      (forceExpose := true)
    let hiddenName := mkPrivateName (← getEnv) (name ++ `hidden)
    addDecl <| .axiomDecl {
      name := hiddenName, type := mkConst ``Nat, levelParams := [], isUnsafe := false }
    let env := (← getEnv).setExporting false
    let pub := env.setExporting true
    unless env.contains hiddenName && !pub.contains hiddenName do
      throwError "wrong visibility for {hiddenName}"
    for (n, kind, exportedKind) in [(name, ConstantKind.defn, ConstantKind.axiom),
        (thmName, .thm, .axiom), (exposedName, .thm, .thm)] do
      let some decl := env.findAsync? n | throwError "missing {n}"
      let some exported := pub.findAsync? n | throwError "missing export of {n}"
      unless decl.kind == kind && exported.kind == exportedKind do
        throwError "wrong visibility for {n}"
      unless decl.toConstantVal == exported.toConstantVal do throwError "wrong signature for {n}"
      let some checked := env.toKernelEnv.find? n | throwError "missing kernel declaration {n}"
      unless ConstantKind.ofConstantInfo checked == kind do throwError "wrong kernel kind for {n}"

run_meta do
  checkViews false
  checkViews true

/- A longer prefix on the main branch must not hide a nested declaration on an async branch. -/
run_meta do
  let add (n : Name) := addDecl <| .axiomDecl {
    name := n, type := mkConst ``Nat, levelParams := [], isUnsafe := false }
  let branch ← (← getEnv).addConstAsync `outer .axiom
  setEnv branch.asyncEnv
  add `outer
  add `outer.inner.child.nested
  branch.commitCheckEnv (← getEnv)
  setEnv branch.mainEnv
  add `outer.inner
  add `outer.inner.child
  unless (← getEnv).contains `outer.inner.child.nested do throwError "lost nested declaration"

private def checkRejection (async : Bool) : CoreM Unit := withoutModifyingEnv do
  withOptions (Elab.async.set · async) do
    let rejected ← try
      addDecl <| .defnDecl {
        name := `badDecl, type := mkConst ``Nat, value := mkConst ``Bool.true, levelParams := [],
        hints := .abbrev, safety := .safe }
      let tasks ← Core.getAndEmptySnapshotTasks
      pure <| async && tasks.any fun t => t.get.getAll.any (·.diagnostics.msgLog.hasErrors)
    catch _ => pure (!async)
    unless rejected do throwError "kernel accepted an ill-typed declaration"
    let some (.axiomInfo _) := (← getEnv).toKernelEnv.find? `badDecl
      | throwError "missing fallback axiom"

run_meta do
  checkRejection false
  checkRejection true
