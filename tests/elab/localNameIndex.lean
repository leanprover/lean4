module

public import Lean

/-!
Compare indexed local name resolution with a full scan across tactic goals, changes to
older declarations, and transitions between the tree and tail of the local context.
Check which binding wins when several locals shadow each other and a global name.
-/

public meta section
open Lean Elab Meta Tactic Command

private def checkNames (names : List Name) : TermElabM Unit := do
  for n in names do
    let expected ← resolveLocalName n
    let actual ← Lean.Elab.Term.resolveLocalNameCached n
    unless actual == expected do
      throwError "different resolutions for {n} in a context of size {(← getLCtx).numIndices}"

elab "checkGoalNames" : tactic => do
  let check := withMainContext do
    checkNames [`a, `h, `h.succ, `h', `h'.succ, `x, `Nat]
  let mut g ← getMainGoal
  let a ← getFVarId (mkIdent `a)
  let h ← getFVarId (mkIdent `h)
  for _ in [:64] do
    let (_, next) ← g.note `x (mkNatLit 0)
    g := next
  let [left, right] ← g.constructor | throwError "expected two goals"
  setGoals [left, right]
  check
  let renamed ← left.rename h `h'
  setGoals [renamed, right]
  -- Save the renamed goal while the index still describes the original one.
  let saved ← Tactic.saveState
  check
  let (shadow, next) ← renamed.note `h' (mkNatLit 1)
  setGoals [next, right]
  check
  let cleared ← (← next.clear shadow).clear a
  setGoals [cleared, right]
  check
  setGoals [right, cleared]
  check
  saved.restore
  check

set_option linter.unusedVariables false in
example (a h : Nat) : True ∧ True := by
  checkGoalNames
  all_goals exact trivial

/-! The two indexed `Nat` binders occupy different leaves. A third can shadow both from
the tail. Check the elaborated terms directly, including the projection through a local. -/
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let succ := mkConst ``Nat.succ
  let check (ctx : LocalContext) (expected expectedSucc : Expr) : TermElabM Unit :=
    withLCtx' ctx do
      for (name, want) in [(`Nat, expected), (`Nat.succ, expectedSucc)] do
        -- References to auxiliary declarations carry recursive application metadata.
        let actual := (← Elab.Term.elabTerm (mkIdent name) none).consumeMData
        unless actual == want do
          throwError "expected {name} to elaborate to {repr want}, got {repr actual}"
  let older ← mkFreshFVarId
  let newer ← mkFreshFVarId
  let last ← mkFreshFVarId
  let mut ctx := LocalContext.empty
  for id in [older, newer] do
    ctx := ctx.mkLocalDecl id `Nat nat
    for _ in [:31] do
      ctx := ctx.mkLocalDecl (← mkFreshFVarId) `pad nat
  let localNat (c : LocalContext) (id : FVarId) := check c (mkFVar id) (mkApp succ (mkFVar id))
  localNat ctx newer
  let extended := ctx.mkLocalDecl last `Nat nat
  localNat extended last
  localNat (extended.erase last) newer
  localNat (ctx.mkLocalDecl last (addMacroScope `Test `Nat 42) nat) newer
  -- Reindexing the older leaf last must preserve declaration order.
  localNat (ctx.setUserName older `other) newer
  localNat ctx newer
  localNat (ctx.setUserName newer `other) older
  localNat ctx newer
  localNat (ctx.erase newer) older
  check ((ctx.erase newer).erase older) nat succ
  -- An auxiliary declaration shadows both locals but loses to the longer global name.
  check (ctx.mkAuxDecl last `Nat nat `Example.Nat) (mkFVar last) succ
  -- Move the second leaf back into the tail, then refill it with the auxiliary declaration.
  let popped := ctx.pop
  localNat popped newer
  let regrown := popped.mkAuxDecl last `Nat nat `Example.Nat
  check regrown (mkFVar last) succ
  let top ← mkFreshFVarId
  localNat (regrown.mkLocalDecl top `Nat nat) top
  localNat ctx newer

run_cmd liftTermElabM do
  let ty := mkConst ``Nat
  let scopedName := addMacroScope `Test `a 42
  let mut ctx := LocalContext.empty
  ctx := ctx.mkLocalDecl (← mkFreshFVarId) `inner ty
  ctx := ctx.mkAuxDecl (← mkFreshFVarId) `inner ty `Example.inner
  ctx := ctx.mkAuxDecl (← mkFreshFVarId) `outer ty `Example.outer
  ctx := ctx.mkLocalDecl (← mkFreshFVarId) `outer ty
  ctx := ctx.mkLocalDecl (← mkFreshFVarId) scopedName ty
  ctx := ctx.mkLocalDecl (← mkFreshFVarId) `outer.x ty
  let h ← mkFreshFVarId
  ctx := ctx.mkLocalDecl h `outer ty
  for _ in [:64] do
    ctx := ctx.mkLocalDecl (← mkFreshFVarId) `pad ty
  for c in [ctx, ctx.erase h, ctx.setUserName h `inner, ctx, ctx.setKind h .auxDecl] do
    withLCtx' c do
      checkNames [`inner, `inner.succ, `Example.inner, `outer, `outer.x, `outer.x.succ,
        `outer.succ, `a, scopedName, `Nat]

run_cmd liftTermElabM do
  let mut ctx := LocalContext.empty
  let mut snapshots := #[]
  for i in [:1057] do
    ctx := ctx.mkLocalDecl (← mkFreshFVarId) (.mkSimple s!"x{i}") (mkConst ``Nat)
    if ctx.numIndices ∈ [31, 32, 33, 1024, 1055, 1056, 1057] then
      snapshots := snapshots.push ctx
  for c in snapshots ++ snapshots.reverse do
    withLCtx' c do
      checkNames [`x0, `x31, `x32, `x1023, `x1055, `x1056, `Nat]
