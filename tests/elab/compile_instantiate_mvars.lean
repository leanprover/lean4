module
public import Lean.MetavarContext
meta import Lean.Meta.Basic
meta import Lean.Compiler.LCNF.EmitUtil
meta import Lean.Compiler.LCNF.EmitC

/-! Instantiation can return the updated context directly without creating temporary state references. -/

open Lean Meta Compiler LCNF

set_option compiler.postponeCompile false

public def substWithContext (mctx : MetavarContext) (e : Expr) :=
  instantiateMVarsCore mctx e

run_meta do
  let (ds, _) ← collectUsedDecls #[``substWithContext]
  let c ← emitCForDecls (← getMainModule) (ds.map (·.name))
  unless c.contains " = lean_instantiate_expr_mvars(" && !c.contains "lean_st_mk_ref(" do
    throwError "expected direct instantiation"

run_meta do
  let x ← mkFreshExprMVar (mkConst ``Nat)
  let y ← mkFreshExprMVar (mkConst ``Nat)
  x.mvarId!.assign y
  let before ← getMCtx
  y.mvarId!.assign (mkNatLit 7)
  let after ← getMCtx
  for (ctx, expected) in [(before, y), (after, mkNatLit 7), (before, y)] do
    let (v, updated) := substWithContext ctx x
    unless v == expected && (substWithContext updated x).1 == expected do
      throwError "incorrect instantiation after a context update"
    let (v', finalCtx) := (instantiateMVars x : StateM MetavarContext Expr).run ctx
    unless v' == v && finalCtx.eAssignment.find? x.mvarId! == updated.eAssignment.find? x.mvarId! do
      throwError "context changes lost"
