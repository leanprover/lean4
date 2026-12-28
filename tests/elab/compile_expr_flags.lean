module
public import Lean.Expr
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Read expression flags and the hash at a call site without calling out to projection functions. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def predict (e : @& Expr) : UInt64 :=
  if e.hasMVar || e.hasLevelParam || e.hasFVar then 0 else e.hash

run_meta do
  let c := mkConst `f
  let u := mkSort (.param `u)
  let v := mkSort (.mvar ⟨`v⟩)
  unless predict c == c.hash && predict (mkApp c c) == (mkApp c c).hash do
    throwError "incorrect hash"
  for x in [u, v, mkFVar ⟨`x⟩, mkMVar ⟨`m⟩] do
    unless predict (mkApp c x) == 0 do throwError "lost flag"
  let (decls, _) ← collectUsedDecls #[``predict]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  if c.contains "l_Lean_Expr_has" || c.contains "l_Lean_Expr_Data_has" ||
      c.contains "l_Lean_Expr_hash(" || !c.contains "lean_expr_data(" then
    throwError "expected inline metadata access"
