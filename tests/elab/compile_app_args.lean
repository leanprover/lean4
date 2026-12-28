module
public import Lean.Expr
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check native collection of application arguments without changing the input expression. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public def collectArgs (e : @& Expr) := e.getAppArgs

run_meta do
  let xs := #[mkNatLit 7, mkConst `a, mkConst `a, mkNatLit 9]
  let e := mkAppN (mkConst `f) xs
  unless e.getAppArgs == xs && e.getAppNumArgs == xs.size do
    throwError "incorrect interpreter result"
  let (decls, _) ← collectUsedDecls #[``collectArgs]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_expr_collect_app_args(" do
    throwError "expected a single allocation for the argument array"
