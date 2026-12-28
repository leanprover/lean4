module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Lean.Expr

/-! Check the two unbudgeted expression equality operations in emitted C. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def compareExpr (x y : Expr) : Bool × Bool := (x == y, x.equal y)

run_meta do
  let c ← emitCForDecls (← getMainModule) #[``compareExpr]
  unless c.contains "lean_expr_eqv_inline(" && c.contains "lean_expr_equal_inline(" do
    throwError "expression equality still calls the out-of-line comparison"
