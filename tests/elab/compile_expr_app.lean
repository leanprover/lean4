module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Lean.Expr

/-! Check that only applications with metadata for the same fields can use the fused allocator. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public unsafe def buildApp (f a : Expr) : Expr :=
  unsafeCast <| Expr.app._impl (Expr.mkAppData f.data a.data) f a

public unsafe def swapped (f a : Expr) : Expr :=
  unsafeCast <| Expr.app._impl (Expr.mkAppData a.data f.data) f a

public unsafe def explicitData (f a : Expr) (d : Expr.Data) : Expr :=
  unsafeCast <| Expr.app._impl d f a

run_meta do
  for decl in [``buildApp, ``swapped, ``explicitData] do
    let (decls, _) ← collectUsedDecls #[decl]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    unless c.contains "lean_mk_expr_app(" == (decl == ``buildApp) do
      throwError "incorrect allocation for {decl}"
