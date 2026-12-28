module
public import Lean.Expr
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Test adjacent expression tag checks in native code. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def classify (e : @& Expr) : UInt8 :=
  if e.isMVar then 1 else if e.isFVar then 2 else if e.isApp then 3 else if e.isConst then 4 else 0

run_meta do
  let c := mkConst `f
  for x in [mkSort .zero, mkMVar ⟨`m⟩, mkFVar ⟨`x⟩, mkApp c c, c], n in [:5] do
    unless classify x == n.toUInt8 do throwError "incorrect expression tag"
  let (decls, _) ← collectUsedDecls #[``classify]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  if c.contains "l_Lean_Expr_is" then
    throwError "expected direct tag checks"
