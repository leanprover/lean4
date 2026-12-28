module
import Lean.Expr

/-! Check sharing of small bound variables, the table boundary and their cached metadata. -/

open Lean

@[noinline] def viaKernel (n : Nat) := mkBVarEx n
@[noinline] def direct (n : Nat) := mkBVar n

public unsafe def main : IO Unit := do
  for i in [0, 1, 2, 8, 16, 31, 62, 63, 64, 65, 255, 1024, 100000] do
    let v := viaKernel i
    let w := direct i
    unless v == .bvar i && w == v && v.data == (Expr.bvar i).data && w.data == v.data do
      throw <| IO.userError "bad bound variable"
    if i < 64 && !ptrEq v w then
      throw <| IO.userError "missing bound variable sharing"
    let f := mkFVar ⟨`x⟩
    unless (mkApp f v).abstract #[f] == mkApp (.bvar 0) v do
      throw <| IO.userError "abstraction changed the bound variable"
