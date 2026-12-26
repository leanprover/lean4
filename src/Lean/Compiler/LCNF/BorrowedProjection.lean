/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.Basic

/-!
Projections implemented as function calls can borrow their result when all possible parents
stay alive. Borrow inference, propagation and explicit reference counting must agree on these calls.
-/

namespace Lean.Compiler.LCNF

public structure BorrowedProjection where
  /-- The implementation that returns a borrowed reference. -/
  impl : Name
  /-- Argument positions that can keep the result alive. -/
  parents : Array Nat

-- A module need not import Lean.Expr. The helper is also unavailable while compiling the
-- original recursive function in Lean.Expr itself.
def exprProjection? (env : Environment) (impl : Name) (symbol : String) :
    Option BorrowedProjection :=
  if getExternNameFor env `c impl == some symbol then some ⟨impl, #[0]⟩ else none

public def getBorrowedProjection? (env : Environment) (f : Name) : Option BorrowedProjection :=
  match f with
  | ``Array.getInternal => some ⟨``Array.getInternalBorrowed, #[1]⟩
  -- After a panic, the fallback value can come from the Inhabited instance.
  | ``Array.get!Internal => some ⟨``Array.get!InternalBorrowed, #[1, 2]⟩
  | ``Array.uget => some ⟨``Array.ugetBorrowed, #[1]⟩
  | ``Lean.Expr.getAppFn =>
    exprProjection? env ``Lean.Expr.getAppFnBorrowed "lean_expr_get_app_fn_borrowed"
  | ``Lean.Expr.consumeMData =>
    exprProjection? env ``Lean.Expr.consumeMDataBorrowed "lean_expr_consume_mdata_borrowed"
  | _ => none

end Lean.Compiler.LCNF
