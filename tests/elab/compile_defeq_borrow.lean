module
meta import all Lean.Meta.Basic
meta import all Lean.Meta.ExprDefEq
meta import Lean.Compiler.LCNF.PhaseExt

/-! Keep the exported equality check and its opaque caller in sync on context ownership. -/

open Lean Meta Compiler LCNF

run_meta do
  let some caller ← getImpureSignature? ``Lean.Meta.isExprDefEqCall | throwError "missing caller"
  let some callee ← getImpureSignature? ``Lean.Meta.isExprDefEqBorrowed | throwError "missing implementation"
  let params := caller.params.map (·.borrow)
  unless params == callee.params.map (·.borrow) && params == #[false, false, true, true, false, true, false] do
    throwError "inconsistent context convention {params}, {callee.params.map (·.borrow)}"
  let old ← getTransparency
  for i in [:512] do
    withTransparency .all do
      let x := mkNatLit i
      unless ← isExprDefEqAux (mkApp2 (mkConst ``id [1]) (mkConst ``Nat) x) x do
        throwError "failed conversion"
      if ← isExprDefEqAux x (mkNatLit (i+1)) then throwError "incorrect conversion"
  unless (← getTransparency) == old do throwError "changed context"
