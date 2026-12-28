module
meta import Lean.ReducibilityAttrs
meta import Lean.Compiler.LCNF.PhaseExt

/-! Borrow declaration names across repeated lookups, including changes to local attributes. -/

open Lean Compiler LCNF

@[irreducible] def f (n : Nat) := n + 1

run_meta do
  let some sig ← getImpureSignature? ``Lean.getReducibilityStatusCore | throwError "missing signature"
  unless sig.params.map (·.borrow) == #[true, true] do throwError "expected borrowed name"
  let env ← getEnv
  for _ in [:10] do
    unless getReducibilityStatusCore env ``f == .irreducible do throwError "missing attribute"
    unless getReducibilityStatusCore env ``Nat.add == .instanceReducible do throwError "bad imported lookup"

section
set_option allowUnsafeReducibility true
attribute [local reducible] f
run_meta do
  unless getReducibilityStatusCore (← getEnv) ``f == .reducible do throwError "missing local override"
end

run_meta do
  unless getReducibilityStatusCore (← getEnv) ``f == .irreducible do throwError "leaked local override"

section
set_option allowUnsafeReducibility true
attribute [local irreducible] Nat.add
run_meta do
  let env ← getEnv
  unless getReducibilityStatusCore env ``Nat.add == .irreducible do throwError "missing imported override"
  unless getReducibilityStatusCore env ``f == .irreducible do throwError "lost local declaration"
  unless getReducibilityStatusCore env ``Nat.mul == .instanceReducible do throwError "unrelated override"
end

run_meta do
  unless getReducibilityStatusCore (← getEnv) ``Nat.add == .instanceReducible do
    throwError "imported override escaped its scope"
