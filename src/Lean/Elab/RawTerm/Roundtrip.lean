/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Basic
import Lean.Elab.RawTerm.Subst
import Lean.Elab.RawTerm.Parser
import Lean.Elab.RawTerm.Delab

/-!
Checking that printing a term as a raw term and parsing it back gives the same term, for tests
and debugging.
-/

namespace Lean.Elab.RawTerm
open Meta

/-- Find a smallest pair of differing subterms. -/
partial def findDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  let sub := match a, b with
    | .app f a, .app g b => (findDiff f g).orElse fun _ => findDiff a b
    | .lam _ t a _, .lam _ s b _ | .forallE _ t a _, .forallE _ s b _ =>
      (findDiff t s).orElse fun _ => findDiff a b
    | .letE _ t v a _, .letE _ s w b _ =>
      (findDiff t s).orElse fun _ => (findDiff v w).orElse fun _ => findDiff a b
    | .proj _ _ a, .proj _ _ b => findDiff a b
    | _, _ => none
  sub.orElse fun _ => some (a, b)

/-- A description of the top of `e`, without expanding its (possibly shared) subterms. -/
def describeNode : Expr → String
  | .lam n _ _ bi => s!"lam {n} {repr bi}"
  | .forallE n _ _ bi => s!"forall {n} {repr bi}"
  | .letE n _ _ _ nd => s!"let {n} nondep={nd}"
  | e@(.app ..) => s!"application of {sketch e.getAppFn} to {e.getAppNumArgs} arguments"
  | e => sketch e
where
  sketch : Expr → String
    | .const n _ => s!"constant {n}"
    | .bvar i => s!"#{i}"
    | .fvar x => s!"free variable {x.name}"
    | .mvar m => s!"metavariable {m.name}"
    | .lit (.natVal v) => s!"literal {v}"
    | .lit (.strVal v) => s!"literal {repr (v.take 50).toString}"
    | .lit (.byteArrayVal v) => s!"byte array literal of size {v.size}"
    | .sort l => s!"sort {l}"
    | .proj s i _ => s!"projection {s}.{i}"
    | .mdata .. => "metadata"
    | .app .. => "application"
    | .lam .. => "fun"
    | .forallE .. => "∀"
    | .letE .. => "let"

/-- Print `e` as a raw term, parse it again and compare (modulo `mdata`). Returns a description
of the problem, if any. -/
public def roundtrip (e : Expr) (maxBytes := 0) : MetaM (Option String) := do
  let s ← try Delab.exprToRaw e (maxBytes := maxBytes)
    catch ex => return some s!"delab: {← ex.toMessageData.toString}"
  let r ← try parse s (allowHoles := false)
    catch ex => return some s!"parse: {← ex.toMessageData.toString}\n{s.take 2000}"
  let e := stripMData e
  if r.expr == e then return none
  let some (x, y) := findDiff e r.expr | return some "mismatch"
  return some s!"mismatch: {describeNode x} vs. {describeNode y}\n{s.take 2000}"

end Lean.Elab.RawTerm
