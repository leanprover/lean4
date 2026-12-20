/-
Copyright (c) 2026 Benjamin Reesman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Reesman
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
public import Lean.Compiler.LCNF.Check
public import Lean.Compiler.LCNF.FixedParams
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.LCNF.InferType

public section

namespace Lean.Compiler.LCNF.LoopSplit

/-! Split one straight-line step out of a fixed-array loop before floatLetIn.
    The entry does the first trip and a tail worker carries the scalar.
    See leanprover/lean4#14673. -/

register_builtin_option compiler.loopSplit : Bool := {
  defValue := false
  descr := "experimental fixed-array loop splitting"
}
builtin_initialize registerTraceClass `Compiler.loopSplit

private abbrev Block := Code .pure

/-- A straight line ending in exactly one saturated self call and its return.
    No higher-order call, inner join, branch or other reference to self. -/
private partial def redirect (d : Decl .pure) (w : Name) (slot : Nat) (s : FVarId)
    (b : Block) : Option Block := do
  let .let l k := b | none
  match l.value with
  | .const f levels args =>
    if f == d.name then
      guard (levels.isEmpty && args.size == d.params.size && k.isReturnOf l.fvarId)
      guard (args[slot]! == .fvar d.params[slot]!.fvarId)
      let call := LetValue.const (pu := .pure) w [] (args.set! slot (.fvar s))
      return .let {l with value := call} k
  | .proj .. | .lit .. => pure ()
  | _ => none
  return .let l (← redirect d w slot s k)

/-- Accept a Nat countdown or a Nat.decLt test followed by a Bool branch.
    Both must exit immediately on the stop edge. -/
private def examine (d : Decl .pure) (w : Name) (slot : Nat) (s : FVarId)
    (b : Block) : Option (Block × String) := do
  let (c, guardLets, stop, more, desc) ← match b with
    | .cases c => do
      guard (c.typeName == ``Nat && d.params.any (·.fvarId == c.discr))
      pure (c, #[], ``Nat.zero, ``Nat.succ, "Nat")
    | .let test (.let proj (.cases c)) => do
      let .const f _ #[.fvar i, .fvar n] := test.value | none
      let .proj _ 0 id := proj.value | none
      guard (f == ``Nat.decLt && test.fvarId == id && c.discr == proj.fvarId)
      guard (d.params.any (·.fvarId == i) && d.params.any (·.fvarId == n))
      pure (c, #[test, proj], ``Bool.false, ``Bool.true, "Nat.decLt")
    | _ => none
  let #[.alt exitName _ (.return ret) _, step@(.alt stepName _ _ _)] := c.alts | none
  guard (exitName == stop && stepName == more && d.params.any (·.fvarId == ret))
  let body ← redirect d w slot s step.getCode
  let alts := c.alts.set! 1 (step.updateCode body)
  let code := guardLets.foldr (fun l k => .let l k) (Code.cases (c.updateAlts alts))
  return (code, desc)

private def split (ds : Array (Decl .pure)) : CompilerM (Array (Decl .pure)) := do
  unless compiler.loopSplit.get (← getOptions) do return ds
  let #[d] := ds | return ds
  unless d.recursive && d.safe && d.levelParams.isEmpty do return ds
  let .code (.let h tail) := d.value | return ds
  let .const f [] #[.fvar xs] := h.value | return ds
  unless f != d.name && h.type.isConstOf ``Nat do return ds
  let some slot := d.params.findIdx? (·.fvarId == xs) | return ds
  unless d.params[slot]!.type.isAppOf ``Array do return ds
  if d.params.any (·.type.hasFVar) then return ds
  let some callee ← getBaseDecl? f | return ds
  unless callee.safe && callee.params.size == 1 do return ds
  let .code _ := callee.value | return ds
  let some fixed := (mkFixedParamsMap ds).find? d.name | return ds
  unless fixed[slot]! do return ds
  let name := d.name ++ `_loopWorker
  if (← getDecl? name).isSome || (← getEnv).contains name then return ds
  let some (body, test) := examine d name slot h.fvarId tail | return ds
  -- Remove just the pass-through argument. Reject every residual use of xs.
  let live := body.collectUsed
  if live.contains xs || !live.contains h.fvarId then return ds
  let result ← tail.inferType
  unless result.isConstOf ``Nat do return ds
  let s : Param .pure := ⟨h.fvarId, h.binderName, h.type, false⟩
  let params := d.params.set! slot s
  let type ← mkForallParams params result
  let worker : Decl .pure := { d with name, params, type, value := .code body,
                                       recursive := true, inlineAttr? := none }
  -- Peel one trip. The entry keeps its guard and call signature. The normal
  -- floatLetIn pass can sink the scan into the taken arm. No extra loop test.
  let entry := { d with value := .code (.let h body), recursive := false }
  let worker ← worker.internalize
  let entry ← entry.internalize
  d.erase
  worker.save
  entry.save
  -- Check the new declarations with type compatibility enabled at this phase.
  withReader (fun ctx : CompilerM.Context =>
      {ctx with config := {ctx.config with checkTypes := true}}) do
    worker.check
    entry.check
  trace[Compiler.loopSplit] "SPLIT {d.name} guard={test} fixed={fixed} residual-array-uses=0 worker={name}"
  return #[worker, entry]

def loopPass : Pass where
  name := `loopSplit
  phase := .base
  phaseOut := .base
  run := split

end Lean.Compiler.LCNF.LoopSplit
