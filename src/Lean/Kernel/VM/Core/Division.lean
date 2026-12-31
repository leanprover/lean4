/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.DivisionBasic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.DivisionCode
import all Lean.Kernel.VM.Refinement.DivisionRules
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! Batch consecutive divisions by a fixed natural number. -/

namespace Lean.Kernel.VM.Core.Countdown
open Lean Refinement Derive

def number (c : Refinement.Context) (t : Pattern) : Option Nat := do
  match ← Derive.run c.env c.limit [] t with
  | .num n => some n
  | .op ``Nat.succ [a] =>
    let .num n ← Derive.run c.env c.limit [] a | none
    return n+1
  | _ => none

def exitValue : Head → Option Division.Exit
  | .num n => some (.const n)
  | .call 3 [] => some .current
  | _ => none

def divisor (c : Refinement.Context) : Pattern → Option Nat
  | .app (.proj ``PProd 0 (.hole 2)) d => do
    let .op ``Nat.div [.hole 3,u] ← Derive.run c.env c.limit [] d | none
    number c u
  | _ => none

def update (c : Refinement.Context) : Head → Option (Nat × Nat)
  | .jump t => return (← divisor c t,0)
  | .inc t | .op ``Nat.succ [t] => return (← divisor c t,1)
  | .op ``Nat.add [t,k] =>
    (do return (← divisor c t, ← number c k)) <|> (do return (← divisor c k, ← number c t))
  | _ => none

def recognize (c : Refinement.Context) (f : Spec.Term) : Option Division.Loop := do
  let body := Divide.body f
  let .test ``Nat.ble [a,b] ← Derive.run c.env c.limit Divide.step body | none
  let (threshold,stop) ← match a,b with
    | .app (.const ``Nat.succ 0) (.hole 3), _ => do pure (← number c b,true)
    | .hole 3, _ => do pure ((← number c b)+1,true)
    | _, .hole 3 => do pure (← number c a,false)
    | _, _ => none
  let exhausted ← exitValue (← Derive.run c.env c.limit Divide.zero body)
  let done ← exitValue (← Derive.run c.env c.limit (Divide.branch a b stop) body)
  let (divisor,increment) ← update c (← Derive.run c.env c.limit (Divide.branch a b (!stop)) body)
  guard (0 < threshold && 2 ≤ divisor && divisor < 2^32)
  return ⟨threshold,divisor,increment,exhausted,done⟩

def divides (env : Decls) (f : Expr) : Bool := Id.run do
  let body := match f.getAppFn with
    | .const n _ => match env.find? n with
      | some (.defnInfo d) => d.value
      | _ => f
    | _ => f
  return (body.find? fun e => e.isConstOf ``HDiv.hDiv || e.isConstOf ``Nat.div).isSome

def emit {env : Decls} (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``Nat.brecOn [v]) m) count) f) arg => do
    guard (divides env f)
    let ⟨closed⟩ ← Inline.smallClosed? f
    let op ← recognize (context env) (Spec.term f)
    if ok : Divide.safe op.exhausted then
      let rules ← Divide.check (context env) op (Spec.term f)
      let ⟨go,laws⟩ ← BRec.Accumulator.check (context env) 1
      let x ← next Γ count ds
      if hx : x.data? = some .nat then
        let y ← next Γ arg x.decls
        if hy : y.data? = some .nat then
          let d : Decl := ⟨``Nat.brecOn,3,5,0,
            .prim (op.prim ``Nat.brecOn 5) .anonymous (.division op ``Nat.brecOn 5),false⟩
          return .scalar (y.decls.push d) (.call y.decls.size #[x.code,.erased,y.code]) .nat
            (x.grows.trans (y.grows.trans (.push d))) fun p fields keep => by
              obtain ⟨lt,atIndex⟩ := keep.last
              have tail := (Extends.push d).trans keep
              have h : BRec.Accumulator.Laws (contextAt env p) go 1 :=
                ⟨⟨laws.start.base,laws.start.step,laws.start.fresh,laws.start.bounded⟩,
                 ⟨laws.step.base,laws.step.step,laws.step.fresh,laws.step.bounded⟩⟩
              have r : Divide.Rules (contextAt env p) op (Spec.term f) :=
                ⟨rules.down.empty,rules.down.done,fun input =>
                  rules.down.more ⟨input.closed,input.limit,input.small,input.arg,input.prev⟩⟩
              exact Divide.code (op := op) (name := ``Nat.brecOn) (mask := 5) lt
                (by rw [atIndex]) ⟨_,_,congrArg Decl.op atIndex⟩ ok h r closed
                (x.data hx p fields (y.grows.trans tail)) (y.data hy p fields tail)
        else none
      else none
    else none
  | _ => none

end Lean.Kernel.VM.Core.Countdown
