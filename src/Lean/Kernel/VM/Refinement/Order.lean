/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.IntegerEq

/-! Check the sign tests in Int.decLt and Int.decLe against their definitions. -/

namespace Lean.Kernel.VM.Refinement.Integer.Order
open Lean Derive
open Soundness (Closed Gives fill holds slots slots_closed)

def longView (c : Context) (facts : Case) (p : Pattern) : Option Derive.Head :=
  (Derive.reduce c.env c.limit facts false 1024 ⟨4096,[]⟩ p []).map (·.1)

def view (c : Context) (facts : Case) (p : Pattern) : Option Derive.Head :=
  match p with
  | .hole i => some (.call i [])
  | .app (.const ``Nat.succ 0) (.hole 7) => some .successor
  | .app (.const ``Nat.succ 0) (.hole i) => some (.op ``Nat.succ [.hole i])
  | _ =>
    match Derive.run c.env c.limit facts p with
    | some h => some h
    | none => longView c facts p

variable {c : Context} {σ : Nat → Spec.Term} {facts : Case} {p : Pattern}

theorem longView_ok {h : Derive.Head} {v : Spec.Value}
    (hc : ∀ i, Closed (σ i)) (ok : holds c.model σ facts)
    (eq : longView c facts p = some h) (ret : Gives (Soundness.job c.model σ h) v) :
    Returns c (fill σ p) [] v := by
  obtain ⟨⟨_,_⟩, hres, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact .of_gives (Soundness.reduce_ok hc ok hres ret)

theorem view_ok {h : Derive.Head} {v : Spec.Value}
    (hc : ∀ i, Closed (σ i)) (ok : holds c.model σ facts)
    (eq : view c facts p = some h) (ret : Gives (Soundness.job c.model σ h) v) :
    Returns c (fill σ p) [] v := by
  unfold view at eq
  split at eq
  · cases eq; exact .of_gives ret
  · cases eq; exact .app (.of_gives ret)
  · cases eq; exact .app (.of_gives ret)
  · split at eq
    · rename_i run
      exact .of_gives (Soundness.run_ok hc ok (run.trans eq) ret)
    · exact longView_ok hc ok eq ret

def name (strict : Bool) := if strict then ``Int.decLt else ``Int.decLe

-- Both declarations test the sign of the same difference, with a shifted
-- operand in the strict case. Check the shared part once per compilation.
def intOp (oper delegate inst : Name) : Pattern :=
  let ty := Pattern.const ``Int 0
  .app (.app (.app (.app (.const oper 3) ty) ty) ty)
    (.app (.app (.const delegate 1) ty) (.const inst 0))

def one : Pattern :=
  let n := Pattern.lit (.natVal 1)
  .app (.app (.app (.const ``OfNat.ofNat 1) (.const ``Int 0)) n) (.app (.const ``instOfNat 0) n)

def increment : Pattern :=
  .app (.app (intOp ``HAdd.hAdd ``instHAdd ``Int.instAdd) (.hole 0)) one

def minus := intOp ``HSub.hSub ``instHSub ``Int.instSub

def nonnegative (x : Pattern) : Pattern :=
  .app (.const ``Int.decNonneg 0) (.app (.app minus (.hole 1)) x)

def body (strict : Bool) : Spec.Term :=
  .lam (.lam (fill (fun i => .var (1-i)) (nonnegative (if strict then increment else .hole 0))))

end Lean.Kernel.VM.Refinement.Integer.Order
