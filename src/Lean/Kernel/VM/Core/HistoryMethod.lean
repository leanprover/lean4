/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec

/-!
Expose the matcher in a generated recursion step. The first projection of
the history is the recursive result. Bind it once for all occurrences.
-/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement

def unfoldStep (env : Decls) (e : Expr) :
    Option {x : Expr // ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read x)} := do
  let ⟨fn,args,shape⟩ := site e []
  match hfn : fn with
  | .const n us => do
    let ⟨d,h⟩ ← definition? env n us.length
    let step ← instantiate d.value args
    return ⟨step.expr, fun ρ => by
      have eq : ρ.read e = apps (ρ.read fn) (args.map ρ.read) := shape ρ
      rw [hfn] at eq
      rw [eq]
      exact (h.unfold.applyMany _).trans (step.valid ρ)⟩
  | _ => do
    let x ← beta fn args
    return ⟨x.expr,fun ρ => by
      have eq : ρ.read e = apps (ρ.read fn) (args.map ρ.read) := shape ρ
      rw [eq]
      exact x.valid ρ⟩

-- A nested matcher can receive the history as an argument before projecting
-- it. Preserve its identity under binders, including the matcher's lambdas.
def replace (i : Nat) (ρ : Locals) : Locals :=
  ⟨fun j => ρ.subst (if j = i then 0 else j+1),fun _ => ρ.closed _⟩

def capture {env : Decls} (i : Nat) (e : Expr) :
    Option {b : Expr // ∀ σ : Locals,
      Reduces (context env) (σ.read e) ((σ.bind (.bvar i)).read b)} := do
  let b ← Inline.translate (replace i) 0 (fun d j =>
    some ⟨.bvar (d + (if j = i then 0 else j+1)), fun ρ => by
      simp [Spec.read,replace,Nat.not_lt_of_ge (Nat.le_add_right d _)]⟩) e 0
  return ⟨b.expr,fun σ => by
    have same : replace i (σ.bind (.bvar i)) = σ := by
      cases σ
      simp only [replace,Locals.bind,Locals.push,Locals.read,Spec.read,Nat.not_lt_zero,ite_false,Nat.sub_zero]
      congr
      funext j
      split <;> simp_all [Soundness.push]
    have eq : (σ.bind (.bvar i)).read b.expr = (replace i (σ.bind (.bvar i))).read e :=
      b.valid (σ.bind (.bvar i))
    rw [eq,same]
    exact .refl⟩

def previous (i : Nat) := Expr.proj ``PProd 0 (.bvar i)

def bindResult (env : Decls) (i : Nat) (e : Expr) :
    Option {b : Expr // ∀ ρ : Locals,
      Reduces (context env) (ρ.read e) ((ρ.bind (.bvar i)).read b)} := do
  let ⟨fn,args,shape⟩ := site e []
  let step ← beta fn args
  let ⟨b,h⟩ ← capture (env := env) i step.expr
  return ⟨b,fun ρ => by
    have source : ρ.read e = apps (ρ.read fn) (args.map ρ.read) := shape ρ
    rw [source]
    exact (step.valid ρ).trans (h ρ)⟩

end Lean.Kernel.VM.Core.History
