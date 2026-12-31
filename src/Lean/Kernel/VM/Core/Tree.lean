/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Family
import all Lean.Kernel.VM.Core.FamilySource
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Spec

/-! Lower user-defined structural recursion using the same constructor rows as case analysis. -/

namespace Lean.Kernel.VM.Core.Tree
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}

def lower (next : Lower env) (ind name : Name) (levels : List Level)
    (numLevels : Nat) (params idx : List Expr) (m n f : Expr)
    (source : ∀ ρ : Locals, ρ.read e = .app (.app (apps (.app
      (apps (.const name levels.length) (params.map ρ.read))
      (ρ.read m)) (idx.map ρ.read)) (ρ.read n)) (ρ.read f))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let x ← next Γ n ds
  let ⟨src,hx⟩ ← evidence x.data?
  -- Preserve the representation of payload fields already fixed by the caller.
  -- Reconstructing it from the type can lose packed lists inside a record.
  if let .family rows ps := src then
    return ← Linear.emit next ind name levels numLevels params idx m n f rows ps source x hx
  let α := mkAppN (.const ind (levels.drop 1)) (params ++ idx).toArray
  let .data (.family rows ps) ← signatureOf? env Γ α | none
  Linear.emit next ind name levels numLevels params idx m n f rows ps source x hx

def emit (next : Lower env) : Lower env := fun Γ e ds => do
  let ⟨.const (.str ind "brecOn") levels,args,shape⟩ := site e [] | none
  let some (.inductInfo info) := env.find? ind | none
  let name := Name.str ind "brecOn"
  let ps := args.take info.numParams
  let ⟨m::xs,h⟩ := (⟨_,rfl⟩ : {xs // args.drop info.numParams = xs}) | none
  let idx := xs.take info.numIndices
  let ⟨n::f::rest,parts⟩ := (⟨_,rfl⟩ : {ys // xs.drop info.numIndices = ys}) | none
  let fn := Expr.app (ps.foldl Expr.app (.const name levels)) m
  let root := Expr.app (.app (idx.foldl Expr.app fn) n) f
  have source : ∀ ρ : Locals, ρ.read root = .app (.app (apps (.app
      (apps (.const name levels.length) (ps.map ρ.read))
      (ρ.read m)) (idx.map ρ.read)) (ρ.read n)) (ρ.read f) := by
    intro ρ
    have eq : ρ.read fn = Spec.Term.app (apps (.const name levels.length) (ps.map ρ.read)) (ρ.read m) :=
      congrArg (fun g : Spec.Term => Spec.Term.app g (ρ.read m)) (readApps ρ (.const name levels) ps)
    rw [← eq]
    exact congrArg (fun g : Spec.Term => Spec.Term.app (.app g (ρ.read n)) (ρ.read f))
      (readApps ρ fn idx)
  let x ← lower (Γ := Γ) next ind name levels info.levelParams.length ps idx m n f source ds
  have siteEq : ∀ ρ : Locals, ρ.read e = apps (ρ.read root) (rest.map ρ.read) := by
    intro ρ
    have eq : ρ.read e = apps (.const name levels.length) (args.map ρ.read) := shape ρ
    have parts : args = ps ++ m :: (idx ++ n :: f :: rest) := by
      rw [← parts,show idx ++ xs.drop info.numIndices = xs from List.take_append_drop _ _,← h]
      exact (List.take_append_drop _ _).symm
    rw [eq,parts,source]
    simp only [List.map_append,List.map_cons,apps,List.foldl_append,List.foldl_cons]
  if h : rest = [] then
    return x.expand fun ρ => by rw [siteEq ρ,h]; exact .refl
  applyAfter next x rest siteEq

end Lean.Kernel.VM.Core.Tree
