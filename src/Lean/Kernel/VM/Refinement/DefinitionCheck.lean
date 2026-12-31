/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Spec

/-! Inspect a safe definition after erasing universe levels and binder types. -/

namespace Lean.Kernel.VM.Refinement.Definition

local instance : DecidableEq Literal := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

deriving instance DecidableEq for Spec.Term

def readBody (env : Decls) (n : Name) (k : Nat) :
    Option { t : Spec.Term // Definition env n k t } :=
  match h : env.find? n with
  | some (.defnInfo d) =>
    match safe : d.safety with
    | .safe =>
      if arity : d.levelParams.length = k then
        some ⟨_, d, h, arity, safe, rfl⟩
      else none
    | _ => none
  | _ => none

def checkBody (env : Decls) (n : Name) (k : Nat) (t : Spec.Term) :
    Option (PLift (Definition env n k t)) := do
  let body ← readBody env n k
  if eq : body.val = t then return ⟨eq ▸ body.property⟩ else none

def checkLayout (env : Decls) (n s : Name) (k params fields : Nat) :
    Option (PLift (Layout env n s k params fields)) :=
  match h : env.find? n with
  | some (.ctorInfo info) =>
    if ok : info.levelParams.length = k ∧ info.induct = s ∧ info.numParams = params ∧ info.numFields = fields
    then some ⟨⟨info, h, ok⟩⟩ else none
  | _ => none

end Lean.Kernel.VM.Refinement.Definition
