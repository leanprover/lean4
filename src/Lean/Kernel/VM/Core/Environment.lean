/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Spec

/-! Check the declarations used by the natural-number fragment once per environment. -/

namespace Lean.Kernel.VM.Core
open Refinement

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

def layout (env : Decls) (n s : Name) (k params fields : Nat) :
    Option (PLift (Layout env n s k params fields)) :=
  match h : env.find? n with
  | some (.ctorInfo info) =>
    if ok : info.levelParams.length = k ∧ info.induct = s ∧ info.numParams = params ∧ info.numFields = fields
    then some ⟨⟨info, h, ok⟩⟩ else none
  | _ => none

def numerals (env : Decls) : Option (PLift (Numerals env)) := do
  let proj ← readBody env ``OfNat.ofNat 1
  let inst ← readBody env ``instOfNatNat 0
  let ctor ← layout env ``OfNat.mk ``OfNat 1 2 1
  match hp : proj.val, hi : inst.val with
  | .lam (.lam (.lam (.proj ``OfNat 0 (.var 0)))),
    .lam (.app (.app (.app (.const ``OfNat.mk 1) (.const ``Nat 0)) (.var 0)) (.var 0)) =>
    return ⟨⟨hp ▸ proj.property, hi ▸ inst.property, ctor.down⟩⟩
  | _, _ => none

def comparison (env : Decls) (n m : Name) :
    Option (PLift (∃ prop proof, Definition env n 0 (.lam (.lam (.app (.app (.app
      (.const ``Decidable.intro 0) prop) (bin m (.var 1) (.var 0))) proof))))) := do
  let body ← readBody env n 0
  match h : body.val with
  | .lam (.lam (.app (.app (.app (.const ``Decidable.intro 0) prop)
      (.app (.app (.const key 0) (.var 1)) (.var 0))) proof)) =>
    if eq : key = m then
      return ⟨⟨prop, proof, by subst key; exact h ▸ body.property⟩⟩
    else none
  | _ => none

def decisions (env : Decls) : Option (PLift (Decisions env)) := do
  let proj ← readBody env ``Decidable.decide 0
  let alias ← readBody env ``instDecidableEqNat 0
  let eq ← comparison env ``Nat.decEq ``Nat.beq
  let le ← comparison env ``Nat.decLe ``Nat.ble
  let lt ← readBody env ``Nat.decLt 0
  let ctor ← layout env ``Decidable.intro ``Decidable 0 1 2
  match hp : proj.val, ha : alias.val, hl : lt.val with
  | .lam (.lam (.proj ``Decidable 0 (.var 0))), .const ``Nat.decEq 0,
    .lam (.lam (.app (.app (.const ``Nat.decLe 0) (.app (.const ``Nat.succ 0) (.var 1))) (.var 0))) =>
    return ⟨⟨hp ▸ proj.property, ha ▸ alias.property, eq.down, le.down, hl ▸ lt.property, ctor.down⟩⟩
  | _, _, _ => none

def boolLayout (env : Decls) (b : Bool) :
    Option { info : ConstructorVal // BoolLayout env b info } :=
  match h : env.find? (boolName b) with
  | some (.ctorInfo info) =>
    if ok : info.levelParams.length = 0 ∧ info.cidx = b.toNat ∧ info.numParams = 0 ∧ info.numFields = 0
    then some ⟨info, h, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2⟩ else none
  | _ => none

end Lean.Kernel.VM.Core
