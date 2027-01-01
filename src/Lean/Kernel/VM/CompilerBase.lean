/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Expr
import all Lean.Kernel.VM.Spec

/-! Shared argument masks, field access and well-founded recursion instructions. -/

namespace Lean.Kernel.VM
open Lean

def allBits (n : Nat) := (1 <<< n) - 1

def propAfter : Nat → (@& Expr) → Bool
  | k+1, .forallE _ _ t _ => propAfter k t
  | _, .sort .zero => true
  | _, _ => false

-- Borrow the declaration type while inspecting the result sort.
def proofResult (keepEta : Bool) (k : Nat) : (@& Option ConstantInfo) → Bool
  | some (.axiomInfo v) => propAfter k v.type
  | some (.defnInfo v) => propAfter k v.type
  | some (.thmInfo v) => propAfter k v.type
  | some (.opaqueInfo v) => propAfter k v.type
  | some (.quotInfo v) => propAfter k v.type
  | some (.inductInfo v) => !(keepEta && v.hasEta) && propAfter k v.type
  | some (.ctorInfo v) => propAfter k v.type
  | some (.recInfo v) => propAfter k v.type
  | none => false

def isProofType (env : @& Decls) (type : @& Expr) (keepEta := false) : Bool :=
  go type 0
where
  go : (@& Expr) → Nat → Bool
    | .app f _, k => go f (k+1)
    | .const n _, k => proofResult keepEta k (env.layoutFind? n)
    | _, _ => false

def irrelevant (env : @& Decls) (type : @& Expr) : Bool :=
  match type with
  | .forallE _ _ t _ => irrelevant env t
  | .app (.app (.const ``autoParam _) t) _
  | .app (.app (.const ``optParam _) t) _ => irrelevant env t
  | .sort .. => true
  | _ => isProofType env type

@[specialize] def foldBindersAux (step : α → Nat → Expr → BinderInfo → α) :
    Nat → (@& Expr) → Nat → α → α
  | k+1, .forallE _ dom t bi, i, acc => foldBindersAux step k t (i+1) (step acc i dom bi)
  | _, _, _, acc => acc

@[inline] def foldBinders (arity : Nat) (type : @& Expr) (init : α)
    (step : α → Nat → Expr → BinderInfo → α) : α :=
  foldBindersAux step arity type 0 init

-- The type of a constructor field can be an application of an earlier
-- predicate parameter, for example the proof field of Subtype.mk.
def predicateField (type : @& Expr) (i : Nat) (dom : @& Expr) : Bool := Id.run do
  unless dom.hasLooseBVars do return false
  let .bvar j := dom.getAppFn | return false
  unless j < i do return false
  let .forallE _ pred _ _ := type.getForallBodyMaxDepth (i-1-j) | return false
  return propAfter dom.getAppNumArgs pred

def maskOf (env : Decls) (arity : Nat) (type : @& Expr) (ctor := false) : Nat :=
  foldBinders arity type (allBits arity) fun mask i dom _ =>
    if irrelevant env dom || ctor && predicateField type i dom then mask - (1 <<< i) else mask

def fields (s : Name) (v : Value) : Option (Name × Array Value) :=
  match s, v with
  | ``Nat, .nat 0 => some (``Nat.zero, #[])
  | ``Nat, .nat (i+1) => some (``Nat.succ, #[.nat i])
  | ``List, .chunk .. => do
    let .ctor n _ fs := v.consView | none
    return (n,fs)
  | _, _ => scalarFields? s v <|> arrayFields? s v

-- The initial fuel is h x + 1. Each arm takes one step, passing the
-- remaining fuel to the recursive call. An attempted call past zero is stuck.
def fixBody (loop : Nat) : Code :=
  .call loop #[.var 3,.app (.var 2) #[.var 4],.var 4]

def fixLoop (loop stop : Nat) : Code :=
  .cases ``Nat (.var 1) #[``Nat.zero,``Nat.succ] #[
    .app (.var 0) #[.var 2,.call stop #[]],
    .app (.var 0) #[.var 2,.lam 2 (.call loop #[.var 0,.var 3,.var 4])]]

end Lean.Kernel.VM
