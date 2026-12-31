/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Compare
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Expr

/-! Primitive declarations used by the direct emitter. -/

namespace Lean.Kernel.VM.Refinement
open Lean

abbrev Binary := Value → Value → Value

def coded (n : Name) (op : Prim) := (builtinOp? n).getD (.prim op)

def boolDecl (b : Bool) : Decl := ⟨boolName b, 0, 0, 0, .ctor b.toNat 0, false⟩

def nativeDecl (n : Name) (op : Prim) : Decl :=
  let read := n == ``Array.getInternal || n == ``Array.uget || n == ``Array.getD ||
    n == ``Array.get!Internal || n == ``Vector.get || n == ``Vector.uget
  ⟨n, op.arity, op.mask, (if n == ``Array.getD || n == ``List.getD then 8 else 0), coded n op, read⟩

def descriptor (n : Name) : Option Decl :=
  match builtin? n with
  | some op => some (nativeDecl n op)
  | none =>
    if n == ``Bool.true then some (boolDecl true)
    else if n == ``Bool.false then some (boolDecl false)
    else none

structure BuiltinAt (p : Program) (i : Nat) (n : Name) (op : Prim) : Prop where
  bound : i < p.decls.size
  arity : p.decls[i]!.arity = op.arity
  entry : ∃ h : Origin n op, p.decls[i]!.op = .prim op n h

variable {n : Name} {op : Prim}

theorem native_eq (eq : builtin? n = some op) :
    ∃ h, builtinOp? n = some (.prim op n h) ∧ coded n op = .prim op n h := by
  have get : builtinOp? n = some (.prim op n (.named eq)) := by
    unfold builtinOp?
    split
    · rename_i op' h
      rw [eq] at h
      cases h
      rfl
    · simp_all
  exact ⟨_, get, by simp [coded, get]⟩

end Lean.Kernel.VM.Refinement
