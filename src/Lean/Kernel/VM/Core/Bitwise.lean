/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.BitVec
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Ternary
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ResizeCode
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.WordCons
import all Lean.Kernel.VM.Refinement.WordConsCode
import all Lean.Kernel.VM.Refinement.WordShiftCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Symbolic

/-! Check each word operation on symbolic inputs independent of the width expression. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement Word

variable {env : Decls}

def invert (env : Decls) : Option (BinaryRule env ``BitVec.not) := do
  let src := Derive.Pattern.app (.app (.const ``BitVec.not 0) (.hole 2)) (.hole 0)
  if ok : Shift.checkInvert (context env) (.hole 2) src then
    return ⟨``BitVec.not,.binary Shift.invert,rfl,.nat,Word.ty,Word.ty,
      fun {_ _ _ _ _ w a} link => Shift.invertCodeAt
        (fun ρ => ⟨_, inst_closed ρ a a w, rfl,rfl,rfl,rfl⟩) ok link.bound (implements link)⟩
  else none

def left (env : Decls) : Option (WidthRule env ``BitVec.shiftLeft) := do
  let src := Unsigned.comparisonPrefix ``BitVec.shiftLeft
  if ok : Shift.checkLeft (context env) (.hole 2) src then
    return ⟨Shift.left,rfl,Word.ty,.nat,Word.ty,fun {_ _ _ _ _ _ w a b} link =>
      Shift.leftCodeAt (fun ρ => ⟨_, inst_closed ρ a b w, rfl,rfl,rfl,rfl⟩) ok link⟩
  else none

def consBit (env : Decls) : Option (WidthRule env ``BitVec.cons) := do
  let check (b : Bool) := checkConsWith (context env) (.hole 2) (assumeBit b) b
  if ok : check true ∧ check false then
    return ⟨consPrim, rfl, .bool, Word.ty, Word.ty, fun link =>
      consCode (by intro b; cases b; exact ok.2; exact ok.1) link⟩
  else none

def resize (env : Decls) (key : Name) : Option (WidthRule env key) := do
  let ⟨prim⟩ ← Resize.link key
  if ok : Resize.check (context env) key then
    return ⟨Resize.prim,prim,.nat,Word.ty,Word.ty,fun link => Resize.code ok link⟩
  else none

def right (env : Decls) :
    Option (WordPair env ``BitVec.ushiftRight) := do
  let src := Unsigned.comparisonPrefix ``BitVec.ushiftRight
  if ok : Shift.checkRight (context env) src then
    return fun next w a b Γ ds => do
      let x ← next Γ a ds
      let y ← next Γ b x.decls
      if h : x.data? = some Word.ty ∧ y.data? = some .nat then
        return .call ``BitVec.ushiftRight (.ternary 6 (fun _ => Shift.right)) rfl
          #[.erased,x.code,y.code] Word.ty y.decls (x.grows.trans y.grows) fun p view keep link =>
            Shift.rightCodeAt (fun ρ => ⟨_, inst_closed ρ a b w, rfl,rfl,rfl⟩) ok
              ⟨link.bound,implements link⟩ (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
      else none
  else none

structure BitwiseChecks (env : Decls) where
  inv : Thunk (Option (BinaryRule env ``BitVec.not)) := Thunk.mk fun _ => invert env
  shl : Thunk (Option (WidthRule env ``BitVec.shiftLeft)) := Thunk.mk fun _ => left env
  shr : Thunk (Option (WordPair env ``BitVec.ushiftRight)) := Thunk.mk fun _ => right env
  cons : Thunk (Option (WidthRule env ``BitVec.cons)) := Thunk.mk fun _ => consBit env
  width : Thunk (Option (WidthRule env ``BitVec.setWidth)) := Thunk.mk fun _ => resize env ``BitVec.setWidth
  extend : Thunk (Option (WidthRule env ``BitVec.zeroExtend)) := Thunk.mk fun _ => resize env ``BitVec.zeroExtend
  trunc : Thunk (Option (WidthRule env ``BitVec.truncate)) := Thunk.mk fun _ => resize env ``BitVec.truncate

def BitwiseChecks.get (checks : BitwiseChecks env) : (key : Name) → Option (WidthRule env key)
  | ``BitVec.shiftLeft => checks.shl.get
  | ``BitVec.cons => checks.cons.get
  | ``BitVec.setWidth => checks.width.get
  | ``BitVec.zeroExtend => checks.extend.get
  | ``BitVec.truncate => checks.trunc.get
  | _ => none

def selectBitwise (next : Lower env) (e : Expr) (checks : BitwiseChecks env) :
    Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.const ``BitVec.not []) w) x =>
    let op ← checks.inv.get
    return fun _ ds => op.emit next w x ds
  | .app (.app (.app (.const ``BitVec.ushiftRight []) w) x) i =>
    return (← checks.shr.get) next w x i
  | .app (.app (.app (.const key []) w) k) x =>
    let op ← checks.get key
    return fun _ ds => op.emit next w k x ds
  | _ => none

end Lean.Kernel.VM.Core
