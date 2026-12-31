/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Ternary
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Int
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Signed
import all Lean.Kernel.VM.Refinement.SignedCode
import all Lean.Kernel.VM.Refinement.SignedDiv
import all Lean.Kernel.VM.Refinement.SignedDivCode
import all Lean.Kernel.VM.Refinement.SignedShift
import all Lean.Kernel.VM.Refinement.SignedShiftCode
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar

/-! Emit signed interpretations of bit vectors. The first operand is the bit width. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement Word

variable {env : Decls}

theorem signedAt (p : Program) (h : Signed.Valid (context env)) :
    Signed.Valid (contextAt env p) :=
  ⟨h.read,h.twoOk,h.dbl,h.power,h.sizeOk,h.sub,h.yes,h.source,h.no,h.over,h.minus⟩

theorem fromIntAt (p : Program) {pat : Derive.Pattern}
    (h : SignedShift.Valid (context env) pat) :
    SignedShift.Valid (contextAt env p) pat :=
  ⟨h.extract,h.width,h.pos,h.neg,h.mod⟩

def signedCmp (env : Decls) (strict : Bool)
    (word : Option (PLift (Signed.Valid (context env))))
    (order : Option (PLift (Integer.Order.validate (context env) strict = true))) :
    Option (WidthRule env (Signed.name strict)) := do
  let ⟨h⟩ ← Signed.rules (context env) strict word order
  return ⟨Signed.compare strict, by cases strict <;> rfl, Word.ty, Word.ty, .bool,
    fun link => Signed.compareCode (strict := strict)
      ⟨signedAt _ h.word, orderValid env _ strict h.cmp, h.defn, h.decide, h.decision⟩ link⟩

def signedDiv (env : Decls) (rem : Bool) :
    Option (WidthRule env (SignedDiv.name rem)) := do
  let ⟨h⟩ ← SignedDiv.rules (context env) rem
  return ⟨SignedDiv.divide rem, by cases rem <;> rfl, Word.ty, Word.ty, Word.ty,
    fun link => SignedDiv.Rules.code (rem := rem) ⟨h.defn,h.route,h.test,h.neg,h.math⟩ link⟩

structure SignedChecks (env : Decls) where
  ints : Thunk (IntRules env) := Thunk.mk fun _ => {}
  toInt : Thunk (Option (PLift (Signed.Valid (context env)))) := Thunk.mk fun _ => Signed.check (context env)
  ofInt : Thunk (Option {p // SignedShift.Valid (context env) p}) := Thunk.mk fun _ => SignedShift.check (context env)
  slt : Thunk (Option (WidthRule env ``BitVec.slt)) :=
    Thunk.mk fun _ => signedCmp env true toInt.get ints.get.lt.get
  sle : Thunk (Option (WidthRule env ``BitVec.sle)) :=
    Thunk.mk fun _ => signedCmp env false toInt.get ints.get.le.get
  sdiv : Thunk (Option (WidthRule env ``BitVec.sdiv)) := Thunk.mk fun _ => signedDiv env false
  srem : Thunk (Option (WidthRule env ``BitVec.srem)) := Thunk.mk fun _ => signedDiv env true
  -- Both arithmetic right shift and sign extension use the same checked equations.
  shift : Thunk (Option {p // SignedShift.Rules (context env) p}) :=
    Thunk.mk fun _ => SignedShift.rules (context env) toInt.get ofInt.get

def signedPair (checks : SignedChecks env) : (key : Name) → Option (BinaryRule env key)
  | ``BitVec.toInt => do
    let ⟨ok⟩ ← checks.toInt.get
    return ⟨``BitVec.toInt, .binary Signed.convert, rfl, .nat, Word.ty, .int,
      fun link => Signed.convertCode (signedAt _ ok) link.bound (implements link)⟩
  | ``BitVec.ofInt => do
    let ⟨_,ok⟩ ← checks.ofInt.get
    return ⟨``BitVec.ofInt, .binary SignedShift.convert, rfl, .nat, .int, Word.ty,
      fun link => SignedShift.convertCode (fromIntAt _ ok) link.bound (implements link)⟩
  | _ => none

def signedShift (checks : SignedChecks env) (extend : Bool) :
    Option (WidthRule env (SignedShift.name extend)) := do
  let ⟨pat,h⟩ ← checks.shift.get
  return ⟨SignedShift.prim extend, by cases extend <;> rfl, SignedShift.left extend,
    SignedShift.second extend, Word.ty, fun link =>
      SignedShift.code (extend := extend) (p := pat)
        ⟨signedAt _ h.signed, fromIntAt _ h.mod, ⟨h.shift.pos,h.shift.neg,h.shift.nat⟩,
          h.signDef, h.shiftDef⟩ link⟩

def signedRule (checks : SignedChecks env) : (key : Name) → Option (WidthRule env key)
  | ``BitVec.slt => checks.slt.get
  | ``BitVec.sle => checks.sle.get
  | ``BitVec.sdiv => checks.sdiv.get
  | ``BitVec.srem => checks.srem.get
  | ``BitVec.sshiftRight => signedShift checks false
  | ``BitVec.signExtend => signedShift checks true
  | _ => none

def selectSigned (next : Lower env) (e : Expr) (checks : SignedChecks env := {}) :
    Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.const key []) a) b =>
    let op ← signedPair checks key
    return fun _ ds => op.emit next a b ds
  | .app (.app (.app (.const key []) w) a) b =>
    let op ← signedRule checks key
    return fun _ ds => op.emit next w a b ds
  | _ => none

end Lean.Kernel.VM.Core
