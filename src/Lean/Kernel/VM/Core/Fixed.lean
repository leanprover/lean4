/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.FixedCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.UnsignedOps
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic

/-! Emit fixed-width integer operations from their definitions on natural-number payloads. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement
open Refinement.Unsigned (Width Operation)

variable {env : Decls}

abbrev FixedInput (env : Decls) (key : Name) :=
  Lower env → (a : Expr) → Emitter env (.app (.const key []) a)

def fixedInput (env : Decls) (key : Name) : Option (FixedInput env key) := do
  let ⟨w,impl⟩ ← Unsigned.width? key
  let pat := Derive.Pattern.app (.const key 0) (.hole 0)
  if ok : Unsigned.check (context env) w pat (.hole 0) then
    return fun next a Γ ds => do
      let x ← next Γ a ds
      if h : x.data? = some .nat then
        return .call key _ impl #[x.code] w.ty x.decls x.grows fun p view keep link =>
          Unsigned.codeAt (w := w) (pat := pat) (arg := .hole 0) (by
            unfold Unsigned.check at ok ⊢
            rw [Wrapper.extractAt (context env) (some p) w.wrappers pat]
            exact ok) (fun _ => ⟨rfl,rfl⟩) link.bound (implements link) (x.data h p view keep)
      else none
  else none

theorem fixedAt (p : Program) {pat : Derive.Pattern} {w : Width} {op : Operation w}
    (ok : op.check (context env) pat) :
    op.check (contextAt env p) pat := by
  unfold Operation.check at ok ⊢
  rw [Wrapper.extractAt (context env) (some p) w.layers pat]
  exact ok

def fixedUnary (next : Lower env) (key : Name) (a : Expr) :
    Option (Emitter env (.app (.const key []) a)) := do
  let ⟨(w,op),impl⟩ ← Unsigned.unary? key
  if ok : (op w).check (context env) (.app (.const key 0) (.hole 0)) then
    return fun Γ ds => do
      let x ← next Γ a ds
      if h : x.data? = some w.ty then
        return .call key _ impl #[x.code] w.ty x.decls x.grows fun p view keep link =>
          Unsigned.codeUnary (op := op) (w := w) (fixedAt p ok) link.bound (implements link)
            (x.data h p view keep)
      else none
  else none

def pairPattern (key : Name) : Derive.Pattern :=
  .app (.app (.const key 0) (.hole 0)) (.hole 1)

theorem pairSource (key : Name) (a b : Expr) :
    InstanceOf (.app (.app (.const key []) a) b) a b (pairPattern key) :=
  fun ρ => ⟨_,holeValues_closed ρ a b,rfl,rfl,rfl⟩

def fixedBinary (env : Decls) (key : Name) : Option (BinaryRule env key) := do
  let ⟨(w,op),impl⟩ ← Unsigned.binary? key
  if ok : op.check (context env) w (pairPattern key) then
    return ⟨_,_,impl,w.ty,w.ty,w.ty,fun {p _ _ _ _ _ _} link =>
      Unsigned.codeBinary (op := op) (w := w) (pairSource key _ _) (by
        cases op with
        | word f => exact fixedAt (op := f w) p ok
        | plain f =>
          simp only [Unsigned.Binary.check, Unsigned.Plain.check] at ok ⊢
          rw [Wrapper.extractAt (context env) (some p) w.layers (pairPattern key)]
          exact ok) link.bound (implements link)⟩
  else none

def fixedCmp (env : Decls) (key : Name) : Option (BinaryRule env key) := do
  let ⟨(w,r),impl⟩ ← Unsigned.compare? key
  let ⟨ok⟩ ← Unsigned.wordComparisonAt (context env) w.layers r (pairPattern key)
  return ⟨_,_,impl,w.ty,w.ty,Integer.decision,fun {p _ _ _ _ _ _} link =>
    Unsigned.codeRelation (w := w) (r := r) (pairSource key _ _) (ok (some p)) link.bound (implements link)⟩

def fixedPair (env : Decls) (key : Name) : Option (BinaryRule env key) :=
  fixedBinary env key <|> fixedCmp env key

-- Each width has its own operation table. Delay the table itself so an
-- integer literal needs only the conversion check.
abbrev CheckedPair (env : Decls) (ns : Name) (op : String) :=
  Thunk (Option (BinaryRule env (.str ns op)))

def checkedPair (env : Decls) (ns : Name) (op : String) : CheckedPair env ns op :=
  Thunk.mk fun _ => fixedPair env (.str ns op)

structure FixedTable (env : Decls) (ns : Name) where
  add : CheckedPair env ns "add" := checkedPair env ns "add"
  sub : CheckedPair env ns "sub" := checkedPair env ns "sub"
  mul : CheckedPair env ns "mul" := checkedPair env ns "mul"
  shiftLeft : CheckedPair env ns "shiftLeft" := checkedPair env ns "shiftLeft"
  shiftRight : CheckedPair env ns "shiftRight" := checkedPair env ns "shiftRight"
  land : CheckedPair env ns "land" := checkedPair env ns "land"
  lor : CheckedPair env ns "lor" := checkedPair env ns "lor"
  xor : CheckedPair env ns "xor" := checkedPair env ns "xor"
  decEq : CheckedPair env ns "decEq" := checkedPair env ns "decEq"
  decLe : CheckedPair env ns "decLe" := checkedPair env ns "decLe"
  decLt : CheckedPair env ns "decLt" := checkedPair env ns "decLt"
  mod : CheckedPair env ns "mod" := checkedPair env ns "mod"
  div : CheckedPair env ns "div" := checkedPair env ns "div"

def FixedTable.lookup {ns : Name} (f : FixedTable env ns) :
    (op : String) → Option (BinaryRule env (.str ns op))
  | "add" => f.add.get
  | "sub" => f.sub.get
  | "mul" => f.mul.get
  | "shiftLeft" => f.shiftLeft.get
  | "shiftRight" => f.shiftRight.get
  | "land" => f.land.get
  | "lor" => f.lor.get
  | "xor" => f.xor.get
  | "decEq" => f.decEq.get
  | "decLe" => f.decLe.get
  | "decLt" => f.decLt.get
  | "mod" => f.mod.get
  | "div" => f.div.get
  | _ => none

structure FixedFamily (env : Decls) (ns : Name) where
  ofNat : Thunk (Option (FixedInput env (.str ns "ofNat"))) :=
    Thunk.mk fun _ => fixedInput env (.str ns "ofNat")
  table : Thunk (FixedTable env ns) := Thunk.mk fun _ => {}

structure FixedChecks (env : Decls) where
  u8 : Thunk (FixedFamily env ``UInt8) := Thunk.mk fun _ => {}
  u16 : Thunk (FixedFamily env ``UInt16) := Thunk.mk fun _ => {}
  u32 : Thunk (FixedFamily env ``UInt32) := Thunk.mk fun _ => {}
  u64 : Thunk (FixedFamily env ``UInt64) := Thunk.mk fun _ => {}
  i8 : Thunk (FixedFamily env ``Int8) := Thunk.mk fun _ => {}
  i16 : Thunk (FixedFamily env ``Int16) := Thunk.mk fun _ => {}
  i32 : Thunk (FixedFamily env ``Int32) := Thunk.mk fun _ => {}
  i64 : Thunk (FixedFamily env ``Int64) := Thunk.mk fun _ => {}

def FixedChecks.family (checks : Thunk (FixedChecks env)) : (ns : Name) → Option (FixedFamily env ns)
  | ``UInt8 => some checks.get.u8.get
  | ``UInt16 => some checks.get.u16.get
  | ``UInt32 => some checks.get.u32.get
  | ``UInt64 => some checks.get.u64.get
  | ``Int8 => some checks.get.i8.get
  | ``Int16 => some checks.get.i16.get
  | ``Int32 => some checks.get.i32.get
  | ``Int64 => some checks.get.i64.get
  | _ => none

def FixedChecks.get (checks : Thunk (FixedChecks env)) : (key : Name) → Option (BinaryRule env key)
  | .str ns op => do (← FixedChecks.family checks ns).table.get.lookup op
  | _ => none

-- Compile an unsaturated scalar projection by applying the ordinary rule to a fresh argument.
def projection (env : Decls) (key : Name) (supplied : Nat) :
    Option ScalarType := do
  let (arity,idx) ← Scalar.identityArg? key
  guard (arity == supplied+1 && idx == supplied)
  let mut t := (← env.find? key).type
  for _ in [:supplied] do
    let .forallE _ _ body _ := t | none
    t := body
  let .forallE _ dom _ _ := t | none
  let .data ty ← signatureOf? env [] dom | none
  return ty

def selectFixed (next : Lower env) (e : Expr)
    (checks : Thunk (FixedChecks env) := Thunk.mk fun _ => {}) : Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.const key []) a) b =>
    let op ← FixedChecks.get checks key
    return fun _ ds => op.emit next a b ds
  | .app (.const (.str ns "ofNat") []) a => do
    let f ← (← FixedChecks.family checks ns).ofNat.get
    return f next a
  | .app (.const key []) a =>
    if let some op := FixedChecks.get checks key then return fun _ ds => capture next key a op.second ds
    if let some ty := projection env key 1 then return fun _ ds => capture next key a ty ds
    fixedUnary next key a
  | .const key [] =>
    if let some op := FixedChecks.get checks key then return fun _ ds => primitive next key op.first ds
    if let some ⟨(w,_),_⟩ := Unsigned.unary? key then return fun _ ds => primitive next key w.ty ds
    if (Unsigned.width? key).isSome then return fun _ ds => primitive next key .nat ds
    let ty ← projection env key 0
    return fun _ ds => primitive next key ty ds
  | _ => none

end Lean.Kernel.VM.Core
