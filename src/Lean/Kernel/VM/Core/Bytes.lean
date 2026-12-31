/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Init.Prelude
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.BufferChecked
import all Lean.Kernel.VM.Refinement.BufferGet
import all Lean.Kernel.VM.Refinement.BufferPack
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.BufferSize
import all Lean.Kernel.VM.Refinement.BufferUtf8
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.StringEq
import all Lean.Kernel.VM.Refinement.StringEqCode
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode

/-! Emit byte projections directly. Both fields are represented by packed VM values. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

def stringLiteral (s : String) : Option (Output env Γ (.lit (.strVal s)) ds) :=
  if h : s.toUTF8.size ≤ maxItems then
    some (.scalar ds (.lit (.strVal s)) .utf8 .refl fun _ _ _ =>
      NatCode.retype (α := .string) (β := .utf8) (fun _ _ rep =>
        Or.imp_left (fun ⟨v,eq,sz,ret⟩ => ⟨v,eq,sz,_,ret,.literal⟩) rep) (.str h))
  else none

def byteLiteral (b : ByteArray) : Option (Output env Γ (.lit (.byteArrayVal b)) ds) :=
  if h : b.size ≤ maxItems then
    some (.scalar ds (.lit (.byteArrayVal b)) .bytes .refl fun _ _ _ => .bytes h)
  else none

def decode (next : Lower env) (n : Name) (a pf : Expr)
    (which : n = ``String.ofByteArray ∨ n = ``String.fromUTF8) :
    Emitter env (.app (.app (.const n []) a) pf) := fun Γ ds => do
  if ok : Utf8.checkDecode (context env) n then
    let x ← next.expect .bytes Γ a ds
    if h : x.data? = some .bytes then
      match impl : builtin? n with
      | some op =>
        return .call n op impl #[x.code,.erased] .utf8 x.decls x.grows
          fun p view keep link => Utf8.decode which ok
            (link.general (by rcases which with rfl|rfl <;> decide) (by decide)
              (by rcases which with rfl|rfl <;> rfl)) (x.data h p view keep)
      | none => none
    else none
  else none

abbrev StringCheck (env : Decls) (n : Name) :=
  Thunk (Decidable (StringEq.check (context env) n = true))

structure StringChecks (env : Decls) where
  eq : StringCheck env ``instDecidableEqString := Thunk.mk fun _ => inferInstance
  decEq : StringCheck env ``String.decEq := Thunk.mk fun _ => inferInstance

def strEq (next : Lower env) (n : Name) (a b : Expr) (check : StringCheck env n) :
    Emitter env (.app (.app (.const n []) a) b) := fun Γ ds => do
  if let .isTrue ok := check.get then
    let x ← next.expect .utf8 Γ a ds
    let y ← next.expect .utf8 Γ b x.decls
    if h : x.data? = some .utf8 ∧ y.data? = some .utf8 then
      match impl : builtin? ``String.decEq with
      | some op =>
        return .call ``String.decEq op impl #[x.code,y.code] Integer.decision y.decls (x.grows.trans y.grows)
          fun p view keep link => .strEq (link.general (by intro h; cases h) (by decide) rfl)
            ok (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
      | none => none
    else none
  else none

def readByte {e : Expr} (next : Lower env) (a i : Expr)
    (rule : ∀ {p : Program} {Γ : List Slot} {j : Nat} {x y : Code},
      GeneralLink p j ``ByteArray.get 3 →
      NatCode (contextAt env p) p Γ x a .bytes → NatCode (contextAt env p) p Γ y i .nat →
      NatCode (contextAt env p) p Γ (.call j #[x,y,.erased]) e Bytes.byte) :
    Emitter env e := fun Γ ds => do
  let x ← next.expect .bytes Γ a ds
  let y ← next.expect .nat Γ i x.decls
  if h : x.data? = some .bytes ∧ y.data? = some .nat then
    match impl : builtin? ``ByteArray.get with
    | some op =>
      return .call ``ByteArray.get op impl #[x.code,y.code,.erased] Bytes.byte y.decls
        (x.grows.trans y.grows) fun p view keep link =>
          rule (link.general (by intro h; cases h) (by decide) rfl)
            (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
    | none => none
  else none

def selectBytes (next : Lower env) (e : Expr) (checks : StringChecks env := {}) :
    Option (Emitter env e) :=
  match e with
  | .app (.const ``String.ofList []) (.app (.const ``List.nil [u]) α) => some fun Γ ds => do
    match lookup : env.find? ``List.nil with
    | some (.ctorInfo info) =>
      let x ← constructor (Γ := Γ) (k := 1) (e := .app (.const ``List.nil [u]) α)
        next lookup [α] (fun _ => rfl) ds
      if ok : Utf8.checkNil (context env) ∧ x.data? = some (.record ``List.nil 0 .nil) then
        match impl : builtin? ``String.ofList with
        | some op =>
          return .call ``String.ofList op impl #[x.code] .utf8 x.decls x.grows
            fun p view keep link => Utf8.empty ok.1
              (link.general (by intro h; cases h) (by decide) rfl) (x.data ok.2 p view keep)
        | none => none
      else none
    | _ => none
  | .app (.app (.const ``String.decEq []) a) b => some (strEq next _ a b checks.decEq)
  | .app (.app (.const ``instDecidableEqString []) a) b => some (strEq next _ a b checks.eq)
  | .app (.app (.const ``String.fromUTF8 []) a) h => some (decode next _ a h (.inr rfl))
  | .app (.app (.const ``String.ofByteArray []) a) h => some (decode next _ a h (.inl rfl))
  | .app (.app (.app (.const ``String.getUTF8Byte []) a) i) _ => some fun Γ ds => do
    if ok : Utf8.checkGet (context env) then
      let x ← next.expect .utf8 Γ a ds
      let y ← next Γ i x.decls
      if h : x.data? = some .utf8 ∧ y.data? = some Utf8.pos then
        match impl : builtin? ``String.getUTF8Byte with
        | some op =>
          return .call ``String.getUTF8Byte op impl #[x.code,y.code,.erased] Bytes.byte y.decls
            (x.grows.trans y.grows) fun p view keep link =>
              Utf8.getCode ok (link.general (by intro h; cases h) (by decide) rfl)
                (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
        | none => none
      else none
    else none
  | .app (.const ``String.utf8ByteSize []) a => some fun Γ ds => do
    if ok : Utf8.checkSize (context env) then
      let x ← next.expect .utf8 Γ a ds
      if h : x.data? = some .utf8 then
        match impl : builtin? ``String.utf8ByteSize with
        | some op =>
          return .call ``String.utf8ByteSize op impl #[x.code] .nat x.decls x.grows
            fun p view keep link => Utf8.sizeCode ok (link.general (by intro h; cases h) (by decide) rfl)
              (x.data h p view keep)
        | none => none
      else none
    else none
  | .app (.const ``ByteArray.mk []) a => some fun Γ ds => do
    let x ← next Γ a ds
    match h : x.data? with
    | none => none
    | some ty =>
      let ⟨w⟩ ← Widen.into ty (.array Bytes.byte)
      if ok : Bytes.checkMk (context env) then
        match impl : builtin? ``ByteArray.mk with
        | some op =>
          return .call ``ByteArray.mk op impl #[x.code] .bytes x.decls x.grows
            fun p view keep link => Bytes.mk ok (w.code (x.data h p view keep))
              (link.general (by intro h; cases h) (by decide) rfl)
        | none => none
      else none
  | .app (.const ``ByteArray.data []) a => some fun Γ ds => do
    if ok : Bytes.checkData (context env) then
      let x ← next.expect .bytes Γ a ds
      if h : x.data? = some .bytes then
        return .scalar x.decls (.proj ``ByteArray 0 x.code) (.array Bytes.byte) x.grows
          fun p view keep => .bytesProj (.ofFields view) ok (x.data h p view keep)
      else none
    else none
  | .app (.const ``ByteArray.size []) a => some fun Γ ds => do
    if ok : Bytes.checkSize (context env) then
      let x ← next.expect .bytes Γ a ds
      if h : x.data? = some .bytes then
        match impl : builtin? ``ByteArray.size with
        | some op =>
          return .call ``ByteArray.size op impl #[x.code] .nat x.decls x.grows
            fun p view keep link => .bytesSize (link.general (by intro h; cases h) (by decide) rfl)
              ok (x.data h p view keep)
        | none => none
      else none
    else none
  | .app (.app (.app (.const ``ByteArray.get []) a) i) _ =>
    if ok : Bytes.checkGet (context env) then some (readByte next a i (Bytes.checked ok))
    else none
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [_,_,_]) _)
      _) _) _) (.const ``ByteArray.instGetElemNatUInt8LtSize [])) a) i) _ =>
    if ok : Bytes.checkGet (context env) ∧ Bytes.checkGetter (context env) then
      some (readByte next a i (Bytes.indexed ok.1 ok.2))
    else none
  | .app (.app (.const ``ByteArray.get! []) a) i => some fun _ ds => do
    if ok : Bytes.checkBang (context env) then
      match impl : builtin? ``ByteArray.get! with
      | some op =>
        let rule : BinaryRule env ``ByteArray.get! :=
          ⟨``ByteArray.get!,op,impl,.bytes,.nat,Bytes.byte,fun link =>
            Bytes.bangCode ok (link.general (by intro h; cases h) (by decide) rfl)⟩
        rule.emit next a i ds
      | none => none
    else none
  | .app (.app (.const ``ByteArray.getAsNat! []) a) i => some fun Γ ds => do
    if ok : Bytes.checkRead (context env) then
      let x ← next.expect .bytes Γ a ds
      let y ← next.expect .nat Γ i x.decls
      if h : x.data? = some .bytes ∧ y.data? = some .nat then
        match impl : builtin? ``ByteArray.getAsNat! with
        | some op =>
          return .call ``ByteArray.getAsNat! op impl #[x.code,y.code] .nat y.decls (x.grows.trans y.grows)
            fun p view keep link => .bytesGetAsNat (link.general (by intro h; cases h) (by decide) rfl)
              ok (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
        | none => none
      else none
    else none
  | .app (.const n []) a =>
    if n == ``String.toUTF8 || n == ``String.toByteArray then some fun Γ ds => do
      if ok : Bytes.checkString (context env) n then
        let x ← next.expect .utf8 Γ a ds
        if h : x.data? = some .utf8 then
          return .scalar x.decls (.proj ``String 0 x.code) .bytes x.grows
            fun p view keep => .strProj (.ofFields view) ok (x.data h p view keep)
        else none
      else none
    else none
  | _ => none

end Lean.Kernel.VM.Core
