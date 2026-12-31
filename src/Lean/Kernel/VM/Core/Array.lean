/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.Inhabited
import all Lean.Kernel.VM.Refinement.ArrayExtract
import all Lean.Kernel.VM.Refinement.ExtractCode
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.ArrayUpdate
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.ArrayOps

/-! Emit a primitive array operation from the compiled operands and declaration checks. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds es : DeclBuffer env}
  {x : Code} {e : Expr} {ty : ScalarType}

def Input (env : Decls) (Γ : List Slot) (ds : DeclBuffer env)
    (x : Code) (e : Expr) (ty : ScalarType) : Prop :=
  ∀ p : Program, HasFields p → Extends ds (linked p) → NatCode (contextAt env p) p Γ x e ty

theorem input (ok : ∀ p : Program, HasFields p → Extends ds (linked p) →
    Parameter (contextAt env p) p Γ x e (.value ty)) : Input env Γ ds x e ty :=
  fun p view h => ⟨(ok p view h).sound⟩

theorem earlier (grows : Extends ds es) (ok : Input env Γ ds x e ty) :
    Input env Γ es x e ty :=
  fun p view h => ok p view (grows.trans h)

theorem widenInput {t : ScalarType} (w : Widen ty t) (h : Input env Γ ds x e ty) :
    Input env Γ ds x e t :=
  fun p view keep => w.code (h p view keep)

-- A write or a default can introduce a constructor absent from the array.
def withElement (ty : ScalarType) (w : Output env Γ e ds) :
    Option { t // Widen ty t ∧ Input env Γ w.decls w.code e t } := do
  match h : w.data? with
  | some elem =>
    let ⟨t,a,b⟩ ← Widen.common ty elem
    return ⟨t,a,widenInput b (w.data h)⟩
  | none => none

def withDefault (ty : ScalarType) (w : Output env Γ e ds) :
    Option { t // Widen ty t ∧ Input env Γ w.decls w.code e t.inhabited } := do
  match same : w.data? with
  | some (.record ``Inhabited.mk 0 (.cons base .nil)) =>
    let ⟨t,a,b⟩ ← Widen.common ty base
    let h : Widen base.inhabited t.inhabited :=
      Widen.record (Widen.cons b fun _ _ _ h => h)
    return ⟨t,a,widenInput h (w.data same)⟩
  | _ => none

def emitArray (name : Name) (args : Array Code) (ty : ScalarType)
    (table : DeclBuffer env) (grows : Extends ds table)
    (step : ArrayInstruction (context env) (Input env Γ table) name args e ty) :
    Option (Output env Γ e ds) :=
  match h : builtin? name with
  | none => none
  | some op => some (.call name op h args ty table grows fun p view hp link =>
    step.sound (program := some p) link (fun ok => ok p view hp))

def lowerEmpty (name : Name) (u : Level) (a : Expr) (ds : DeclBuffer env)
    (which : name = ``Array.empty ∨ name = ``Array.mkArray0) :
    Option (Output env Γ (.app (.const name [u]) a) ds) := do
  if ok : Slice.checkEmpty (context env) (.app (.const name 1) (.hole 0)) then
    match h : builtin? name with
    | some op =>
      let (layouts,ty) := elementType env Γ a ds.layouts
      return .call name op h #[.erased] (.array ty) {ds with layouts} .refl
        fun p _ _ link => .empty (link.general
          (by rcases which with rfl|rfl <;> intro h <;> cases h) (by decide)
          (by rcases which with rfl|rfl <;> rfl)) which ok
    | none => none
  else none

def lowerCapacity (name : Name) (u : Level) (a b : Expr) (ds : DeclBuffer env)
    (which : name = ``Array.emptyWithCapacity ∨ name = ``Array.mkEmpty) :
    Option (Output env Γ (.app (.app (.const name [u]) a) b) ds) := do
  if ok : Slice.checkEmpty (context env) (ArrayOps.head name) then
    match h : builtin? name with
    | some op =>
      let (layouts,ty) := elementType env Γ a ds.layouts
      return .call name op h #[.erased,.erased] (.array ty) {ds with layouts} .refl
        fun p _ _ link => .capacity (link.general
          (by rcases which with rfl|rfl <;> intro h <;> cases h) (by decide)
          (by rcases which with rfl|rfl <;> rfl)) which ok
    | none => none
  else none

-- Array.size uses List.length. Share its checked equations with list operations
-- and with reads whose bounds checks use Array.size.
def ListChecks.arraySize (checks : ListChecks env) :
    Decidable (ArrayEdit.checkSize (context env) = true) := by
  unfold ArrayEdit.checkSize
  split
  · rw [Bool.and_eq_true, decide_eq_true_eq]
    letI := checks.length.get
    infer_instance
  · infer_instance

def ListChecks.arrayDefault (checks : ListChecks env) :
    Decidable (ArrayDefault.check (context env) ``Array.getD = true) := by
  letI := checks.arraySize
  unfold ArrayDefault.check
  rw [Bool.and_eq_true, Bool.and_eq_true]
  infer_instance

def ListChecks.arrayBang (checks : ListChecks env) :
    Decidable (ArrayDefault.checkBang (context env) ``Array.get!Internal = true) := by
  letI := checks.arrayDefault
  unfold ArrayDefault.checkBang
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  infer_instance

def selectArray (recur : Lower env) (e : Expr) (checks : ListChecks env := {}) : Option (Emitter env e) :=
  match e with
  | .app (.const ``Array.empty [u]) a => some fun _ ds => lowerEmpty _ u a ds (.inl rfl)
  | .app (.const ``Array.mkArray0 [u]) a => some fun _ ds => lowerEmpty _ u a ds (.inr rfl)
  | .app (.app (.const ``Array.emptyWithCapacity [u]) a) b => some fun _ ds => lowerCapacity _ u a b ds (.inl rfl)
  | .app (.app (.const ``Array.mkEmpty [u]) a) b => some fun _ ds => lowerCapacity _ u a b ds (.inr rfl)
  | .app (.app (.app (.app (.const ``Array.extract [_]) _) t) b) z => some fun Γ ds => do
    if ok : Slice.check (context env) ``Array.extract then
      let ⟨ds,x,.data (.array ty),gx,hx⟩ ← recur Γ t ds | none
      let ⟨ds,y,.data .nat,gy,hy⟩ ← recur Γ b ds | none
      let ⟨ds,w,.data .nat,gw,hw⟩ ← recur Γ z ds | none
      match op : builtin? ``Array.extract with
      | some prim =>
        return .call ``Array.extract prim op #[.erased,x,y,w] (.array ty) ds (gx.trans (gy.trans gw))
          fun p view keep link => .extract (link.general (by intro h; cases h) (by decide) rfl) ok
            ⟨(hx p view (gy.trans (gw.trans keep))).sound⟩ ⟨(hy p view (gw.trans keep)).sound⟩
            ⟨(hw p view keep).sound⟩
      | none => none
    else none
  | .app (.app (.app (.const ``Array.replicate [_]) _) b) z => some fun Γ ds => do
    if ok : ArrayEdit.check (context env) ``Array.replicate .replicate then
      let ⟨ds, x, .data .nat, gx, hx⟩ ← recur Γ b ds | none
      let y ← recur Γ z ds
      match h : y.data? with
      | some ty =>
        emitArray ``Array.replicate #[.erased,x,y.code] (.array ty) y.decls (gx.trans y.grows)
          (.replicate ok (earlier y.grows (input hx)) (y.data h))
      | none => none
    else none
  | .app (.app (.app (.const ``Array.push [_]) _) t) z => some fun Γ ds => do
    if ok : ArrayEdit.check (context env) ``Array.push .push then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      let y ← recur Γ z ds
      let ⟨out,a,elem⟩ ← withElement ty y
      emitArray ``Array.push #[.erased,x,y.code] (.array out) y.decls (gx.trans y.grows)
        (.push ok (widenInput a.array (earlier y.grows (input hx))) elem)
    else none
  | .app (.app (.const ``Array.pop [_]) _) t => some fun Γ ds => do
    if ok : ArrayEdit.check (context env) ``Array.pop .pop then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      emitArray ``Array.pop #[.erased,x] (.array ty) ds gx (.pop ok (input hx))
    else none
  | .app (.app (.const ``Array.size [_]) _) t => some fun Γ ds => do
    if let .isTrue ok := checks.arraySize then
      let ⟨ds, x, .data (.array _), gx, hx⟩ ← recur Γ t ds | none
      emitArray ``Array.size #[.erased,x] .nat ds gx (.size ok (input hx))
    else none
  | .app (.app (.const ``Array.toList [_]) _) t => some fun Γ ds => do
    if ok : ArrayOps.toList (context env).model then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      emitArray ``Array.toList #[.erased,x] (.list ty) ds gx (.toList ok (input hx))
    else none
  | .app (.app (.const n [_]) _) t => do
    if which : n = ``Array.mk ∨ n = ``List.toArray then return fun Γ ds => do
      if ok : Packed.checkArray (context env) n then
        let x ← recur Γ t ds
        let ⟨ty,base⟩ ← x.list?
        emitArray n #[.erased,x.code] (.array ty) x.decls x.grows (.toArray which ok base)
      else none
    else none
  | .app (.app (.app (.app (.const ``Array.getInternal [_]) _) t) b) _ => some fun Γ ds => do
    if ok : ArrayGet.check (context env) ``Array.getInternal then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
      emitArray ``Array.getInternal #[.erased,x,y,.erased] ty ds (gx.trans gy)
        (.read ok (earlier gy (input hx)) (input hy))
    else none
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [_,_,_]) _)
      _) _) _) (.app (.const ``Array.instGetElemNatLtSize [_]) _)) t) b) _ => some fun Γ ds => do
    if ok : ArrayAccess.array (context env) ``Array.instGetElemNatLtSize then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
      emitArray ``Array.getInternal #[.erased,x,y,.erased] ty ds (gx.trans gy)
        (.elem ok (earlier gy (input hx)) (input hy))
    else none
  | .app (.app (.app (.app (.const ``Array.getD [_]) _) t) b) z => some fun Γ ds => do
    if let .isTrue ok := checks.arrayDefault then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
      let w ← recur Γ z ds
      let ⟨out,a,elem⟩ ← withElement ty w
      emitArray ``Array.getD #[.erased,x,y,w.code] out w.decls (gx.trans (gy.trans w.grows))
        (.getD ok (widenInput a.array (earlier (gy.trans w.grows) (input hx)))
          (earlier w.grows (input hy)) elem)
    else none
  | .app (.app (.app (.app (.const ``Array.get!Internal [_]) _) z) t) b => some fun Γ ds => do
    if let .isTrue ok := checks.arrayBang then
      let w ← recur Γ z ds
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t w.decls | none
      let ⟨out,a,inst⟩ ← withDefault ty w
      let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
      emitArray ``Array.get!Internal #[.erased,w.code,x,y] out ds (w.grows.trans (gx.trans gy))
        (.getBang ok (earlier (gx.trans gy) inst) (widenInput a.array (earlier gy (input hx))) (input hy))
    else none
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem! [_,_,_]) _)
      _) _) _) (.app (.const ``Array.instGetElem?NatLtSize [_]) _)) z) t) b => some fun Γ ds => do
    if let .isTrue ok := checks.arrayBang then
      if view : ArrayAccess.bang (context env) ``Array.instGetElem?NatLtSize then
        let w ← recur Γ z ds
        let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t w.decls | none
        let ⟨out,a,inst⟩ ← withDefault ty w
        let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
        emitArray ``Array.get!Internal #[.erased,w.code,x,y] out ds (w.grows.trans (gx.trans gy))
          (.elemBang ok view (earlier (gx.trans gy) inst) (widenInput a.array (earlier gy (input hx))) (input hy))
      else none
    else none
  | .app (.app (.app (.app (.app (.const ``Array.set [_]) _) t) b) z) _ => some fun Γ ds => do
    if ok : ArrayEdit.check (context env) ``Array.set .set then
      let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
      let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
      let w ← recur Γ z ds
      let ⟨out,a,elem⟩ ← withElement ty w
      emitArray ``Array.set #[.erased,x,y,w.code,.erased] (.array out) w.decls (gx.trans (gy.trans w.grows))
        (.set ok (widenInput a.array (earlier (gy.trans w.grows) (input hx)))
          (earlier w.grows (input hy)) elem)
    else none
  | .app (.app (.app (.app (.const n [_]) _) t) b) z => do
    if which : n = ``Array.set! ∨ n = ``Array.setIfInBounds then return fun Γ ds => do
      if ok : Update.check (context env) n then
        let ⟨ds, x, .data (.array ty), gx, hx⟩ ← recur Γ t ds | none
        let ⟨ds, y, .data .nat, gy, hy⟩ ← recur Γ b ds | none
        let w ← recur Γ z ds
        let ⟨out,a,elem⟩ ← withElement ty w
        emitArray n #[.erased,x,y,w.code] (.array out) w.decls (gx.trans (gy.trans w.grows))
          (.update which ok (widenInput a.array (earlier (gy.trans w.grows) (input hx)))
            (earlier w.grows (input hy)) elem)
      else none
    else none
  | _ => none

end Lean.Kernel.VM.Core
