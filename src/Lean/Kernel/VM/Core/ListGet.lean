/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.ListBang
import all Lean.Kernel.VM.Refinement.ListDefault
import all Lean.Kernel.VM.Refinement.ListGet
import all Lean.Kernel.VM.Refinement.ListGetCode
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.ArrayOps

/-! Emit direct list lookups for the standard instances. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {e : Expr}

theorem chunk {a b : ScalarType} (w : Widen a b) : Widen (.chunk a) (.chunk b) :=
  w.chunk

def withDefault {Γ : List Slot} {ds : DeclBuffer env}
    (elem : ScalarType) (w : Output env Γ e ds) :
    Option { ty // Widen (.chunk elem) (.chunk ty) ∧ ∀ p : Program, HasFields p →
      Extends w.decls (linked p) → NatCode (contextAt env p) p Γ w.code e ty } := do
  match kind : w.data? with
  | some other =>
    let ⟨ty,l,r⟩ ← Widen.common elem other
    return ⟨ty,chunk l,fun p view hp => r.code (w.data kind p view hp)⟩
  | none => none

-- Use the same layout as a source expression returning `none` or `some`.
def optionalResult (ty : ScalarType) : ScalarType :=
  .choice (.record ``Option.none 0 .nil) (.record ``Option.some 1 (.cons ty .nil))

theorem optionalLayout {ty : ScalarType} : Widen (.option ty) (optionalResult ty) := by
  intro c v t h
  rcases h with ⟨_,_,_,eq,_,ret,fields⟩ | why
  · cases fields with
    | none => exact .inl (.inl ⟨#[],eq,[],ret,.nil⟩)
    | @some x u cl item => exact .inr (.inl ⟨#[x],eq,[u],ret,.cons cl item .nil⟩)
  · exact .inl (.inr why)

theorem nilLookup {c : Refinement.Context} {p : Program} {Γ : List Slot} {i : Nat} {x y : Code}
    {a t b : Expr} {u : Level} {ty : ScalarType}
    (link : TernaryLink p i ListGet.read) (ok : ListGet.check c)
    (base : NatCode c p Γ x t (.emptyList ty)) (index : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call i #[.erased,x,y])
      (.app (.app (.app (.const ``List.get?Internal [u]) a) t) b) (.record ``Option.none 0 .nil) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (base.demand.sound limit slots d) (index.demand.sound limit slots d) ?_
  intro v i prev store hv hi
  rcases hv with ⟨vs,hv,us,ret,fields⟩|⟨why,he⟩
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    change v = .ctor ``List.nil 0 #[] at hv
    subst v
    rcases hi with ⟨n,he,small,hn⟩|⟨why,he⟩
    · change i = .nat n at he
      subst i
      rcases ListGet.read_eq n (v := .ctor ``List.nil 0 #[]) (xs := []) (r := none)
          (.plain .nil) with ⟨eq,available⟩|⟨why,eq⟩
      · rw [eq]
        have h := ListGet.lookup (ty := ty) (s := store) (xs := []) (rest := none)
          ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b)
          (.nil ret.gives) available hn (limit.bound small)
        rw [List.drop_nil] at h ⊢
        rcases h with ⟨_,_,_,eq,_,src,fs⟩|⟨_,eq⟩
        · cases fs with
          | none => exact .inl ⟨#[],rfl,[],src,.nil⟩
          | some => cases eq
        · cases eq
      · exact .inr ⟨why,eq⟩
    · change i = .stuck why at he
      subst i
      exact .inr ⟨_,rfl⟩
  · change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩

def optional (next : Lower env) (u : Level) (a t b : Expr) (ok : ListGet.check (context env))
    (prove : ∀ (p : Program) (ρ : Locals), Observes (contextAt env p) (ρ.read e)
      (ρ.read (.app (.app (.app (.const ``List.get?Internal [u]) a) t) b))) :
    Emitter env e := fun Γ ds => do
  let x ← next Γ t ds
  let ⟨ty,base⟩ ← x.list?
  let y ← next Γ b x.decls
  if index : y.data? = some .nat then
    let out := match x.result with
      | .data (.emptyList _) => ScalarType.record ``Option.none 0 .nil
      | _ => optionalResult ty
    return .call ``List.get?Internal (.ternary 6 fun _ => ListGet.read) rfl #[.erased,x.code,y.code]
      out y.decls (x.grows.trans y.grows) fun p view hp link => NatCode.expand (prove p) (by
        unfold out
        split
        · rename_i _ hx
          exact nilLookup ⟨link.bound,implements link⟩ ok
            (x.raw hx p view (y.grows.trans hp)) (y.data index p view hp)
        · exact optionalLayout.code (NatCode.listOpt ⟨link.bound,implements link⟩ ok
            (base p view (y.grows.trans hp)) (y.data index p view hp)))
  else none

def bang (next : Lower env) (u : Level) (a z t b : Expr) (ok : ListBang.check (context env)) :
    Emitter env (.app (.app (.app (.app (.const ``List.get!Internal [u]) a) z) t) b) :=
  fun Γ ds => do
    let x ← next Γ t ds
    let ⟨elem,base⟩ ← x.list?
    let y ← next Γ b x.decls
    let w ← next Γ (.proj ``Inhabited 0 z) y.decls
    let ⟨ty,l,r⟩ ← withDefault elem w
    if index : y.data? = some .nat then
      let i := w.decls.size
      let d := nativeDecl ``List.get?Internal (.ternary 6 fun _ => ListGet.read)
      let body := Code.cases ``Option (.call i #[.erased,x.code,y.code]) #[``Option.none,``Option.some]
        #[w.code,.var Γ.length]
      return .scalar (w.decls.push d) body ty
        (x.grows.trans (y.grows.trans (w.grows.trans (.push d)))) fun p view keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          have hp := (Extends.push d).trans keep
          refine NatCode.listBang (c := contextAt env p) (id := w.decls.size) ?_ ok (stuckFields view _)
            (l.code (base p view (y.grows.trans (w.grows.trans hp))))
            (y.data index p view (w.grows.trans hp))
            (r p view hp)
          refine ⟨lt, ?_⟩
          rw [atIndex]
          obtain ⟨_,_,eq⟩ := native_eq (n := ``List.get?Internal)
            (op := .ternary 6 fun _ => ListGet.read) rfl
          exact ⟨_,_,eq⟩
    else none

structure ListAccess (env : Decls) where
  fin : Thunk (Decidable (ArrayGet.listCheck (context env) = true)) := Thunk.mk fun _ => inferInstance
  opt : Thunk (Decidable (ListGet.check (context env) = true)) := Thunk.mk fun _ => inferInstance
  inst : Thunk (Decidable (ListGet.checker (context env) = true)) := Thunk.mk fun _ => inferInstance
  fallback : Thunk (Decidable (ListGet.checkDefault (context env) = true)) := Thunk.mk fun _ => inferInstance
  bang : Thunk (Decidable (ListBang.check (context env) = true)) := Thunk.mk fun _ => inferInstance
  bangInst : Thunk (Decidable
      (ArrayAccess.bang (context env) ``List.instGetElem?NatLtLength ``List.get!Internal = true)) :=
    Thunk.mk fun _ => inferInstance

def selectListGet (next : Lower env) (e : @& Expr)
    (checks : Thunk (ListAccess env) := Thunk.mk fun _ => {}) : Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.app (.const ``List.get [_]) _) t) b =>
    if let .isTrue ok := checks.get.fin.get then
      return fun Γ ds => do
        let x ← next Γ t ds
        let ⟨ty,base⟩ ← x.list?
        let y ← next Γ b x.decls
        if index : y.data? = some (.wrap Wrapper.fin .nat) then
          return .call ``List.get (.ternary 6 fun _ => ListGet.readFin) rfl #[.erased,x.code,y.code]
            ty y.decls (x.grows.trans y.grows) fun p view hp link =>
              .listGet ⟨link.bound,implements link⟩ ok (base p view (y.grows.trans hp)) (y.data index p view hp)
        else none
    else none
  | .app (.app (.app (.const ``List.get?Internal [u]) a) t) b =>
    if let .isTrue ok := checks.get.opt.get then
      return optional next u a t b ok fun _ _ _ h => h
    else none
  | .app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem? [_,_,_]) _)
      _) _) _) (.app (.const ``List.instGetElem?NatLtLength [u]) a)) t) b =>
    let .isTrue ok := checks.get.opt.get | none
    let .isTrue inst := checks.get.inst.get | none
    return optional next u a t b ok fun _ ρ _ h =>
      ListGet.dispatch inst (ρ.read_closed a) (ρ.read_closed t) h
  | .app (.app (.app (.app (.const ``List.getD [_]) _) t) b) z =>
    if let .isTrue ok := checks.get.fallback.get then
      return fun Γ ds => do
        let x ← next Γ t ds
        let ⟨elem,base⟩ ← x.list?
        let y ← next Γ b x.decls
        let w ← next Γ z y.decls
        let ⟨ty,l,r⟩ ← withDefault elem w
        if index : y.data? = some .nat then
          match impl : builtin? ``List.getD with
          | some op =>
            return .call ``List.getD op impl #[.erased,x.code,y.code,w.code] ty w.decls
              (x.grows.trans (y.grows.trans w.grows)) fun p view hp link =>
                .listGetD (link.general (by nofun) (by decide) rfl) ok
                  (l.code (base p view (y.grows.trans (w.grows.trans hp))))
                  (y.data index p view (w.grows.trans hp))
                  (r p view hp)
          | none => none
        else none
    else none
  | .app (.app (.app (.app (.const ``List.get!Internal [u]) a) z) t) b =>
    if let .isTrue ok := checks.get.bang.get then return bang next u a z t b ok
    else none
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem! [_,_,_]) _)
      _) _) _) (.app (.const ``List.instGetElem?NatLtLength [u]) a)) z) t) b =>
    let .isTrue ok := checks.get.bang.get | none
    let .isTrue inst := checks.get.bangInst.get | none
    return fun Γ ds => do
      let x ← bang next u a z t b ok Γ ds
      match kind : x.data? with
      | some ty => return .scalar x.decls x.code ty x.grows fun p view hp =>
          .listIndex inst (x.data kind p view hp)
      | none => none
  | _ => none

namespace ListSet
open Refinement.ListSet

theorem widen {a b : ScalarType} (plain : Bool) (w : Widen a b) :
    Widen (kind plain a) (kind plain b) := by
  cases plain
  · exact w.chunk
  · exact w.list

def select {env : Decls} (next : Lower env) (e : Expr) : Option (Emitter env e) :=
  match e with
  | .app (.app (.app (.app (.const ``List.set [_]) _) t) b) z => some fun Γ ds => do
    if ok : ListIndex.check (context env) .update then
      let x ← next Γ t ds
      let ⟨(plain,elem),hx⟩ ← view x.data?
      let y ← next Γ b x.decls
      let w ← next Γ z y.decls
      match hw : w.data? with
      | some other =>
        let ⟨ty,l,r⟩ ← Widen.common elem other
        if hy : y.data? = some .nat then
          let d : Decl := ⟨``List.set,3,7,0,.prim (.ternary 7 op),false⟩
          return .scalar (w.decls.push d) (.call w.decls.size #[x.code,y.code,w.code])
            (kind plain ty) (x.grows.trans (y.grows.trans (w.grows.trans (.push d)))) fun p fields hp => by
              obtain ⟨lt,atIndex⟩ := hp.last
              have prev := (Extends.push d).trans hp
              exact code ok ⟨lt,_,_,by rw [atIndex]⟩
                ((widen plain l).code (x.data hx p fields (y.grows.trans (w.grows.trans prev))))
                (y.data hy p fields (w.grows.trans prev))
                (r.code (w.data hw p fields prev))
        else none
      | none => none
    else none
  | _ => none

end ListSet

end Lean.Kernel.VM.Core
