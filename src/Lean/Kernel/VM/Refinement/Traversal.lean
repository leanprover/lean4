/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Relate the fused traversals to the list equations checked in the source environment. -/

namespace Lean.Kernel.VM.Refinement.TraversalRule
open Lean Derive Soundness
open ArrayOps (Spine)

variable {c : Context} {s : Store} {P Q : ValueRep c}
  {a b f t u : Spec.Term} {p q : Pattern} {x v cap : Value}
  {xs : List Value} {r : Option Value} {F : Value → Value}

-- The input representation may be a packed chunk with an unknown tail.
-- The output is a linked list and may also stop at a blocked cell.
def Cells (Q : ValueRep c) (v : Value) (t : Spec.Term) : Prop :=
  ∃ xs r, Chunk.Layout v xs r ∧ ∀ s,
    Spine c.model (fun x z => Q.holds (x,s) z) xs r t

theorem Cells.nil (g : Gives (Soundness.call c.model t []) (.ctor ``List.nil [])) :
    Cells Q (.ctor ``List.nil 0 #[]) t :=
  ⟨[],none,.nil,fun _ => .nil g⟩

theorem Cells.blocked {ty : ScalarType} {why : Name} :
    Cells (ty.rep c) (.stuck why) t :=
  ⟨[],_,.blocked _,fun s => .more (ty.stuck c s why t) (fun _ h => h)⟩

theorem Cells.cons (item : ∀ s, Q.holds (x,s) u)
    (hu : Closed u) {w : Spec.Term} (hw : Closed w)
    (hg : Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,w]))
    (tail : Cells Q v w) : Cells Q (.ctor ``List.cons 1 #[x,v]) t := by
  obtain ⟨xs,r,layout,spine⟩ := tail
  exact ⟨_,r,.cons rfl layout,fun s => .cons (item s) hu hw hg (spine s)⟩

def Output (Q : ValueRep c) (acc : List Value) (v : Value) (t : Spec.Term) : Prop :=
  (∃ w, v = Selector.finish acc w ∧ Cells Q w t) ∨ ∃ why, v = .stuck why

theorem Output.done (h : Output Q [] v t) :
    (ChunkRep Q).holds (v,s) t :=
  h.imp_left fun ⟨_,e,g⟩ => e.symm ▸ g

theorem Output.cons {acc : List Value} (item : ∀ s, Q.holds (x,s) u)
    (hu : Closed u) {w : Spec.Term} (hw : Closed w)
    (hg : Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,w]))
    (tail : Output Q (x::acc) v w) : Output Q acc v t :=
  tail.imp_left fun ⟨r,eq,h⟩ => ⟨.ctor ``List.cons 1 #[x,r],eq,Cells.cons item hu hw hg h⟩

theorem Output.lift {acc : List Value} (h : Output Q acc v u)
    (red : ArrayOps.Reduces c.model t u) : Output Q acc v t :=
  h.imp_left fun ⟨r,eq,xs,tail,l,sp⟩ => ⟨r,eq,xs,tail,l,fun s => (sp s).lift red⟩

theorem closedSlots (ca : Closed a) (cb : Closed b) (cf : Closed f) (ct : Closed t) :
    ∀ i, Closed (slots a b f a t .stuck .stuck .stuck i) :=
  slots_closed (x := .stuck) (t := .stuck) ca cb cf ca ct (fun _ _ => rfl) (fun _ _ => rfl)

theorem readNil (ct : Closed t) (ca : Closed a) (cb : Closed b) (cf : Closed f)
    (hg : Gives (Soundness.call c.model t []) (.ctor ``List.nil []))
    {n : Name} (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor n [])) :
    Gives (Soundness.call c.model (fill (slots a b f a t) q) []) (.ctor n []) := by
  refine run_ok (closedSlots ca cb cf ct) ?_ nil ⟨0,fun _ _ => rfl⟩
  intro k hk
  simp only [List.mem_singleton] at hk
  subst k
  exact ⟨_,hg,fun _ => rfl⟩

def Callback (P Q : ValueRep c) (s : Store) (F : Value → Value) (f : Spec.Term) :=
  ∀ x u, Closed u → P.holds (x,s) u → ∀ s', Q.holds (F x,s') (.app f u)

theorem copy {ty : ScalarType}
    (spec : LoopSpec c.model .map p) (ca : Closed a) (cb : Closed b) (cf : Closed f)
    (ok : Callback P (ty.rep c) s F f) (ct : Closed t) (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => P.holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q =
      some (.ctor ``List.cons [.app (.hole 2) (.hole 5),tailPattern .map p]))
    (fresh : ∀ x y, fill (slots a b f a t x y) q = fill (slots a b f a t) q)
    (fuel : Nat) (acc : List Value) :
    Output (ty.rep c) acc (Selector.copy F (.ctor ``List.nil 0 #[]) (fuel+1) fuel v acc)
      (fill (slots a b f a t) q) := by
  induction fuel generalizing t v xs r q acc with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inl ⟨.stuck why,rfl,.blocked⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨_,rfl,.nil (readNil ct ca cb cf g nil)⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        have tail := ih hw suffix rest spec.nil spec.cons (fun _ _ => spec.fresh ..) (F x :: acc)
        rw [← fresh u w, Selector.copy, head]
        have h := run_ok (slots_closed ca cb cf ca ct hu hw)
          (ctx := c.model)
          (v := .ctor ``List.cons [.app f u,fill (slots a b f a t u w) (tailPattern .map p)])
          (by
            intro i hi
            simp only [List.mem_singleton] at hi
            subst i
            exact ⟨_,hg,fun _ => rfl⟩) cons ⟨0,fun _ _ => rfl⟩
        rw [tailPattern_eq spec] at h
        have app : Closed (.app f u) := fun x d => by rw [Spec.subst,cf,hu]
        exact Output.cons (ok x u hu hv) app (fill_closed (closedSlots ca cb cf hw) spec.closed) h tail

theorem map {ty : ScalarType} (det : Loop.detect? c.env c.limit ``List.map 2 = some .map)
    (ca : Closed a) (cb : Closed b) (cf : Closed f) (ct : Closed t)
    (ok : Callback P (ty.rep c) s F f) (src : (ChunkRep P).holds (v,s) t) (fuel : Nat) :
    (ChunkRep (ty.rep c)).holds (Selector.copy F (.ctor ``List.nil 0 #[]) (fuel+1) fuel v [],s)
      (apps (.const ``List.map 2) [a,b,f,t]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · obtain ⟨_,p,spec,nil,cons,_⟩ := detect_ok (ctx := c.model) det
    exact (copy spec ca cb cf ok ct layout (sp s) nil cons (fun _ _ => rfl) fuel []).done
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

theorem predFacts {w : Spec.Term} {b : Bool} (a : Spec.Term)
    (hg : Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,w]))
    (ret : Returns c (.app f u) [] (boolHead b)) :
    holds c.model (slots a a f a t u w) (Loop.predCase b) := by
  intro i hi
  simp [Loop.predCase] at hi
  rcases hi with rfl|rfl
  · exact ⟨_,hg,fun _ => rfl⟩
  · exact ⟨_,ret.unapp.gives,fun _ => rfl⟩

theorem anyCore {fn : Traversal.Binary}
    (spec : LoopSpec c.model .any p) (ca : Closed a) (cf : Closed f)
    (ok : Callback P (BoolRep c) s (fn cap) f) (ct : Closed t)
    (layout : Chunk.Layout v xs r) (sp : Spine c.model (fun x z => P.holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``Bool.false []))
    (cons : Derive.run c.env c.limit (Loop.predCase false) q = some (.jump (tailPattern .any p)))
    (done : Derive.run c.env c.limit (Loop.predCase true) q = some (.ctor ``Bool.true []))
    (fresh : ∀ x y, fill (slots a a f a t x y) q = fill (slots a a f a t) q)
    (fuel : Nat) :
    (BoolRep c).holds (Traversal.any fn cap fuel v,s) (fill (slots a a f a t) q) := by
  induction fuel generalizing t v xs r q with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨false,rfl,Returns.of_gives (readNil ct ca ca cf g nil)⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [← fresh u w, Traversal.any, head]
        simp only [show #[x,tail][0]! = x from rfl,show #[x,tail][1]! = tail from rfl]
        obtain ⟨b,eq,ret⟩|⟨why,eq⟩ := ok x u hu hv s
        case inr =>
          change fn cap x = .stuck why at eq
          rw [eq]
          exact .inr ⟨_,rfl⟩
        change fn cap x = .bool b at eq
        rw [eq]
        have known := predFacts a hg ret
        have use := slots_closed ca ca cf ca ct hu hw
        cases b with
        | true => exact .inl ⟨true,rfl,Returns.of_gives (run_ok use known done ⟨0,fun _ _ => rfl⟩)⟩
        | false =>
          have recOK := ih hw suffix rest spec.nil spec.cons (spec.other rfl) (fun _ _ => spec.fresh ..)
          refine recOK.imp_left ?_
          rintro ⟨b,hb,out⟩
          refine ⟨b,hb,Returns.of_gives (run_ok use known cons ?_)⟩
          simp only [job, tailPattern_eq spec]
          exact out.gives

theorem any {fn : Traversal.Binary}
    (det : Loop.detect? c.env c.limit ``List.any 1 = some .any)
    (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : Callback P (BoolRep c) s (fn cap) f) (src : (ChunkRep P).holds (v,s) t)
    (fuel : Nat) :
    (BoolRep c).holds (Traversal.any fn cap fuel v,s) (apps (.const ``List.any 1) [a,t,f]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · obtain ⟨_,p,spec,nil,cons,_,done,_⟩ := detect_ok (ctx := c.model) det
    exact anyCore spec ca cf ok ct layout (sp s) nil cons (done rfl) (fun _ _ => rfl) fuel
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

theorem filterCore {ty : ScalarType} {fn : Traversal.Binary}
    (spec : LoopSpec c.model .filter p) (ca : Closed a) (cf : Closed f)
    (ok : Callback (ty.rep c) (BoolRep c) s (fn cap) f) (ct : Closed t)
    (layout : Chunk.Layout v xs r) (sp : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (keep : Derive.run c.env c.limit (Loop.predCase true) q =
      some (.ctor ``List.cons [.hole 5,tailPattern .filter p]))
    (skip : Derive.run c.env c.limit (Loop.predCase false) q = some (.jump (tailPattern .filter p)))
    (fresh : ∀ x y, fill (slots a a f a t x y) q = fill (slots a a f a t) q)
    (fuel : Nat) (acc : List Value) :
    Output (ty.rep c) acc (Traversal.collect (Traversal.keep fn) cap fuel v acc)
      (fill (slots a a f a t) q) := by
  induction fuel generalizing t v xs r q acc with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inl ⟨_,rfl,.blocked⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨_,rfl,.nil (readNil ct ca ca cf g nil)⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [← fresh u w, Traversal.collect, head]
        simp only [show #[x,tail][0]! = x from rfl,show #[x,tail][1]! = tail from rfl, Traversal.keep]
        obtain ⟨b,eq,ret⟩|⟨why,eq⟩ := ok x u hu hv s
        case inr =>
          change fn cap x = .stuck why at eq
          rw [eq]
          exact .inl ⟨_,rfl,.blocked⟩
        change fn cap x = .bool b at eq
        rw [eq]
        have known := predFacts a hg ret
        have use := slots_closed ca ca cf ca ct hu hw
        have recOK := ih hw suffix rest spec.nil spec.cons (spec.other rfl) (fun _ _ => spec.fresh ..)
        cases b with
        | false =>
          refine Output.lift (recOK acc) ?_
          intro value h
          apply run_ok use known skip
          simp only [job,tailPattern_eq spec]
          exact h
        | true =>
          have step := run_ok use known keep
            (v := .ctor ``List.cons [u,fill (slots a a f a t u w) (tailPattern .filter p)])
            ⟨0,fun _ _ => rfl⟩
          rw [tailPattern_eq spec] at step
          exact Output.cons (ScalarType.restate hv) hu
            (fill_closed (closedSlots ca ca cf hw) spec.closed) step (recOK (x::acc))

theorem filter {ty : ScalarType} {fn : Traversal.Binary}
    (det : Loop.detect? c.env c.limit ``List.filter 1 = some .filter)
    (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : Callback (ty.rep c) (BoolRep c) s (fn cap) f)
    (src : (ChunkRep (ty.rep c)).holds (v,s) t) (fuel : Nat) :
    (ChunkRep (ty.rep c)).holds (Traversal.collect (Traversal.keep fn) cap fuel v [],s)
      (apps (.const ``List.filter 1) [a,f,t]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · obtain ⟨_,p,spec,nil,keep,_,skip,_⟩ := detect_ok (ctx := c.model) det
    exact (filterCore spec ca cf ok ct layout (sp s) nil keep (skip rfl) (fun _ _ => rfl) fuel []).done
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

theorem collect {ty : ScalarType} {fn : Traversal.Binary}
    (spec : LoopSpec c.model .filterMap p) (ca : Closed a) (cb : Closed b) (cf : Closed f)
    (ok : Callback P (OptionRep (ty.rep c)) s (fn cap) f) (ct : Closed t)
    (layout : Chunk.Layout v xs r) (sp : Spine c.model (fun x z => P.holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (keep : Derive.run c.env c.limit Loop.filterMap.consCase q =
      some (.ctor ``List.cons [.hole 7,tailPattern .filterMap p]))
    (skip : Derive.run c.env c.limit Loop.skipCase q = some (.jump (tailPattern .filterMap p)))
    (fresh : ∀ x y v, fill (slots a b f a t x y v) q = fill (slots a b f a t) q)
    (fuel : Nat) (acc : List Value) :
    Output (ty.rep c) acc (Traversal.collect fn cap fuel v acc) (fill (slots a b f a t) q) := by
  induction fuel generalizing t v xs r q acc with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inl ⟨_,rfl,.blocked⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨_,rfl,.nil (readNil ct ca cb cf g nil)⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [Traversal.collect, head]
        simp only [show #[x,tail][0]! = x from rfl,show #[x,tail][1]! = tail from rfl]
        obtain ⟨n,k,vs,eq,us,ret,fields⟩|⟨why,eq⟩ := ok x u hu hv s
        case inr =>
          change fn cap x = .stuck why at eq
          rw [eq]
          exact .inl ⟨_,rfl,.blocked⟩
        change fn cap x = .ctor n k vs at eq
        rw [eq]
        have recOK := ih hw suffix rest spec.nil spec.cons (spec.skip rfl) (fun _ _ _ => spec.fresh ..)
        cases fields with
        | none =>
          rw [← fresh u w .stuck]
          refine Output.lift (recOK acc) ?_
          intro value h
          apply run_ok (slots_closed ca cb cf ca ct hu hw) _ skip
          · simp only [job,tailPattern_eq spec]
            exact h
          · intro i hi
            simp [Loop.skipCase] at hi
            rcases hi with rfl|rfl
            · exact ⟨_,hg,fun _ => rfl⟩
            · exact ⟨_,ret.unapp.gives,fun _ => rfl⟩
        | @some y z hz item =>
          rw [← fresh u w z]
          have known : holds c.model (slots a b f a t u w z) Loop.filterMap.consCase := by
            intro i hi
            simp [Loop.consCase] at hi
            rcases hi with rfl|rfl
            · exact ⟨_,hg,fun _ => rfl⟩
            · exact ⟨_,ret.unapp.gives,fun _ => rfl⟩
          have step := run_ok (slots_closed ca cb cf ca ct hu hw z hz) known keep
            (v := .ctor ``List.cons [z,fill (slots a b f a t u w z) (tailPattern .filterMap p)])
            ⟨0,fun _ _ => rfl⟩
          rw [tailPattern_eq spec] at step
          exact Output.cons item hz (fill_closed (closedSlots ca cb cf hw) spec.closed) step
            (recOK (y::acc))

theorem filterMap {ty : ScalarType} {fn : Traversal.Binary}
    (det : Loop.detect? c.env c.limit ``List.filterMap 2 = some .filterMap)
    (ca : Closed a) (cb : Closed b) (cf : Closed f) (ct : Closed t)
    (ok : Callback P (OptionRep (ty.rep c)) s (fn cap) f)
    (src : (ChunkRep P).holds (v,s) t) (fuel : Nat) :
    (ChunkRep (ty.rep c)).holds (Traversal.collect fn cap fuel v [],s)
      (apps (.const ``List.filterMap 2) [a,b,f,t]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · obtain ⟨_,p,spec,nil,keep,_,_,skip⟩ := detect_ok (ctx := c.model) det
    exact (collect spec ca cb cf ok ct layout (sp s) nil keep (skip rfl) (fun _ _ _ => rfl) fuel []).done
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

theorem foldAux {α : Type} {combine : Traversal.Binary}
    {Inv Post : α → Value → Spec.Term → Prop}
    (onStuck : ∀ σ why t, Post σ (.stuck why) t)
    (onNil : ∀ {σ acc t}, Closed t → Inv σ acc t →
      Gives (Soundness.call c.model t []) (.ctor ``List.nil []) → Post σ acc t)
    (onCons : ∀ {σ acc x t u w}, Closed t → Closed u → Closed w → Inv σ acc t →
      (NatRep c).holds (x,s) u →
      Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,w]) →
      (∃ why, Traversal.combineStep combine acc x = .stuck why) ∨
      ∃ σ', Inv σ' (Traversal.combineStep combine acc x) w ∧ ∀ res, Post σ' res w → Post σ res t)
    {σ : α} {acc : Value} (ct : Closed t) (inv : Inv σ acc t)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (NatRep c).holds (x,s) z) xs r t)
    (fuel : Nat) :
    Post σ (Traversal.fold combine fuel acc v) t := by
  induction fuel generalizing σ acc t v xs r with
  | zero => exact onStuck _ _ _
  | succ k ih =>
    cases layout with
    | blocked why => exact onStuck _ _ _
    | nil =>
      cases sp with
      | nil g => exact onNil ct inv g
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [Traversal.fold, head]
        simp only [show #[x,tail][0]! = x from rfl, show #[x,tail][1]! = tail from rfl]
        rcases onCons ct hu hw inv hv hg with ⟨why, hstuck⟩ | ⟨σ', inv', lift⟩
        · rw [hstuck]
          obtain ⟨reason, eq⟩ := Traversal.fold_stuck combine k why tail
          rw [eq]
          exact onStuck _ _ _
        · exact lift _ (ih hw inv' suffix rest)

end Lean.Kernel.VM.Refinement.TraversalRule
