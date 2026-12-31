/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListBang
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.Symbolic

/-! List.set traverses the prefix through the modified cell and shares the remaining tail. -/

namespace Lean.Kernel.VM.Core.ListSet
open Lean Derive Refinement
open Soundness (Closed slots fill)
open ArrayOps (Spine)

variable {a t b z : Spec.Term} {x : Value}

theorem update {cx : Refinement.Context} {ty : ScalarType} {s : Store}
    {xs : List Value} {n : Nat} {r : Option Value} (ok : ListIndex.check cx .update)
    (h : Spine cx.model (fun x u => (ty.rep cx).holds (x,s) u) xs r t)
    (ha : Closed a) (ht : Closed t) (hb : Closed b) (hz : Closed z)
    (hx : (ty.rep cx).holds (x,s) z) (hn : Returns cx b [] (.nat n)) (small : numBytes n ≤ cx.limit)
    (endOrHit : n < xs.length ∨ r = none) :
    Spine cx.model (fun x u => (ty.rep cx).holds (x,s) u)
      (xs.set n x) r (fill (slots a a b z t) (ArrayOps.start .set)) := by
  apply ListIndex.lookup (ty := ty) (s := s) (deflt := x) ok ha ht hb hz h _
    (fun _ => hx) (by intro h; contradiction) hn small
  intro he
  exact endOrHit.resolve_left (by simpa using List.drop_eq_nil_iff.mp he)

def cons (head tail : Value) := Value.ctor ``List.cons 1 #[head,tail]

def prepend (acc : List Value) (tail : Value) :=
  acc.foldl (fun tail head => cons head tail) tail

def modify : Nat → Value → Nat → Value → List Value → Value
  | 0, _, _, _, _ => .stuck ``List.set
  | fuel+1, v, n, x, acc =>
    match v.consView with
    | .ctor ``List.nil .. => prepend acc v
    | .ctor ``List.cons _ fields =>
      match n with
      | 0 => prepend acc (cons x fields[1]!)
      | k+1 => modify fuel fields[1]! k x (fields[0]! :: acc)
    | _ => .stuck ``List.set

theorem modify_eq {v : Value} {r : Option Value} (h : Chunk.Layout v xs r)
    (fuel n : Nat) (x : Value) (acc : List Value) :
    (∃ w, modify fuel v n x acc = prepend acc w ∧ Chunk.Layout w (xs.set n x) r ∧
      (v = packList xs → w = packList (xs.set n x)) ∧ (n < xs.length ∨ r = none)) ∨
    ∃ reason, modify fuel v n x acc = .stuck reason := by
  induction h generalizing n fuel acc with
  | nil =>
    cases fuel with
    | zero => exact .inr ⟨_,rfl⟩
    | succ k => exact .inl ⟨_,rfl,.nil,fun _ => rfl,.inr rfl⟩
  | blocked why => cases fuel <;> exact .inr ⟨_,rfl⟩
  | @cons a as v tail r head rest ih =>
    cases fuel with
    | zero => exact .inr ⟨_,rfl⟩
    | succ k =>
      have same : v = packList (a::as) → tail = packList as := by
        intro eq
        rw [eq] at head
        change Value.ctor _ _ #[a,packList as] = Value.ctor _ _ #[a,tail] at head
        simpa using head.symm
      rw [modify,head]
      cases n with
      | zero =>
        refine .inl ⟨cons x tail,rfl,.cons rfl rest,?_,.inl (Nat.zero_lt_succ _)⟩
        intro eq
        rw [same eq]
        rfl
      | succ n =>
        rcases ih k n (a::acc) with ⟨w,eq,valid,full,bound⟩ | why
        · refine .inl ⟨cons a w,eq,.cons rfl valid,?_,bound.imp_left (Nat.succ_lt_succ ·)⟩
          intro eq
          rw [full (same eq)]
          rfl
        · exact .inr why

def op (v i x : Value) :=
  match i with
  | .nat n => modify (maxItems+1) v n x []
  | _ => .stuck ``List.set

def kind (plain : Bool) (ty : ScalarType) : ScalarType :=
  if plain then .list ty else .chunk ty

theorem result {cx : Refinement.Context} {ty : ScalarType} {plain : Bool}
    {v : Value} {s : Store} {n : Nat} (ok : ListIndex.check cx .update)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : ((kind plain ty).rep cx).holds (v,s) t)
    (index : Returns cx b [] (.nat n)) (small : numBytes n ≤ cx.limit)
    (item : (ty.rep cx).holds (x,s) z) :
    ((kind plain ty).rep cx).holds (op v (.nat n) x,s)
      (fill (slots a a b z t) (ArrayOps.start .set)) := by
  cases plain
  · obtain ⟨xs,r,layout,cells⟩ := Chunk.expose (ty := ty) base
    rcases modify_eq layout (maxItems+1) n x [] with ⟨w,eq,valid,_,bound⟩ | why
    · exact .inl ⟨_,_,((show op v (.nat n) x = w from eq).symm ▸ valid),fun s => update ok (cells s) ca ct cb cz
        (ty.restate item s) index small bound⟩
    · exact .inr why
  · rcases base with ⟨xs,eq,cells⟩|⟨why,eq⟩
    · change v = packList xs at eq
      subst v
      rcases modify_eq (Chunk.Layout.plain xs) (maxItems+1) n x [] with ⟨w,eq,_,full,bound⟩ | why
      · exact .inl ⟨_,eq.trans (full rfl),fun s => update ok (cells s) ca ct cb cz
          (ty.restate item s) index small bound⟩
      · exact .inr why
    · change v = .stuck why at eq
      subst v
      exact .inr ⟨_,rfl⟩

theorem code {cx : Refinement.Context} {ty : ScalarType} {plain : Bool}
    {pr : Program} {Γ : List Slot} {i : Nat} {l r w : Code} {u : Level} {α t b z : Expr}
    (ok : ListIndex.check cx .update) (link : StrictLink pr i op)
    (base : NatCode cx pr Γ l t (kind plain ty))
    (index : NatCode cx pr Γ r b .nat) (item : NatCode cx pr Γ w z ty) :
    NatCode cx pr Γ (.call i #[l,r,w]) (.app (.app (.app (.app (.const ``List.set [u]) α) t) b) z)
      (kind plain ty) := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := kind plain ty) h (base.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (index.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (item.ready limit bindings)) ?_
  intro v i x s₁ s₂ s₃ hv hi hx
  unfold unaryResult binaryResult
  split
  · exact (kind plain ty).stuck _ _ _ _
  · split
    · exact (kind plain ty).stuck _ _ _ _
    · split
      · exact (kind plain ty).stuck _ _ _ _
      · rcases hi with ⟨n,eq,small,hn⟩|⟨why,eq⟩
        · change i = .nat n at eq
          subst i
          exact result ok (ρ.read_closed α) (ρ.read_closed t) (ρ.read_closed b) (ρ.read_closed z)
            ((kind plain ty).restate hv s₃) hn (limit.bound small) hx
        · change i = .stuck why at eq
          subst i
          exact (kind plain ty).stuck _ _ _ _

def view (ty : Option ScalarType) :
    Option { k : Bool × ScalarType // ty = some (kind k.1 k.2) } :=
  match ty with
  | some (.list t) => some ⟨(true,t),rfl⟩
  | some (.chunk t) => some ⟨(false,t),rfl⟩
  | _ => none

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

end Lean.Kernel.VM.Core.ListSet
