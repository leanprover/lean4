/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListPrimitive
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.ListCopy
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.ListOps

import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ListGet
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.ListBang
import all Lean.Kernel.VM.Refinement.ListDefault
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Number

/-! Relate the list indexing primitives to Spec. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {id : Nat} {ty : ScalarType}
  {Γ : List Slot} {a t b z : Expr} {x y w : Code} {u : Level}

namespace ListGet

def readFin (xs i : Value) : Value :=
  match i with
  | .nat k => match (dropList xs k).consView with
    | .ctor ``List.cons _ fields => fields[0]!
    | _ => .stuck ``List.get
  | _ => .stuck ``List.get

theorem readFin_eq {v : Value} {xs : List Value} {r : Option Value} (n : Nat)
    (layout : Chunk.Layout v xs r) :
    (∃ x, binaryResult readFin v (.nat n) = x ∧ xs[n]? = some x) ∨
    ∃ reason, binaryResult readFin v (.nat n) = .stuck reason := by
  by_cases stuck : ∃ reason, v = .stuck reason
  · obtain ⟨why,rfl⟩ := stuck
    exact .inr ⟨_,rfl⟩
  rw [show binaryResult readFin v (.nat n) = readFin v (.nat n) by
    cases v <;> first | rfl | exact False.elim (stuck ⟨_,rfl⟩)]
  simp only [readFin, ← List.head?_drop]
  have shape := layout.read n
  generalize (dropList v n).consView = raw at shape ⊢
  generalize xs.drop n = ys at shape ⊢
  cases shape with
  | nil | stuck => exact .inr ⟨_,rfl⟩
  | cons => exact .inl ⟨_,rfl,rfl⟩

def read (xs i : Value) : Value :=
  match i with
  | .nat k => match (dropList xs k).consView with
    | .ctor ``List.cons _ fields => .ctor ``Option.some 1 #[fields[0]!]
    | .ctor ``List.nil .. => .ctor ``Option.none 0 #[]
    | _ => .stuck ``List.get?Internal
  | _ => .stuck ``List.get?Internal

theorem read_eq {v : Value} {xs : List Value} {r : Option Value} (n : Nat)
    (layout : Chunk.Layout v xs r) :
    (binaryResult read v (.nat n) = value (xs.drop n) ∧ (xs.drop n = [] → r = none)) ∨
    ∃ reason, binaryResult read v (.nat n) = .stuck reason := by
  by_cases stuck : ∃ reason, v = .stuck reason
  · obtain ⟨why,rfl⟩ := stuck
    exact .inr ⟨_,rfl⟩
  rw [show binaryResult read v (.nat n) = read v (.nat n) by
    cases v <;> first | rfl | exact False.elim (stuck ⟨_,rfl⟩)]
  simp only [read]
  have shape := layout.read n
  generalize (dropList v n).consView = raw at shape ⊢
  generalize xs.drop n = ys at shape ⊢
  cases shape with
  | nil => exact .inl ⟨rfl,fun _ => rfl⟩
  | cons => exact .inl ⟨rfl,by simp⟩
  | stuck => exact .inr ⟨_,rfl⟩

theorem readD_eq {f : Prim} (link : builtin? ``List.getD = some f)
    {v : Value} {xs : List Value} {r : Option Value} (n : Nat) (layout : Chunk.Layout v xs r) :
    ((∀ x, f.run #[.erased,v,.nat n,x] = fallback (xs.drop n) x) ∧
      (xs.drop n = [] → r = none)) ∨
    (∀ x, f.run #[.erased,v,.nat n,x] = .stuck ``List.getD) := by
  have eq : ∀ x, f.run #[.erased,v,.nat n,x] =
      (match (dropList v n).consView with
       | .ctor ``List.cons _ fields => fields[0]!
       | .ctor ``List.nil .. => x
       | _ => .stuck ``List.getD) := fun _ => ArrayEdit.linked link rfl
  simp only [eq]
  have shape := layout.read n
  generalize (dropList v n).consView = raw at shape ⊢
  generalize xs.drop n = ys at shape ⊢
  cases shape with
  | nil => exact .inl ⟨fun _ => rfl,fun _ => rfl⟩
  | cons => exact .inl ⟨fun _ => rfl,by simp⟩
  | stuck => exact .inr fun _ => rfl

theorem rule (ok : checkDefault c) : LookupRule c (.chunk ty) ty ``List.getD := by
  intro a t b z limit ca ct cb cz v i s u f hv hi hf
  rcases hi with ⟨n,he,small,hn⟩|⟨why,he⟩
  · change i = .nat n at he
    subst i
    obtain ⟨xs,r,layout,src⟩ := Chunk.expose hv
    rcases readD_eq hf n layout with ⟨eq,available⟩|stuck
    · rw [funext eq]
      by_cases hit : xs.drop n = []
      · refine .miss (by simp [hit,fallback]) ?_
        intro x store r
        simpa [hit,fallback] using
          getD (x := x) ok ca ct cb cz (src store) available hn (limit.bound small) (fun _ => r)
      · exact .hit fun _ store =>
          getD ok ca ct cb cz (src store) available hn (limit.bound small) (fun h => False.elim (hit h))
    · apply Lookup.hit
      intro m _
      rw [stuck]
      exact ty.stuck _ _ _ _
  · change i = .stuck why at he
    subst i
    apply Lookup.hit
    intro m _
    rw [show f.run #[.erased,v,.stuck why,m] = .stuck ``List.getD from ArrayEdit.linked hf rfl]
    exact ty.stuck _ _ _ _

end ListGet

theorem NatCode.listGet (link : TernaryLink p id ListGet.readFin) (ok : ArrayGet.listCheck c)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b (.wrap Wrapper.fin .nat)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.get [u]) a) t) b) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (base.demand.sound limit slots d) (index.demand.sound limit slots d) ?_
  intro v i prev store hv hi
  obtain ⟨xs,r,layout,src⟩ := Chunk.expose hv
  rcases hi with ⟨val,rest,idx,shape,⟨n,he,_,hn⟩ | ⟨why,he⟩⟩ | ⟨why,he⟩
  · change i = .nat n at he
    subst i
    obtain ⟨cv,h,rfl,ch⟩ := shape.index rfl
    rcases ListGet.readFin_eq n layout with ⟨item,eq,atIndex⟩|⟨why,eq⟩
    · obtain ⟨_,rel,_,red⟩ := ArrayGet.spine_get ok (src store) atIndex (ρ.read_closed a)
        (ρ.read_closed t) (ρ.read_closed b) cv ch idx hn
      rw [eq]
      exact ArrayGet.AtHead.scalar ty red rel
    · rw [eq]
      exact ty.stuck _ _ _ _
  all_goals
    change i = .stuck why at he
    subst i
    cases v <;> exact ty.stuck _ _ _ _

theorem NatCode.listOpt (link : TernaryLink p id ListGet.read) (ok : ListGet.check c)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.get?Internal [u]) a) t) b) (.option ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (base.demand.sound limit slots d) (index.demand.sound limit slots d) ?_
  intro v i prev store hv hi
  obtain ⟨xs,r,layout,src⟩ := Chunk.expose hv
  rcases hi with ⟨n,he,small,hn⟩|⟨why,he⟩
  · change i = .nat n at he
    subst i
    rcases ListGet.read_eq n layout with ⟨eq,available⟩|⟨why,eq⟩
    · rw [eq]
      exact ListGet.lookup ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b)
        (src store) available hn (limit.bound small)
    · exact .inr ⟨why,eq⟩
  · change i = .stuck why at he
    subst i
    apply Or.inr
    cases v <;> exact ⟨_,rfl⟩

theorem NatCode.listElemOpt {coll idx elem valid : Expr} {u₁ u₂ u₃ : Level}
    (link : TernaryLink p id ListGet.read) (ok : ListGet.check c) (inst : ListGet.checker c)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem? [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.app (.const ``List.instGetElem?NatLtLength [u]) a)) t) b) (.option ty) := by
  refine .expand ?_ (NatCode.listOpt (a := a) (u := u) link ok base index)
  intro ρ v hv
  exact ListGet.dispatch inst (ρ.read_closed a) (ρ.read_closed t) hv

theorem NatCode.listGetD (link : GeneralLink p id ``List.getD 4) (ok : ListGet.checkDefault c)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b .nat)
    (other : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,x,y,w])
      (.app (.app (.app (.app (.const ``List.getD [u]) a) t) b) z) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (base.ready limit slots) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (index.ready limit slots) valid strict ?_
  intro i _ valid strict hi
  refine Arguments.scalar (other.ready limit slots) valid strict ?_
  intro m store valid strict hm
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  change (ty.rep c).holds (f.run #[.erased,v,i,m],store) _
  cases ListGet.rule ok limit (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b)
      (ρ.read_closed z) hv hi hf with
  | hit result => exact result m store
  | miss select result =>
    rw [show f.run #[.erased,v,i,m] = m from select m]
    exact result _ _ hm

namespace ListBang

-- The result already certifies the element on a hit. Only the empty case
-- requires the caller to supply a representation for the default.
def Result (c : Context) (ty : ScalarType) (z : Spec.Term) : ValueRep c where
  holds v t :=
    (∃ x, v.1 = .ctor ``Option.some 1 #[x] ∧ (ty.rep c).holds (x,v.2) t) ∨
    (v.1 = .ctor ``Option.none 0 #[] ∧
      ∀ x, (ty.rep c).holds x z → (ty.rep c).holds x t) ∨
    (∃ r, v.1 = .stuck r)
  expand _ _ _ red h := by
    rcases h with ⟨x,eq,h⟩ | ⟨eq,h⟩ | stuck
    · exact .inl ⟨_,eq,(ty.rep c).expand red h⟩
    · exact .inr (.inl ⟨eq,fun x hx => (ty.rep c).expand red (h x hx)⟩)
    · exact .inr (.inr stuck)

theorem read (link : TernaryLink p id ListGet.read) (ok : check c)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b .nat)
    {env ρ d s} (limit : EnoughBytes c) (slots : Slots c p Γ env ρ)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (Result c ty (.proj ``Inhabited 0 (ρ.read z)))) s
      (eval p (d+1) env (.call id #[.erased,x,y]))
      (apps (.const ``List.get!Internal 1) [ρ.read a,ρ.read z,ρ.read t,ρ.read b]) := by
  refine Realizes.typeBinary valid link (base.demand.sound limit slots d) (index.demand.sound limit slots d) ?_
  intro v i prev store hv hi
  obtain ⟨xs,r,layout,src⟩ := Chunk.expose hv
  rcases hi with ⟨n,he,small,hn⟩|⟨why,he⟩
  · change i = .nat n at he
    subst i
    rcases ListGet.read_eq n layout with ⟨eq,available⟩|⟨why,eq⟩
    · rw [eq]
      have use := fun (s : Store) (f : Value) => lookup (deflt := f) ok
        (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b) (ρ.read_closed z)
        (src s) available
      cases hxs : xs.drop n with
      | nil =>
        refine .inr (.inl ⟨rfl,?_⟩)
        rintro ⟨m,s⟩ hm
        have result := use s m (fun _ => hm) hn (limit.bound small)
        rwa [hxs, value] at result
      | cons m ms =>
        refine .inl ⟨m,rfl,?_⟩
        have result := use store m (fun h => by rw [hxs] at h; contradiction) hn (limit.bound small)
        rwa [hxs, value] at result
    · exact .inr (.inr ⟨why,eq⟩)
  · change i = .stuck why at he
    subst i
    apply Or.inr
    apply Or.inr
    cases v <;> exact ⟨_,rfl⟩

theorem dispatch {env : Array Value} {z term : Spec.Term} {k d : Nat} {s : Store}
    (fields : ∀ reason, p.fields? ``Option (.stuck reason) = none)
    (pos : env.size = k)
    (arg : ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (Result c ty z)) s (eval p (d+1) env (.call id #[.erased,x,y])) term)
    (other : Ready c p env w ty z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s
      (eval p d env (.cases ``Option (.call id #[.erased,x,y]) #[``Option.none,``Option.some]
        #[w,.var k])) term := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [exposeSlot_demand]
    apply Realizes.tick
    have major : Realizes (Remember p (Result c ty z)) (debit s)
        (demand p d env (.call id #[.erased,x,y])) term := by
      rw [demand_step]
      cases d with
      | zero => exact fun live => False.elim (live rfl)
      | succ d =>
        simp only
        cases d with
        | zero =>
          simp only [eval.eq_def]
          exact fun live => False.elim (live rfl)
        | succ d =>
          refine Realizes.bind (arg d _ valid) ?_ ?_
          · intro v
            repeat' first | exact NoRefuel.pure _ | exact NoRefuel.force _ _ _ | dsimp only | split
          intro v u h
          cases v <;> try exact fun _ => h
          rcases h.1 with ⟨_,eq,_⟩|⟨eq,_⟩|⟨_,eq⟩ <;> contradiction
    refine Realizes.bind major ?_ ?_
    · intro v
      repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
    intro v u h live
    obtain ⟨h, prev⟩ := h
    rcases h with ⟨m,ev,hv⟩ | ⟨ev,hv⟩ | ⟨r,ev⟩
    · change v = .ctor ``Option.some 1 #[m] at ev
      subst v
      simp only [show (1 : Nat) < #[``Option.none,``Option.some].size from by decide, ite_true,
        show extend env #[m] = env.push m from rfl, show #[w,Code.var k][1]! = Code.var k from rfl] at live ⊢
      change (Remember p (ty.rep c)).holds (eval p d (env.push m) (.var k) u) term
      change (eval p d (env.push m) (.var k) u).2.left ≠ 0 at live
      cases d with
      | zero => rw [eval.eq_def] at live; exact False.elim (live rfl)
      | succ d =>
        apply Realizes.var (P := Remember p (ty.rep c)) _ live
        rw [← pos,show (env.push m)[env.size]! = m by simp]
        exact ⟨ScalarType.restate hv _,prev⟩
    · change v = .ctor ``Option.none 0 #[] at ev
      subst v
      simp only [show (0 : Nat) < #[``Option.none,``Option.some].size from by decide, ite_true,
        show extend env #[] = env from rfl, show #[w,Code.var k][0]! = w from rfl] at live ⊢
      obtain ⟨hz,after⟩ := other d u prev live
      exact ⟨hv _ hz,after⟩
    · change v = .stuck r at ev
      subst v
      simp only [fields]
      exact ⟨ty.stuck _ _ _ _,prev⟩

end ListBang

theorem NatCode.listBang (link : TernaryLink p id ListGet.read)
    (ok : ListBang.check c) (fields : ∀ reason, p.fields? ``Option (.stuck reason) = none)
    (base : NatCode c p Γ x t (.chunk ty)) (index : NatCode c p Γ y b .nat)
    (other : NatCode c p Γ w (.proj ``Inhabited 0 z) ty) :
    NatCode c p Γ (.cases ``Option (.call id #[.erased,x,y]) #[``Option.none,``Option.some]
      #[w,.var Γ.length]) (.app (.app (.app (.app (.const ``List.get!Internal [u]) a) z) t) b) ty := by
  constructor
  intro env ρ limit slots d s valid
  exact ListBang.dispatch fields slots.size (fun _ _ h => ListBang.read (a := a) (z := z) link ok base index limit slots h)
    (other.ready limit slots) valid

theorem NatCode.listIndex {coll idx elem valid : Expr} {u₁ u₂ u₃ : Level}
    (inst : ArrayAccess.bang c ``List.instGetElem?NatLtLength ``List.get!Internal)
    (cert : NatCode c p Γ x
      (.app (.app (.app (.app (.const ``List.get!Internal [u]) a) z) t) b) ty) :
    NatCode c p Γ x
      (.app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem! [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.app (.const ``List.instGetElem?NatLtLength [u]) a)) z) t) b) ty :=
  .retype (fun ρ _ h => (ty.rep c).expand (ArrayAccess.dispatchBangAt (coll := ρ.read coll)
    (idx := ρ.read idx) (elem := ρ.read elem) (valid := ρ.read valid) (i := ρ.read b)
    inst (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)) h) cert

namespace ListSet
open Soundness (Closed slots fill)
open ArrayOps (Spine)

section
variable {a t b z : Spec.Term} {x : Value}

theorem update {cx : Context} {ty : ScalarType} {s : Store}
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

theorem modify_eq {v : Value} {xs : List Value} {r : Option Value} (h : Chunk.Layout v xs r)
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

theorem result {cx : Context} {ty : ScalarType} {plain : Bool}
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

theorem code {cx : Context} {ty : ScalarType} {plain : Bool}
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

end
end ListSet

end Lean.Kernel.VM.Refinement
