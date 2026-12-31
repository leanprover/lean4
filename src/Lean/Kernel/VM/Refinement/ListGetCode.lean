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

import all Lean.Kernel.VM.Refinement.ArrayAppend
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

end Lean.Kernel.VM.Refinement
