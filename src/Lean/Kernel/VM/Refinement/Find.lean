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
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Validate the first matching element returned by a specialized list scan. -/

namespace Lean.Kernel.VM.Refinement.TraversalRule

def Link (p : Program) (i : Nat) (k : Nat) (prim : Prim) :=
  i < p.decls.size ∧ p.decls[i]!.arity = k ∧ Implements p.decls[i]!.op prim

theorem general {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {e a src : Expr} {ty inputTy out : ScalarType}
    {fn : Array Value → Value} (link : Link p i 2 (.general 2 3 fn))
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src inputTy)
    (result : ∀ (ρ : Locals) (s : Store) cap v, EnoughBytes c →
      (ty.rep c).holds (cap,s) (ρ.read a) →
      (inputTy.rep c).holds (v,s) (ρ.read src) →
      (out.rep c).holds (fn #[cap,v],s) (ρ.read e)) :
    NatCode c p Γ (.call i #[x,y]) e out := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  let post := fun (xs : Array Value) (u : Store) =>
    xs.size = 2 ∧ Strict xs ∧ Produced p u.constants u.memo ∧
      (out.rep c).holds (fn xs,u) (ρ.read e)
  refine Realizes.saturatedGeneral (post := post) link.1 link.2.1 (by decide)
    link.2.2 ?_ (fun _ _ h => h.1) ?_
  · refine Arguments.scalar (s := debit s) (arg.ready limit slots) valid Strict.empty ?_
    intro cap u prev strict value
    refine Arguments.scalar (base.ready limit slots) prev strict ?_
    intro v z prev strict input
    exact .nil ⟨rfl,strict,prev,result ρ z cap v limit (ScalarType.restate value _) input⟩
  · rintro vs u ⟨_,strict,prev,ok⟩ _
    exact Realizes.invokeGeneral link.1 link.2.2 strict ok prev

def Correct (c : Context) (fn : Value → Value → Value) (a : Expr) (ty elem : ScalarType)
    (f : Expr) (ret : ScalarType) :=
  ∀ (ρ : Locals) (s : Store) cap, EnoughBytes c → (ty.rep c).holds (cap,s) (ρ.read a) →
    Callback (elem.rep c) (ret.rep c) s (fn cap) (ρ.read f)

namespace FindRule
open Lean Derive Soundness
open ArrayOps (Spine)

variable {c : Context} {s : Store} {ty : ScalarType}
  {a f t : Spec.Term} {p q : Pattern} {v cap : Value}
  {xs : List Value} {r : Option Value} {probe : Find.Probe}

def start : Pattern := .app (.app (.app (.const ``List.find? 1) (.hole 0)) (.hole 2)) (.hole 4)

def rename (n : Nat) : Nat → Pattern
  | 2 => .hole 2
  | 6 => .hole n
  | _ => .hole 0

def body (p : Pattern) := p.replace (rename 4)
def tail (p : Pattern) := p.replace (rename 6)

def Step (c : Context) (p q : Pattern) : Prop :=
  Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``Option.none []) ∧
  Derive.run c.env c.limit (Loop.predCase true) q = some (.ctor ``Option.some [.hole 5]) ∧
  Derive.run c.env c.limit (Loop.predCase false) q = some (.jump (tail p))

instance (c : Context) (p q : Pattern) : Decidable (Step c p q) := by
  unfold Step
  infer_instance

-- Check both the initial call and its recursive template. Only the list
-- changes between iterations, so the template cannot refer to this head.
def check (c : Context) : Bool :=
  match Derive.run c.env c.limit (Loop.predCase false) start with
  | some (.jump p) => decide (Step c p start ∧ Step c p (body p))
  | _ => false

theorem fresh (p : Pattern) (a f t x y : Spec.Term) :
    fill (slots a a f a t x y) (body p) = fill (slots a a f a t) (body p) := by
  rw [body, fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

theorem advance (p : Pattern) (a f t x y : Spec.Term) :
    fill (slots a a f a t x y) (tail p) = fill (slots a a f a y) (body p) := by
  rw [body, tail, fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

def equal (a b : Value) : Value :=
  match a, b with
  | .nat x, .nat y => .bool (x == y)
  | _, _ => .stuck `expectedNat

def test (probe : Find.Probe) (cap x : Value) : Value :=
  equal (probe.key x) cap

theorem equal_comm (a b : Value) : equal a b = equal b a := by
  unfold equal
  split
  · simp [Bool.beq_eq_decide_eq,eq_comm]
  · rename_i h
    split
    · exact False.elim (h _ _ rfl rfl)
    · rfl

theorem equal_bool {x y : Value} {b : Bool} (h : equal x y = .bool b) :
    ∃ a d, x = .nat a ∧ y = .nat d ∧ (a == d) = b := by
  unfold equal at h
  split at h
  · rename_i a d
    refine ⟨a,d,rfl,rfl,?_⟩
    cases b <;> cases h' : (a == d) <;> simp [h',Value.bool] at *
  · cases b <;> cases h

theorem scan (spec : Step c p (body p)) (step : Step c p q)
    (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : Callback (ty.rep c) (BoolRep c) s (test probe cap) f)
    (layout : Chunk.Layout v xs r) (sp : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) xs r t)
    (freshQ : ∀ x y, fill (slots a a f a t x y) q = fill (slots a a f a t) q)
    (fuel : Nat) :
    (OptionRep (ty.rep c)).holds (Find.scan probe.key cap fuel v,s) (fill (slots a a f a t) q) := by
  induction fuel generalizing t v xs r q with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨_,_,_,rfl,_,Returns.of_gives (readNil ct ca ca cf g step.1),.none⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [← freshQ u w, Find.scan, head]
        simp only [show #[x,tail][0]! = x from rfl,show #[x,tail][1]! = tail from rfl]
        obtain ⟨b,eq,ret⟩|⟨why,eq⟩ := ok x u hu hv s
        case inr =>
          change equal (probe.key x) cap = .stuck why at eq
          split
          · rename_i heq
            rw [heq] at eq
            simp [equal,Value.bool] at eq
            split at eq <;> contradiction
          all_goals exact .inr ⟨_,rfl⟩
        change equal (probe.key x) cap = .bool b at eq
        obtain ⟨m,n,hm,hn,cmp⟩ := equal_bool eq
        rw [hm, hn]
        have known := predFacts a hg ret
        have use := slots_closed ca ca cf ca ct hu hw
        cases b with
        | true =>
          simp only [cmp, ite_true]
          exact .inl ⟨_,_,_,rfl,_,Returns.of_gives
            (run_ok use known step.2.1 ⟨0,fun _ _ => rfl⟩),.some hu (ScalarType.restate hv)⟩
        | false =>
          have recOK := ih spec hw suffix rest (fresh p a f w)
          rw [hn] at recOK
          simp only [cmp, Bool.false_eq_true, ite_false]
          refine recOK.imp_left ?_
          rintro ⟨nm,tag,fields,eq,args,ret,shape⟩
          refine ⟨nm,tag,fields,eq,args,Returns.of_gives ?_,shape⟩
          apply run_ok use known step.2.2
          simp only [job,advance]
          exact ret.gives

theorem correct (det : check c) (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : Callback (ty.rep c) (BoolRep c) s (test probe cap) f)
    (src : (ChunkRep (ty.rep c)).holds (v,s) t) (fuel : Nat) :
    (OptionRep (ty.rep c)).holds (Find.scan probe.key cap fuel v,s)
      (apps (.const ``List.find? 1) [a,f,t]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · unfold check at det
    split at det
    · obtain ⟨step,spec⟩ := of_decide_eq_true det
      exact scan spec step ca cf ct ok layout (sp s) (fun _ _ => rfl) fuel
    · contradiction
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

theorem code {p : Program} {Γ : List Slot} {i : Nat} {x y : Code} {arg src α fn : Expr}
    {u : Level} {capTy : ScalarType}
    (link : Link p i 2 probe.prim) (det : check c)
    (cap : NatCode c p Γ x arg capTy) (base : NatCode c p Γ y src (.chunk ty))
    (ok : Correct c (test probe) arg capTy ty fn .bool) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.const ``List.find? [u]) α) fn) src) (.option ty) := by
  have impl : Link p i 2 (.general 2 3 fun args => Find.scan probe.key args[0]! 1048576 args[1]!) := by
    cases probe <;> exact link
  apply general impl cap base
  intro ρ s a v limit val input
  exact correct (probe := probe) (cap := a) (ty := ty) det (ρ.read_closed α)
    (ρ.read_closed fn) (ρ.read_closed src) (ok ρ _ _ limit val) input 1048576

end FindRule
end Lean.Kernel.VM.Refinement.TraversalRule
