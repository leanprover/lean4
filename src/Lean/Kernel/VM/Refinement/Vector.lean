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
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
The vector representation is its array field. The index representation
is the first field of `Fin`. Both projections are checked in `ArrayAccess`.
-/

namespace Lean.Kernel.VM.Refinement
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok holds)
open Wrapper

variable {c : Context} {p : Program} {s : Store} {id d : Nat} {ty : ScalarType}
  {a t b z : Spec.Term} {env : Array Value} {x y : Code}

namespace Vec

def layer : Layer := ⟨``Vector,``Vector.mk⟩
def rep (ty : ScalarType) := ScalarType.wrap layer (.array ty)
def idx := ScalarType.wrap fin .nat

def read (v i : Value) : Value :=
  match v, i with
  | .array xs, .nat n => if h : n < xs.size then xs[n] else .stuck ``Vector.get
  | _, _ => .stuck ``Vector.get

theorem builtin : builtin? ``Vector.get = some (.read 4 2 read) := rfl
def ReadLink (p : Program) (i : Nat) :=
  i < p.decls.size ∧ Implements p.decls[i]!.op (.read 4 2 read)

theorem read_scalar (ok : ArrayAccess.vector c ``Vector.get) {v w : Value} {s₁ s₂ : Store}
    (ca : Closed a) (cb : Closed b) (ct : Closed t) (cz : Closed z)
    (base : ((rep ty).rep c).holds (v, s₁) t) (index : (idx.rep c).holds (w, s₂) z) :
    (ty.rep c).holds (binaryResult read v w, s) (apps (.const ``Vector.get 1) [a,b,t,z]) := by
  obtain ⟨u,qs,ret,_,⟨vs,eq,_,arr⟩ | ⟨why,eq⟩⟩ | ⟨why,eq⟩ := base
  all_goals try
    change v = .stuck why at eq
    subst v
    exact ty.stuck _ _ _ _
  change v = .array vs at eq
  subst v
  obtain ⟨i,gs,num,_,⟨n,eq,_,hn⟩ | ⟨why,eq⟩⟩ | ⟨why,eq⟩ := index
  all_goals try
    change w = .stuck why at eq
    subst w
    exact ty.stuck _ _ _ _
  change w = .nat n at eq
  subst w
  change (ty.rep c).holds (read (.array vs) (.nat n), s) _
  by_cases bound : n < vs.size
  · simp only [read, bound, dite_true]
    exact ScalarType.restate
      (ArrayAccess.vectorGet ok (.scalar ty) ca cb ct cz ret arr num hn bound) _
  · simp [read, bound]
    exact ty.stuck _ _ _ _

def vectorSize : Pattern :=
  .app (.app (.app (.const ``Vector.size 1) (.hole 0)) (.hole 1)) (.hole 4)

def checkSize (c : Context) : Bool :=
  decide (Derive.run c.env c.limit [] vectorSize = some (.call 1 []))

def mk : Pattern := .app (.app (.app (.app (.const ``Vector.mk 1)
  (.hole 0)) (.hole 1)) (.hole 4)) (.hole 2)

def view : Pattern :=
  .app (.app (.app (.const ``Vector.toArray 1) (.hole 0)) (.hole 1)) (.hole 4)

def cast : Pattern := ArrayOps.head ``Array.toVector

def replicate : Pattern :=
  .app (.app (.app (.const ``Vector.replicate 1) (.hole 0)) (.hole 2)) (.hole 3)

def checkReplicate (c : Context) : Bool :=
  ArrayEdit.check c ``Array.replicate .replicate &&
    match Derive.run c.env c.limit [] replicate with
    | some (.ctor ``Vector.mk (xs :: rest)) =>
      decide (xs = ArrayEdit.source ``Array.replicate .replicate) && Wrapper.validFields layer xs rest
    | _ => false

theorem evalReplicate (link : GeneralLink p id ``Vector.replicate 3)
    (ok : checkReplicate c) (limit : EnoughBytes c)
    (ca : Closed a) (cb : Closed b) (cz : Closed z)
    (count : Ready c p env x .nat b) (item : Ready c p env y ty z)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((rep ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y])) (apps (.const ``Vector.replicate 1) [a,b,z]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar count valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar item valid strict ?_
  intro x u valid strict hx
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨i, eq, _, hi⟩ | ⟨reason, eq⟩
  · change v = .nat i at eq
    subst v
    have result : f.run #[.erased, .nat i, x] =
        (if i ≤ maxItems then .array (.replicate i x) else .stuck ``Vector.replicate) :=
      ArrayEdit.linked hf rfl
    change ((rep ty).rep c).holds (f.run #[.erased, .nat i, x], u) _
    rw [result]
    split
    · rename_i small
      simp only [checkReplicate, Bool.and_eq_true] at ok
      obtain ⟨arr,check⟩ := ok
      split at check <;> try contradiction
      rename_i xs rest eq
      obtain ⟨eqn,fields⟩ := Bool.and_eq_true_iff.mp check
      cases of_decide_eq_true eqn
      let σ := slots a a b z a
      have cl : ∀ j, Closed (σ j) := ArrayOps.slots_default ca cb cz ca
      refine .inl ⟨_, rest.map (fill σ), .of_gives
        (run_ok (ctx := c.model) cl (by simp [holds]) eq ⟨0,fun _ _ => rfl⟩),Wrapper.fields cl fields,
        .inl ⟨_,rfl,by simpa,?_⟩⟩
      exact ArrayEdit.replicate arr ca cb cz hi (ArrayEdit.bytes limit small) hx
    · exact .inr ⟨_, rfl⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Vector.replicate, ArrayEdit.linked hf rfl⟩

end Vec

variable {Γ : List Slot} {a b t z h : Expr} {u : Level}

theorem NatCode.vectorSize (ok : Vec.checkSize c) (size : NatCode c p Γ x b .nat) :
    NatCode c p Γ x (.app (.app (.app (.const ``Vector.size [u]) a) b) t) .nat := by
  apply NatCode.expand _ size
  intro ρ v hv
  have cl := slots_closed (x := .stuck) (t := .stuck) (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed b)
    (ρ.read_closed b) (ρ.read_closed t) (fun _ _ => rfl) (fun _ _ => rfl)
  exact .of_gives (run_ok (ctx := c.model) (c := []) cl (by simp [holds])
    (p := Vec.vectorSize) (of_decide_eq_true ok) hv.gives)

theorem NatCode.vectorMk (ok : construct c Vec.layer Vec.mk)
    (base : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ x (.app (.app (.app (.app (.const ``Vector.mk [u]) a) b) t) h) (Vec.rep ty) := by
  apply NatCode.retype _ base
  intro ρ v hv
  obtain ⟨v,s⟩ := v
  have cl := slots_closed (x := .stuck) (t := .stuck) (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed h)
    (ρ.read_closed b) (ρ.read_closed t) (fun _ _ => rfl) (fun _ _ => rfl)
  exact construct_sound ok cl hv

theorem NatCode.toVector (ok : construct c Vec.layer Vec.cast)
    (base : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ x (.app (.app (.const ``Array.toVector [u]) a) t) (Vec.rep ty) := by
  apply NatCode.retype _ base
  intro ρ v hv
  obtain ⟨v,s⟩ := v
  have cl := slots_closed (x := .stuck) (t := .stuck) (ρ.read_closed a) (ρ.read_closed a) (ρ.read_closed a)
    (ρ.read_closed a) (ρ.read_closed t) (fun _ _ => rfl) (fun _ _ => rfl)
  exact construct_sound ok cl hv

theorem NatCode.vectorArray (ok : Wrapper.check c [Vec.layer] Vec.view)
    (base : NatCode c p Γ x t (Vec.rep ty)) :
    NatCode c p Γ x (.app (.app (.app (.const ``Vector.toArray [u]) a) b) t) (.array ty) := by
  apply NatCode.retype _ base
  intro ρ v hv
  obtain ⟨v,s⟩ := v
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact .inr ⟨_,rfl⟩
  have cl := slots_closed (x := .stuck) (t := .stuck) (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed b)
    (ρ.read_closed b) (ρ.read_closed t) (fun _ _ => rfl) (fun _ _ => rfl)
  exact check_sound (P := (ScalarType.array ty).rep c) ok cl hv (fun r hr => dead ⟨r, hr⟩)
    (fun _ _ red hu => ScalarType.observes hu (fun _ => red _))

theorem NatCode.vectorReplicate (link : GeneralLink p id ``Vector.replicate 3)
    (ok : Vec.checkReplicate c) (count : NatCode c p Γ x b .nat) (item : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``Vector.replicate [u]) a) b) z) (Vec.rep ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact Vec.evalReplicate link ok limit (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed z)
    (count.ready limit slots) (item.ready limit slots) valid

theorem NatCode.vectorGet (link : Vec.ReadLink p id) (ok : ArrayAccess.vector c ``Vector.get)
    (base : NatCode c p Γ x t (Vec.rep ty)) (index : NatCode c p Γ y z Vec.idx) :
    NatCode c p Γ (.call id #[.erased,.erased,x,y])
      (.app (.app (.app (.app (.const ``Vector.get [u]) a) b) t) z) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayGet.evalRead (P := (Vec.rep ty).rep c) (Q := Vec.idx.rep c) valid link.1 link.2 rfl
    (fun _ prev => Realizes.demandOfEval (ty := Vec.rep ty) prev (base.sound limit slots))
    (fun _ prev => Realizes.demandOfEval (ty := Vec.idx) prev (index.sound limit slots))
    (fun _ _ _ _ _ hv hw => Vec.read_scalar ok (ρ.read_closed a) (ρ.read_closed b)
      (ρ.read_closed t) (ρ.read_closed z) hv hw)

theorem NatCode.vectorElem {coll idx elem valid : Expr} {u₁ u₂ u₃ : Level}
    (link : Vec.ReadLink p id) (ok : ArrayAccess.vectorAccess c ``Vector.instGetElemNatLt)
    (base : NatCode c p Γ x t (Vec.rep ty)) (index : NatCode c p Γ y z .nat) :
    NatCode c p Γ (.call id #[.erased,.erased,x,y])
      (.app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.app (.app (.const ``Vector.instGetElemNatLt [u]) a) b)) t) z) h) ty := by
  have check := ok
  simp only [ArrayAccess.vectorAccess, Bool.and_eq_true, decide_eq_true_eq] at check
  have fin : NatCode c p Γ y (.app (.app (.app (.const ``Fin.mk []) b) z) h) Vec.idx := by
    refine NatCode.retype ?_ index
    intro ρ v hv
    have cl := slots_closed (x := .stuck) (t := .stuck) (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed z)
      (ρ.read_closed h) (ρ.read_closed a) (fun _ _ => rfl) (fun _ _ => rfl)
    exact .inl ⟨ρ.read z, [ρ.read h], .of_gives (run_ok (ctx := c.model) (c := []) cl
      (by simp [holds]) check.2 ⟨0,fun _ _ => rfl⟩), .mkFin (ρ.read_closed z) (ρ.read_closed h), hv⟩
  refine .expand ?_ (NatCode.vectorGet (a := a) (b := b) (u := u) link check.1.1 base fin)
  intro ρ
  exact (ArrayAccess.vectorDispatch (coll := ρ.read coll) (idx := ρ.read idx)
    (elem := ρ.read elem) (valid := ρ.read valid) ok (ρ.read_closed a) (ρ.read_closed b)
    (ρ.read_closed t) (ρ.read_closed z) (ρ.read_closed h)).observes

end Lean.Kernel.VM.Refinement
