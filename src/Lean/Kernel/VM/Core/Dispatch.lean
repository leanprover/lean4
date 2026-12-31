/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Spec

/-! Dispatch to the arm for the observed constructor and bind its fields. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot} {r : Eliminator env e}

def BranchAt (p : Program) (r : Eliminator env e) (Γ : List Slot) (z : Row) (x : Code)
    (out : MethodResult) (d : Nat) (vs : Array Value) (ρ : Locals)
    (target : Expr := e) (subject : Expr := r.major) : Prop :=
  ∀ {fields : Array Value} {σ v us}, EnoughBytes (contextAt env p) →
    Slots (contextAt env p) p (Cases.frame Γ z.fields true) (vs ++ fields) σ →
    Returns (context env) (ρ.read subject) [] v →
    Spec.unpack r.inductiveVal v = some (z.name,us) →
    Cases.drop (Cases.count z.fields) σ = ρ →
    (List.range (Cases.count z.fields)).reverse.map σ.subst = us →
    ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p (out.slot.rep (contextAt env p) p)) s (eval p d (vs ++ fields) x) (ρ.read target)

def Branch (p : Program) (r : Eliminator env e) (Γ : List Slot) (z : Row) (x : Code)
    (out : MethodResult) (target : Expr := e) (subject : Expr := r.major) : Prop :=
  ∀ d vs ρ, BranchAt p r Γ z x out d vs ρ target subject

theorem extend_eq (env vs : Array Value) : extend env vs = env ++ vs := by
  obtain ⟨_ | ⟨v,_ | ⟨w,_ | zs⟩⟩⟩ := vs <;> rfl

def Selected (env : Decls) (p : Program) (ind : Name) (names : Array Name)
    (arms : Array Code) (out : MethodResult) (depth : Nat) (vs : Array Value)
    (v : Value) (s : Store) (t : Spec.Term) : Prop :=
  (∃ (z : Row) (fields : Array Value), Shape p ind names v z fields ∧
    names[z.tag]? = some z.name ∧ Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
      (eval p depth (vs ++ fields) arms[z.tag]!) t) ∨ ∃ why, v = .stuck why

theorem dispatchVia {p : Program} {major : Code} {arms : Array Code}
    {out : MethodResult} {ind names t vs depth} {R : ValueRep (contextAt env p)} {u : Spec.Term}
    (view : HasFields p) (s : Store)
    (read : Realizes (Remember p R) (debit s) (demand p depth vs major) u)
    (choose : ∀ v w, R.holds (v,w) u →
      Produced p w.constants w.memo → Selected env p ind names arms out depth vs v w t) :
    Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
      (eval p (depth+1) vs (.cases ind major names arms)) t := by
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind read ?_ ?_
  · intro v
    repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
  intro v u h live
  rcases choose v u h.1 h.2 with ⟨z,fields,shape,lookup,result⟩ | ⟨why,eq⟩
  · cases z with
    | mk name tag ts =>
      cases shape with
      | direct eq =>
        subst v
        obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp lookup
        simp only [index, ite_true, extend_eq] at live ⊢
        exact result live
      | nat eq fields position | integer eq fields position
      | str eq fields position | bytes eq fields position
      | array eq fields position | chunk eq fields position =>
        subst v
        simp only [fields, position, extend_eq] at live ⊢
        exact result live
  · change v = .stuck why at eq
    subst v
    simp only [stuckFields view _ why]
    rw [show out.slot.rep (contextAt env p) p = out.rep (contextAt env p) p by cases out <;> rfl]
    exact ⟨Callback.blocked out _ p _ _ _,h.2⟩

theorem dispatchWith {p : Program} {major : Code} {arms : Array Code} {src : ScalarType}
    {out : MethodResult} {ind names t vs ρ depth} (view : HasFields p)
    (read : NatCode (contextAt env p) p Γ major e src)
    (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ vs ρ)
    (choose : ∀ v u, (src.rep (contextAt env p)).holds (v,u) (ρ.read e) →
      Produced p u.constants u.memo → Selected env p ind names arms out depth vs v u t)
    (s : Store) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
      (eval p (depth+1) vs (.cases ind major names arms)) t := by
  exact dispatchVia view s (read.demand.sound limit slots depth _ valid) choose

theorem dispatchAt {p : Program} {major : Code} {arms : Array Code} {src : ScalarType}
    {out : MethodResult} {rows : List Row} {a b : Expr} (view : HasFields p)
    (read : NatCode (contextAt env p) p Γ major a src)
    (layout : Covers r src rows)
    {vs ρ depth} (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ vs ρ)
    (table : ∀ z ∈ rows, BranchAt p r Γ z arms[z.tag]! out depth vs ρ b a) (s : Store)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
      (eval p (depth+1) vs (.cases r.recursor.getMajorInduct major r.names arms)) (ρ.read b) := by
  refine dispatchWith view read limit slots ?_ s valid
  intro v u h valid'
  rcases layout p view _ _ _ h with ⟨z,fields,us,w,mem,shape,lookup,ret,unpack,cells⟩ | stuck
  · obtain ⟨σ,next,shift,vals⟩ := Cases.pushWith (methods := true) (fun _ => rfl) u slots cells
    rw [Array.toArray_toList] at next
    exact .inl ⟨z,fields,shape,lookup,table z mem limit next ret unpack shift vals u valid'⟩
  · exact .inr stuck

theorem dispatch {p : Program} {major : Code} {arms : Array Code} {src : ScalarType}
    {out : MethodResult} {rows : List Row} {a b : Expr} (view : HasFields p)
    (read : NatCode (contextAt env p) p Γ major a src)
    (layout : Covers r src rows)
    (table : ∀ z ∈ rows, Branch p r Γ z arms[z.tag]! out b a) :
    Parameter (contextAt env p) p Γ (.cases r.recursor.getMajorInduct major r.names arms) b out.slot := by
  refine ⟨by cases out <;> rfl,?_⟩
  intro vs ρ limit slots d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ depth =>
    exact dispatchAt view read layout limit slots (fun z hz => table z hz depth vs ρ) s valid

end Lean.Kernel.VM.Core
