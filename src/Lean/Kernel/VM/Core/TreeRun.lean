/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement.Closure

import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Symbolic

/-! A tree recursion evaluates the minor premise on a reconstructed
constructor and the history of its children. -/

namespace Lean.Kernel.VM.Core.Tree
open Lean Refinement Derive
open Soundness (Closed)

def frame (Γ : List Slot) (name : Name) (k : Nat) (fields : FieldTypes) (h : Slot) :=
  h :: Cases.frame (.value (.record name k fields) :: Γ) fields true

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {out : MethodResult} {f : Expr} {id : Nat} {s : Store} {ρ : Locals} {t : Spec.Term}

def arity : MethodResult → Nat
  | .data _ => 0
  | .more args ret => Cases.count args + arity ret

theorem slotRep {c : Refinement.Context} (ty : MethodResult) :
    ty.slot.rep c p = ty.rep c p := by cases ty <;> rfl

-- The symbolic rule describes a saturated call. For a function result
-- postpone the observation until the caller supplies the remaining arguments.
theorem transfer {t : Spec.Term} {c : Refinement.Context} {v : Value × Store} (ty : MethodResult)
    (test : ∀ us : List Spec.Term, (∀ a ∈ us, Closed a) → us.length = arity ty →
      ∃ u, (ty.rep c p).holds v u ∧ Observes c (apps t us) (apps u us)) :
    (ty.rep c p).holds v t := by
  match ty with
  | .data _ =>
    obtain ⟨_,h,obs⟩ := test [] (by simp) rfl
    exact ScalarType.observes h obs
  | .more args ret =>
    obtain ⟨_,⟨⟨head,_⟩,remaining⟩,_⟩ := test (List.replicate _ .stuck) (by
      intro a ha
      obtain rfl := (List.mem_replicate.mp ha).2
      exact fun _ _ => rfl) (List.length_replicate)
    refine ⟨⟨head,?_⟩,remaining⟩
    intro vs us fields st valid depth live
    obtain ⟨_,n,closed⟩ := Accumulator.sizes fields
    have len := n.trans (reps_length ..)
    have use (ws : List Spec.Term) (cw : ∀ a ∈ ws, Closed a) (hw : ws.length = arity ret) :=
      test (us ++ ws) (fun a h => (List.mem_append.mp h).elim (closed a) (cw a))
        (by rw [List.length_append,len,hw,arity])
    obtain ⟨_,h,_⟩ := use (List.replicate _ .stuck) (by
      intro a ha
      obtain rfl := (List.mem_replicate.mp ha).2
      exact fun _ _ => rfl) List.length_replicate
    refine ⟨transfer ret ?_,(h.1.2 vs us fields st valid depth live).2⟩
    intro ws cw hw
    obtain ⟨u,h,obs⟩ := use ws cw hw
    refine ⟨apps u us,(h.1.2 vs us fields st valid depth live).1,?_⟩
    simpa only [apps,List.foldl_append] using obs
termination_by ty

theorem observe {c : Refinement.Context} {op : EvalM Value}
    (test : ∀ us : List Spec.Term, (∀ a ∈ us, Closed a) → us.length = arity out →
      ∃ u, Realizes (Remember p (out.rep c p)) s op u ∧ Observes c (apps t us) (apps u us)) :
    Realizes (Remember p (out.rep c p)) s op t := by
  intro live
  obtain ⟨_,h,_⟩ := test (List.replicate _ .stuck) (by
    intro a ha
    obtain rfl := (List.mem_replicate.mp ha).2
    exact fun _ _ => rfl) List.length_replicate
  refine ⟨transfer out ?_,(h live).2⟩
  intro us cl len
  obtain ⟨u,r,obs⟩ := test us cl len
  exact ⟨u,(r live).1,obs⟩

def Branch (env : Decls) (p : Program) (Γ : List Slot) (f : Expr)
    (name : Name) (k : Nat) (fields : FieldTypes) (h : Slot) (code : Code) (out : MethodResult)
    (head : Locals → List Spec.Term → Spec.Term → Spec.Term := fun _ _ g => g) : Prop :=
  ∀ (vs : Array Value) (σ : Locals), EnoughBytes (contextAt env p) →
    Slots (contextAt env p) p (frame Γ name k fields h) vs σ →
    ∀ d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p (out.rep (contextAt env p) p)) s (eval p d vs code)
      (.app (.app (head (Cases.drop 1 (Cases.drop (Cases.count fields) (Cases.drop 1 σ)))
        ((List.range (Cases.count fields)).reverse.map (Cases.drop 1 σ).subst)
        ((Cases.drop 1 (Cases.drop (Cases.count fields) (Cases.drop 1 σ))).read f))
        (σ.subst (Cases.count fields + 1))) (σ.subst 0))

theorem branch {head : Locals → List Spec.Term → Spec.Term → Spec.Term}
    {name : Name} {k d : Nat} {ts : FieldTypes} {slot : Slot} {x y : Code}
    {vs : List Value} {us : List Spec.Term} {hist : Spec.Term}
    (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ xs ρ)
    (rhs : Branch env p Γ f name k ts slot y out head)
    (valid : Produced p s.constants s.memo)
    (fields : RecordFields (contextAt env p) (ts.reps (contextAt env p)) vs us)
    (obs : ∀ ws : List Spec.Term, (∀ x ∈ ws, Closed x) → ws.length = arity out →
      ∃ a, Closed a ∧ Closed hist ∧ Returns (context env) a [] (.ctor name us) ∧
        Observes (context env) (apps t ws) (apps (.app (.app (head ρ us (ρ.read f)) a) hist) ws))
    (plain : slot.plain)
    (init : ∀ d (s : Store), Produced p s.constants s.memo →
      Realizes (Remember p (slot.rep (contextAt env p) p)) s
        (eval p d (xs.push (.ctor name k vs.toArray) ++ vs.toArray) x) hist) :
    Realizes (Remember p (out.rep (contextAt env p) p)) s
      (eval p d (xs.push (.ctor name k vs.toArray) ++ vs.toArray) (.letE x y)) t := by
  apply observe
  intro ws cw hw
  obtain ⟨a,ca,ch,ret,proof⟩ := obs ws cw hw
  refine ⟨_,?_,proof⟩
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    refine Realizes.bind (init d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro h w ok
    have major := slots.pushTerm (ty := .record name k ts) (v := .ctor name k vs.toArray)
      (s := w) ca (.inl ⟨_,rfl,_,ret,by simpa using fields⟩)
    obtain ⟨σ,frame,shift,args⟩ := Cases.pushWith (methods := true) (fun _ => rfl) w major fields
    have r := rhs _ _ limit (frame.pushParameter ch plain ok.1) d w ok.2
    have drop : Cases.drop 1 (σ.push hist ch) = σ := rfl
    have atMajor : (σ.push hist ch).subst (Cases.count ts + 1) = a := by
      simpa [Cases.drop,Locals.push,Soundness.push] using congrArg (fun u : Locals => u.subst 0) shift
    rw [drop,shift,atMajor,args] at r
    exact r

end Lean.Kernel.VM.Core.Tree
