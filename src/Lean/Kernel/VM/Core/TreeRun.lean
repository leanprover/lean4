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
import all Lean.Kernel.VM.Refinement.TreeRules
import all Lean.Kernel.VM.Refinement.TreeValue
import all Lean.Kernel.VM.Symbolic

/-! A tree recursion evaluates the minor premise on a reconstructed
constructor and the history of its two children. -/

namespace Lean.Kernel.VM.Core.Tree
open Lean Refinement Derive BRec.Tree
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

def nodeFields (q : BRec.Tree.Shape) (fields : FieldTypes) :=
  fields.withChildren (.tree q.node q.tip fields)

def code (q : BRec.Tree.Shape) (Γ : List Slot) (id : Nat) (a b : Code) :=
  Code.cases q.ind (.var Γ.length) #[q.node,q.tip]
    #[.letE (.lam 1 (jump id Γ.length (Γ.length+1+q.fields))) b, .letE .erased a]

def IsValue (c : Refinement.Context) (x : Value) : ValueRep c where
  holds v _ := v.1 = x
  expand _ _ _ _ h := h

theorem read {c : Refinement.Context} {i d : Nat} {ps : List (ValueRep c)}
    {node tip : Name} {x : Value} (len : xs.size = i) (valid : Produced p s.constants s.memo)
    (item : TreeValue c node tip ps x t) :
    Realizes (Remember p (IsValue c x)) s (demand p d (xs.push x) (.var i)) t := by
  subst i
  cases d with
  | zero => rw [demand.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    have idx : (xs.push x)[xs.size]! = x := by simp
    rw [demand.eq_def]
    simp only [idx]
    cases item <;> exact fun _ => ⟨rfl,valid⟩

theorem run {go : Pattern} {q : BRec.Tree.Shape} {ts : FieldTypes} {a b : Code}
    {x : Value} {prev : Spec.Term}
    (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (link : Loop.Link p id Γ (code q Γ id a b))
    (laws : Laws (context env) q go)
    (layout : q.args = arity out ∧ q.fields = Cases.count ts ∧ q.left = q.fields ∧ q.right = q.fields+1)
    (z : Fixed (context env) q go) (minor : z.minor = ρ.read f)
    (base : Branch env p Γ f q.tip 1 .nil .ignored a out)
    (rhs : Branch env p Γ f q.node 0 (nodeFields q ts) (.children out) b out)
    (visit : Visit) (ct : Closed t) (cp : Closed prev)
    (item : TreeValue (contextAt env p) q.node q.tip (ts.reps (contextAt env p)) x t) :
    Ready env p xs x out (code q Γ id a b) (z.invoke t prev visit) := by
  induction item generalizing prev visit with
  | stuck why =>
    intro d u valid
    rw [← slotRep]
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      refine dispatchVia (out := out) view u
        (read slots.size valid (TreeValue.stuck (c := contextAt env p) (node := q.node)
          (tip := q.tip) (ps := ts.reps _) (t := .stuck) why)) ?_
      exact fun _ _ eq _ => .inr ⟨why,eq⟩
  | leaf ret =>
    intro d u valid
    rw [← slotRep]
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      refine dispatchVia (out := out) view u (read slots.size valid
        (TreeValue.leaf (node := q.node) (ps := ts.reps _) ret)) ?_
      intro v w eq ok
      refine .inl ⟨⟨q.tip,1,.nil⟩,#[],.direct eq,rfl,?_⟩
      rw [slotRep]
      refine branch (hist := .const ``PUnit.unit 1) limit slots base ok .nil ?_ rfl ?_
      · intro ws cw hw
        rw [← minor]
        exact z.observe visit false (laws _ _) ct cp cp cp cw (hw.trans layout.1.symm) (by simp) rfl ret
      intro i s h
      cases i with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ i =>
        rw [eval.eq_def]
        apply Realizes.tick
        exact fun _ => ⟨True.intro,h⟩
  | @fork t vs us lv rv l r ret cells cl cr hl hr left right =>
    have n : (ts.reps (contextAt env p)).length = q.fields := (reps_length ..).trans layout.2.1.symm
    obtain ⟨nv,nu,closed⟩ := Accumulator.sizes cells
    have nd := nu.trans n
    have full : (us ++ [l,r]).length = q.fields+2 ∧
        (us ++ [l,r])[q.left]? = some l ∧ (us ++ [l,r])[q.right]? = some r := by
      rw [layout.2.2.1,layout.2.2.2,← nd]
      simp
    intro d u valid
    rw [← slotRep]
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      refine dispatchVia (out := out) view u (read slots.size valid
        (TreeValue.fork ret cells cl cr hl hr)) ?_
      intro v w eq ok
      refine .inl ⟨⟨q.node,0,.nil⟩,(vs ++ [lv,rv]).toArray,.direct eq,rfl,?_⟩
      rw [slotRep]
      refine branch (hist := z.pair l r) limit slots rhs ok (TreeValue.fields cells cl cr hl hr) ?_ rfl ?_
      · intro ws cw hw
        rw [← minor]
        exact z.observe visit true (laws _ _) ct cl cr cp cw (hw.trans layout.1.symm)
          (by intro u hu; simp at hu; rcases hu with h|rfl|rfl; exact closed _ h; exact cl; exact cr) full ret
      intro i s h
      cases i with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ i =>
        rw [eval.eq_def]
        apply Realizes.tick
        intro _
        refine ⟨?_,h⟩
        rw [show q.fields = vs.toArray.size from (nv.trans n).symm,← List.append_toArray]
        exact select (vs := vs.toArray) (v := .ctor q.node 0 (vs.toArray ++ #[lv,rv])) (s := debit s) view slots.size link (left .left cl cr) (right .right cr cl)

end Lean.Kernel.VM.Core.Tree
