/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
The direct body has a prefix of fixed arguments followed by the major
and a slot for its erased history. A jump changes only the major and drops
the local bindings added while evaluating the successor arm.
-/

namespace Lean.Kernel.VM.Refinement.BRec
open Lean
open Soundness (Closed)

def frame (xs : Array Value) (x : Value) := (xs.push x).push .erased
def moves (i : Nat) (skip : Nat := 0) := #[(i,i+2+skip)]
def body (i : Nat) (arms : Array Code) :=
  Code.cases ``Nat (.var i) #[``Nat.zero, ``Nat.succ] arms

structure Link (p : Program) (id i : Nat) (code : Code) : Prop where
  bound : id < p.decls.size
  op : p.decls[id]!.op = .body code
  arity : p.decls[id]!.arity = i+2

variable {c : Context} {p : Program} {ty : ScalarType} {t : Spec.Term}
  {xs tail : Array Value} {id : Nat} {arms : Array Code} {s : Store}

theorem observes {u : Spec.Term} {x : Code} (h : Ready c p xs x ty u)
    (ret : Observes c t u) : Ready c p xs x ty t := by
  intro d s valid live
  obtain ⟨result, after⟩ := h d s valid live
  exact ⟨ScalarType.observes result ret, after⟩

theorem frame_move (xs pre tail : Array Value) (v w : Value) :
    let env := (frame xs v ++ pre).push w ++ tail
    (env.set! xs.size env[xs.size+2+pre.size]!).shrink (xs.size+2) = frame xs w := by
  dsimp only
  have pos : xs.size + 2 + pre.size < ((frame xs v ++ pre).push w).size := by simp [frame]
  simp only [getElem!_def, Array.getElem?_append_left pos]
  have size : xs.size+2+pre.size = (frame xs v ++ pre).size := by simp [frame]
  have get : ((frame xs v ++ pre).push w)[xs.size+2+pre.size]? = some w := by
    rw [size, Array.getElem?_push_size]
  rw [get]
  apply Array.toList_inj.mp
  simp only [Array.toList_shrink, Array.toList_set!, Array.toList_append, frame,
    Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.set_append_right _ _ (by simp)]
  rw [← Array.length_toList (xs := xs), List.take_length_add_append]
  simp

theorem jump {v w : Value} {code : Code} (pre : Array Value) (link : Link p id xs.size code)
    (prev : Ready c p (frame xs w) code ty t) :
    Ready c p ((frame xs v ++ pre).push w ++ tail) (.jump id (moves xs.size pre.size)) ty t := by
  intro d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    intro live
    have result := prev d (countCall (debit s) id) (by rwa [countCall_constants, countCall_memo])
    simp only [get_bind_eq, entry_eq p _ id link.bound, link.op, link.arity, moves,
      ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
      pure_bind, Id.run_pure, frame_move] at live ⊢
    unfold countCall at result
    split at result <;> rename_i h <;> simp only [h, ite_true] at live ⊢ <;> exact result live

theorem casesNatAt {env : Array Value} {i : Nat} {x : Value} (fields : FieldRules p)
    (get : env[i]! = x)
    (major : (∃ i, x = .nat i) ∨ ∃ e, x = .stuck e)
    (zero : x = .nat 0 → Ready c p env arms[0]! ty t)
    (succ : ∀ i, x = .nat (i+1) →
      Ready c p (env.push (.nat i)) arms[1]! ty t) :
    Ready c p env (body i arms) ty t := by
  intro d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [body, exposeSlot_demand]
    apply Realizes.tick
    intro live
    cases d with
    | zero =>
      simp only [demand_step, bind_eq, exhausted, fields.stuck] at live
      exact False.elim (live rfl)
    | succ d =>
      simp only [demand_step, pure_bind, get] at live ⊢
      rcases major with ⟨_|i,rfl⟩ | ⟨e,rfl⟩
      · simp only [pure_bind, fields.zero, List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.zero = some 0 by simp [List.idxOf?_cons]] at live ⊢
        exact zero rfl (d+1) (debit s) valid live
      · simp only [pure_bind, fields.succ, List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.succ = some 1 by simp [List.idxOf?_cons]] at live ⊢
        exact succ i rfl (d+1) (debit s) valid live
      · simp only [pure_bind, fields.stuck]
        exact ⟨ty.stuck _ _ _ _, valid⟩

theorem casesNat (xs : Array Value) (fields : FieldRules p) {x : Value}
    (major : (∃ i, x = .nat i) ∨ ∃ e, x = .stuck e)
    (zero : x = .nat 0 → Ready c p (frame xs (.nat 0)) arms[0]! ty t)
    (succ : ∀ i, x = .nat (i+1) →
      Ready c p ((frame xs (.nat (i+1))).push (.nat i)) arms[1]! ty t) :
    Ready c p (frame xs x) (body xs.size arms) ty t := by
  apply casesNatAt (x := x) fields (by simp [frame,getElem!_def,Array.getElem?_push_lt]) major
  · intro eq
    subst x
    exact zero rfl
  · intro i eq
    subst x
    exact succ i rfl

def permits (Γ : List Slot) (i : Nat) : Code → Bool
  | .var j => i == j
  | .erased => (Γ[Γ.length - 1 - i]? matches some (.value .erased) | some (.typeHint _))
  | _ => false

structure Forward (Γ : List Slot) (args : List Code) where
  pre : List Code
  len : pre.length = Γ.length
  shape : args = pre ++ [.var Γ.length, .erased]
  valid : ∀ i (h : i < pre.length), permits Γ i pre[i]

def forwarded (Γ : List Slot) (args : List Code) : Option (Forward Γ args) := do
  let pre := args.take Γ.length
  if len : pre.length = Γ.length then
    match tail : args.drop Γ.length with
    | [.var j, .erased] =>
      if pos : j = Γ.length then
        if ok : (List.range pre.length).all (fun i => (pre[i]?).any (permits Γ i)) then
          return ⟨pre, len, by
            subst j
            exact (List.take_append_drop Γ.length args).symm.trans (by rw [tail]), fun i h => by
              simpa [List.getElem?_eq_getElem h] using List.all_eq_true.mp ok i (List.mem_range.mpr h)⟩
        else none
      else none
    | _ => none
  else none

def copyRep (c : Context) (v : Value) : ValueRep c where
  holds result _ := result.1 = v
  expand _ _ _ _ h := h

def value (env : Array Value) : Code → Value
  | .var i => env[i]!
  | _ => .erased

def simple : Code → Bool
  | .erased | .var _ => true
  | _ => false

theorem forwardPrefix {tail : List Code} {env vs : Array Value} {args : List Code}
    {post : Array Value → Store → Prop} (c : Context) (ok : ∀ a ∈ args, simple a)
    (valid : Produced p s.constants s.memo)
    (last : ∀ u : Store, Produced p u.constants u.memo →
      Arguments p env post u (vs ++ (args.map (value env)).toArray) tail) :
    Arguments p env post s vs (args ++ tail) := by
  induction args generalizing vs s with
  | nil => simpa using last s valid
  | cons a args ih =>
    refine Arguments.cons (R := Remember p (copyRep c (value env a))) (term := .stuck) ?_ ?_
    · intro u k eq
      have valid' : Produced p u.constants u.memo := by
        change Produced p u.toMemory.constants u.toMemory.memo
        rwa [eq]
      cases k with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ k =>
        have head := ok a (by simp)
        unfold simple at head
        split at head <;> try contradiction
        all_goals rw [eval.eq_def]; apply Realizes.tick; exact fun _ => ⟨rfl, valid'⟩
    · rintro x u ⟨hx,valid⟩
      change x = value env a at hx
      subst x
      apply ih (fun b h => ok b (List.mem_cons_of_mem _ h)) valid
      intro w prev
      specialize last w prev
      rw [List.map_cons, List.toArray_cons, ← Array.append_assoc] at last
      exact last

theorem forward {env vs : Array Value} {args : List Code}
    {post : Array Value → Store → Prop} (c : Context) (ok : ∀ a ∈ args, simple a)
    (valid : Produced p s.constants s.memo)
    (last : ∀ u : Store, Produced p u.constants u.memo →
      post (vs ++ (args.map (value env)).toArray) u) :
    Arguments p env post s vs args := by
  rw [← List.append_nil args]
  exact forwardPrefix c ok valid (fun u h => .nil (last u h))

variable {Γ : List Slot} {args : Array Code} {inputs : List Code}

def Forward.copy (pass : Forward Γ inputs) (env : Array Value) :=
  (pass.pre.map (value env)).toArray

theorem Forward.size (pass : Forward Γ inputs) (env : Array Value) :
    (pass.copy env).size = Γ.length := by simp [copy, pass.len]

theorem call {x : Value} {code : Code} (link : Link p id Γ.length code)
    (pass : Forward Γ args.toList) (size : xs.size = Γ.length)
    (ready : Ready c p (frame (pass.copy (xs.push x)) x) code ty t) :
    Ready c p (xs.push x) (.call id args) ty t := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine Realizes.evalBody link.bound link.op (by simp [link.arity]) ?_
    refine forward c ?_ valid ?_
    · intro a ha
      rw [pass.shape, List.mem_append] at ha
      rcases ha with hl | hr
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have h := pass.valid i hi
        generalize pass.pre[i] = arg at h ⊢
        unfold permits at h
        split at h <;> first | rfl | contradiction
      · simp at hr
        rcases hr with rfl | rfl <;> rfl
    · intro u ok
      rw [pass.shape, List.map_append, Array.empty_append, ← List.append_toArray]
      have h : value (xs.push x) (.var Γ.length) = x := by simp [value, ← size]
      simp only [List.map_cons, List.map_nil, h]
      have eq : (pass.pre.map (value (xs.push x))).toArray ++ #[x,value (xs.push x) .erased] =
          frame (pass.copy (xs.push x)) x := by
        simp only [frame, Array.push_eq_append, Array.append_assoc, Forward.copy]
        rfl
      rw [eq]
      refine ⟨by simp [frame, pass.size, link.arity], fun k => ready k _ ?_⟩
      rwa [countCall_constants, countCall_memo]

end Lean.Kernel.VM.Refinement.BRec
