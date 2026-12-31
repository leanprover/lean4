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

/-! A recursive projection requests only the selected child. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def request (j i : Nat) := Code.app (.var j) #[.lit (.natVal i)]

theorem requestSound {c : Refinement.Context} {p : Program} {Γ : List Slot} {i j : Nat}
    {out : MethodResult} {slot : Slot} (term : Locals → Spec.Term)
    (atSlot : Γ[j]? = some slot) (plain : slot.plain)
    (use : ∀ (v : Value) (s : Store) (ρ : Locals), (slot.rep c p).holds (v,s) (ρ.subst j) →
      ∀ d u, Produced p u.constants u.memo →
        Realizes (Remember p (out.rep c p)) u (Lean.Kernel.VM.apply p d v #[.nat i]) (term ρ)) :
    ∀ {xs ρ}, EnoughBytes c → Slots c p Γ xs ρ → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (out.rep c p)) s (eval p d xs (request (Γ.length-1-j) i)) (term ρ) := by
  intro xs ρ limit slots d s valid
  cases d with
  | zero => rw [request,eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [request,eval_app]
    apply Realizes.tick
    refine Realizes.bind ((Parameter.var (c := c) (p := p) plain atSlot).sound limit slots d _ valid)
      (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro v u h
    cases d with
    | zero =>
      intro live
      have l := (NoRefuel.apply _ _ _ _).start live
      rw [evalArgs.eq_def] at l
      exact False.elim (l rfl)
    | succ d =>
      have arg : evalArgs p (d+1) xs #[.lit (.natVal i)] = pure #[.nat i] := by
        rw [evalArgs.eq_def]
        rfl
      rw [arg,pure_bind]
      exact use v u ρ h.1 _ _ h.2

theorem requestAt {c : Refinement.Context} {p : Program} {Γ : List Slot} {i j : Nat}
    {out : MethodResult} {slot : Slot} {e : Expr}
    (atSlot : Γ[j]? = some slot) (plain : slot.plain)
    (use : ∀ (v : Value) (s : Store) (ρ : Locals), (slot.rep c p).holds (v,s) (ρ.subst j) →
      ∀ d u, Produced p u.constants u.memo →
        Realizes (Remember p (out.rep c p)) u (Lean.Kernel.VM.apply p d v #[.nat i]) (ρ.read e)) :
    Parameter c p Γ (request (Γ.length-1-j) i) e out.slot := by
  refine ⟨by cases out <;> rfl,?_⟩
  intro xs ρ limit slots d s valid
  rw [show out.slot.rep c p = out.rep c p by cases out <;> rfl]
  exact requestSound (out := out) (fun ρ => ρ.read e) atSlot plain use limit slots d s valid

theorem requestChild {c : Refinement.Context} {p : Program} {Γ : List Slot} {i j : Nat}
    {out : MethodResult} (atSlot : Γ[j]? = some (.children out)) (side : i < 2) :
    Parameter c p Γ (request (Γ.length-1-j) i)
      (.proj ``PProd 0 (.proj ``PProd i (.bvar j))) out.slot := by
  exact requestAt atSlot rfl (fun _ _ _ h => h i side)

theorem requestSibling {c : Refinement.Context} {p : Program} {Γ : List Slot} {i j : Nat}
    {left right : MethodResult} (atSlot : Γ[j]? = some (.siblings left right)) (side : i < 2) :
    Parameter c p Γ (request (Γ.length-1-j) i)
      (.proj ``PProd i (.proj ``PProd 0 (.bvar j))) (if i = 0 then left else right).slot :=
  requestAt atSlot rfl (fun _ _ _ h => h i side)

theorem requestOnly {c : Refinement.Context} {p : Program} {Γ : List Slot} {j : Nat}
    {out : MethodResult} (atSlot : Γ[j]? = some (.child out)) :
    Parameter c p Γ (request (Γ.length-1-j) 0)
      (.proj ``PProd 0 (.bvar j)) out.slot :=
  requestAt atSlot rfl (fun _ _ _ h => h)

theorem requestDelayed {c : Refinement.Context} {p : Program} {Γ : List Slot} {j n : Nat}
    {out : MethodResult} (atSlot : Γ[j]? = some (.delayed out n)) :
    Parameter c p Γ (request (Γ.length-1-j) n) (.bvar j) out.slot :=
  requestAt atSlot rfl (fun _ _ _ h => h)

theorem requestBelow {c : Refinement.Context} {p : Program} {Γ : List Slot} {i j offset : Nat}
    {out : MethodResult} {e : Expr} (atSlot : Γ[j]? = some (.below out offset))
    (red : ∀ ρ : Locals, Reduces c (ρ.read e) (previousResult i (ρ.subst j))) :
    Parameter c p Γ (request (Γ.length-1-j) (HistoryQuery.read.index (offset+i))) e out.slot :=
  requestAt atSlot rfl (fun _ _ ρ h d u ok => by
    have step := h .read i d u ok
    rw [HistoryQuery.read_eq] at step
    exact step.expand (red ρ))

def digits (q : HistoryQuery) : List Bool → List Nat
  | [] => match q with
    | .read => []
    | .inspect => [2]
  | b::bs => b.toNat :: digits q bs

def steps (ns : List Nat) := (ns.map (fun n => Code.lit (.natVal n))).toArray

def treeRequest (j : Nat) (bs : List Bool) (q : HistoryQuery := .read) :=
  Code.app (.var j) #[.list (steps (digits q bs))]

theorem evalSteps {p : Program} {xs : Array Value} {d : Nat} (bs : List Nat) :
    evalArgs p (d+1) xs (steps bs) = pure (bs.map (Value.nat)).toArray := by
  rw [evalArgs.eq_def]
  simp only [PackedCtor.inputs, steps, ← Array.forIn_toList, Array.emptyWithCapacity_eq,
    bind_pure]
  conv => rhs; arg 1; rw [← Array.empty_append (xs := (bs.map (Value.nat)).toArray)]
  generalize (#[] : Array Value) = acc
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.forIn_cons,PackedCtor.one,pure_bind]
    rw [ih,List.toArray_cons,← Array.append_assoc]
    rfl

theorem pathValue (q : HistoryQuery) (bs : List Bool) :
    ((digits q bs).map Value.nat).toArray.foldr
      (fun x xs => Value.ctor ``List.cons 1 #[x,xs]) (.ctor ``List.nil 0 #[]) = treePath q bs := by
  simp only [← Array.foldr_toList]
  induction bs with
  | nil => cases q <;> rfl
  | cons _ _ ih => simp only [digits,List.map_cons,List.foldr_cons,ih,treePath]

theorem treeRequestSound {c : Refinement.Context} {p : Program} {Γ : List Slot} {j : Nat}
    {out : MethodResult} {q : HistoryQuery} {bs : List Bool} {slot : Slot} (term : Locals → Spec.Term)
    (atSlot : Γ[j]? = some slot) (plain : slot.plain)
    (use : ∀ (v : Value) (s : Store) (ρ : Locals), (slot.rep c p).holds (v,s) (ρ.subst j) →
      ∀ d u, Produced p u.constants u.memo →
        Realizes (Remember p (out.rep c p)) u (Lean.Kernel.VM.apply p d v #[treePath q bs]) (term ρ)) :
    ∀ {xs ρ}, EnoughBytes c → Slots c p Γ xs ρ → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (out.rep c p)) s (eval p d xs (treeRequest (Γ.length-1-j) bs q)) (term ρ) := by
  intro xs ρ limit slots d s valid
  cases d with
  | zero => rw [treeRequest,eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [treeRequest,eval_app]
    apply Realizes.tick
    refine Realizes.bind ((Parameter.var (c := c) (p := p) plain atSlot).sound limit slots d _ valid)
      (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro v u h
    cases d with
    | zero =>
      intro live
      have l := (NoRefuel.apply _ _ _ _).start live
      rw [evalArgs.eq_def] at l
      exact False.elim (l rfl)
    | succ d =>
      have arg : evalArgs p (d+1) xs #[.list (steps (digits q bs))] =
          (do return #[← eval p d xs (.list (steps (digits q bs)))]) := by
        rw [evalArgs.eq_def]
        rfl
      rw [arg,bind_assoc]
      simp only [pure_bind]
      let path : ValueRep c := ⟨fun x _ => x.1 = treePath q bs,fun _ _ _ _ h => h⟩
      refine Realizes.bind (t := .stuck) (R := Remember p path) ?_ (fun _ => .apply _ _ _ _) ?_
      · cases d with
        | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
        | succ d =>
          rw [eval.eq_def]
          apply Realizes.tick
          cases d with
          | zero =>
            intro live
            simp only [bind_eq,evalArgs.eq_def] at live
            exact False.elim (live rfl)
          | succ d =>
            simp only [evalSteps,pure_bind,pathValue]
            exact fun _ => ⟨rfl,h.2⟩
      · intro x w hx
        have eq : x = treePath q bs := hx.1
        rw [eq]
        exact use v u ρ h.1 _ _ hx.2

theorem requestTree {c : Refinement.Context} {p : Program} {Γ : List Slot} {j : Nat}
    {out : MethodResult} {e : Expr} {bs pre : List Bool} {shape root : BelowShape}
    (atSlot : Γ[j]? = some (.treeBelow out shape root pre))
    (red : ∀ ρ : Locals, Reduces c (ρ.read e) (treeResult bs (ρ.subst j))) :
    Parameter c p Γ (treeRequest (Γ.length-1-j) (pre ++ bs)) e out.slot := by
  refine ⟨by cases out <;> rfl,?_⟩
  intro xs ρ limit slots d s valid
  rw [show out.slot.rep c p = out.rep c p by cases out <;> rfl]
  refine treeRequestSound (out := out) (fun ρ => ρ.read e) atSlot rfl ?_ limit slots d s valid
  intro v u ρ h k w ok
  exact (h .read bs k w ok).expand (red ρ)

theorem requestTreeDelayed {c : Refinement.Context} {p : Program} {Γ : List Slot} {j : Nat}
    {out : MethodResult} {bs : List Bool} (atSlot : Γ[j]? = some (.treeDelayed out bs)) :
    Parameter c p Γ (treeRequest (Γ.length-1-j) bs) (.bvar j) out.slot := by
  refine ⟨by cases out <;> rfl,?_⟩
  intro xs ρ limit slots d s valid
  rw [show out.slot.rep c p = out.rep c p by cases out <;> rfl]
  exact treeRequestSound (out := out) (fun ρ => ρ.read (.bvar j)) atSlot rfl
    (fun _ _ _ h => h) limit slots d s valid

end Lean.Kernel.VM.Core
