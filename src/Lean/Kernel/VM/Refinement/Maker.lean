/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Scalar

import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Partial
import all Lean.Kernel.VM.Refinement.Curry

/-! A partially applied constructor can be passed through a polymorphic function. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {Γ : List Slot} {xs : Array Code}
  {e : Expr} {i d k tag start count : Nat} {args params : FieldTypes} {n : Name} {es : List Expr}

theorem Slot.independent (slot : Slot) (c : Context) (p : Program) :
    Independent (slot.rep c p) := by
  intro v u t h w
  cases slot with
  | value ty => exact ScalarType.restate (ty := ty) h _
  | _ => exact h

theorem Parameter.memo {slot : Slot} {body : Code} (entry : MemoBody p i body)
    (code : Parameter c p Γ body e slot) : Parameter c p Γ (.memo i body) e slot := by
  refine ⟨code.plain,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d => exact Realizes.memo valid entry (code.sound limit slots) (slot.independent c p)

theorem Parameter.constant {slot : Slot} {body : Code} (bound : Nullary p i body)
    (code : Parameter c p [] body e slot) : Parameter c p Γ (.call i #[]) e slot := by
  refine ⟨code.plain,?_⟩
  intro env ρ limit slots d s valid
  refine Realizes.nullary valid bound ?_ ?_
  · exact fun k t prev => code.sound limit (Slots.noVars c _) k t prev
  · exact slot.independent c p

theorem fieldsStrict {vs : List Value} {us : List Spec.Term} (s : Store)
    (h : RecordFields c (args.reps c) vs us) :
    vs.length = Cases.count args ∧ us.length = Cases.count args ∧ Strict vs.toArray := by
  induction vs generalizing args us with
  | nil =>
    cases args <;> cases h
    exact ⟨rfl,rfl,Strict.empty⟩
  | cons v vs ih =>
    cases args with
    | nil => cases h
    | cons ty args =>
      cases h with
      | cons _ head rest =>
        obtain ⟨len,sz,strict⟩ := ih rest
        refine ⟨congrArg Nat.succ len,congrArg Nat.succ sz,?_⟩
        intro i j
        cases i with
        | zero => exact ScalarType.notThunk (ty := ty) (head s) j
        | succ i => simpa [getElem!_def] using strict i j

    | method _ _ _ | saturated _ _ _ =>
      cases h with
      | cons _ head rest =>
        obtain ⟨len,sz,strict⟩ := ih rest
        refine ⟨congrArg Nat.succ len,congrArg Nat.succ sz,?_⟩
        intro i j
        cases i with
        | zero => exact (head s).1 j
        | succ i => simpa [getElem!_def] using strict i j

def FieldTypes.concat : FieldTypes → FieldTypes → FieldTypes
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (concat xs ys)
  | .saturated a r xs, ys => .saturated a r (concat xs ys)
  | .method a r xs, ys => .method a r (concat xs ys)

theorem FieldTypes.reps_concat (c : Context) (a b : FieldTypes) :
    (a.concat b).reps c = a.reps c ++ b.reps c := by
  induction a using FieldTypes.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) <;>
    simp_all [FieldTypes.concat, FieldTypes.reps]

theorem ctorCallback {ret : FieldTypes}
    (site : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (layout : RecordLayout c p i n k tag start (es.length + Cases.count args))
    (pos : Cases.count args ≠ 0) (items : Components c p Γ params xs.toList es)
    (len : xs.size = es.length)
    (out : ∀ ctx, ret.reps ctx = ((params.reps ctx) ++ (args.reps ctx)).drop start) :
    Callback c p Γ (.call i xs) e args (.record n tag ret) := by
  constructor
  intro env ρ limit slots d s valid
  have arity := layout.len
  rw [site ρ]
  refine Callback.capture layout.bound (by omega) (by rw [layout.op];rfl) (by omega) ?_
  apply items.arguments (s := debit s) limit slots valid Strict.empty
  intro vs u prev nvs strict init
  simp only [List.nil_append]
  refine ⟨by simp [nvs,len],prev,?_⟩
  intro ws us fields s' good depth
  obtain ⟨sz,ls,_⟩ := fieldsStrict s' fields
  simp only [Array.length_toList] at sz
  let ts := es.map ρ.read ++ us
  let all := (Array.mk vs) ++ ws
  have total : RecordLayout c p i n k tag start ts.length := by simpa [ts,ls]
  have cut : all.size = (ts.take start).length + (ts.drop start).length := by
    rw [← List.length_append, List.take_append_drop]
    simp [all,ts,nvs,ls,sz]
  have data : RecordFields c (ret.reps c) (all.extract start all.size).toList (ts.drop start) := by
    rw [out, Array.toList_extract, List.extract_eq_take_drop,
      ← Array.length_toList (xs := all), ← List.length_drop,List.take_length]
    rw [show all.toList = vs ++ ws.toList by simp [all]]
    exact (init.append fields).drop start
  have result := Realizes.callCtor (d := depth) (s := s') (xs := all)
    (fields := fun xs t ts => Produced p t.constants t.memo ∧ Strict xs ∧
      RecordFields c (ret.reps c) xs.toList ts)
    total.link cut (by rw [cut,← total.link.len]; omega) (by
      refine ⟨by rwa [countCall_constants,countCall_memo],?_,data⟩
      simpa only [Array.toArray_toList] using (fieldsStrict s' data).2.2)
    (by intro vs t i j k fields thunk; exact False.elim (fields.2.1 i j thunk))
  rw [List.take_append_drop] at result
  simp only [apps,ts,List.foldl_append] at result
  intro live
  obtain ⟨ts, ret, vs, eq, after, _, fields⟩ := result live
  exact ⟨.inl ⟨vs, eq, ts, ret, fields⟩, after⟩

theorem repsSize {cs : List Code} (ctx : Context) (items : Components c p Γ params cs es) :
    (params.reps ctx).length = es.length := by
  induction items with
  | adapt _ eq _ ih => rw [reps_length, ← eq, ← reps_length ctx, ih]
  | entry eq _ _ _ _ ih => rw [reps_length,eq,← reps_length ctx,ih]; rfl
  | _ => simp_all [FieldTypes.reps]

theorem existsCount (n : Nat) : ∃ args, Cases.count args = n := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    obtain ⟨args,rfl⟩ := ih
    exact ⟨.cons .erased args,rfl⟩

theorem Parameter.maker (site : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (layout : RecordLayout c p i n k tag start (start+count)) (pos : count ≠ 0)
    (items : Components c p Γ params xs.toList es) (skip : es.length = start)
    (len : xs.size = start) : Parameter c p Γ (.call i xs) e (.maker n tag count) := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid live
  have use (args : FieldTypes) (h : Cases.count args = count) :=
    (ctorCallback (args := args) (ret := args) site (by rwa [skip,h]) (by rwa [h])
      items (len.trans skip.symm) (by
        intro ctx
        have size : (params.reps ctx).length = start := by
          rw [← skip]
          exact repsSize ctx items
        rw [← size,List.drop_left])).sound limit slots d s valid live
  obtain ⟨args,h⟩ := existsCount count
  exact ⟨fun a h => (use a h).1,(use args h).2⟩

end Lean.Kernel.VM.Refinement
