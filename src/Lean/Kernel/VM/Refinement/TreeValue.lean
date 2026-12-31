/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Expose exactly one layer of a tree when splitting a match. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed)

def FieldTypes.withChildren (child : ScalarType) : FieldTypes → FieldTypes
  | .nil => .cons child (.cons child .nil)
  | .cons ty tail => .cons ty (tail.withChildren child)
  | .saturated args ty tail => .saturated args ty (tail.withChildren child)
  | .method args out tail => .method args out (tail.withChildren child)

theorem FieldTypes.withChildren_reps (c : Context) (child : ScalarType) (ts : FieldTypes) :
    (ts.withChildren child).reps c = ts.reps c ++ [child.rep c,child.rep c] := by
  induction ts using FieldTypes.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) with
  | nil => rfl
  | cons | saturated | method => simp_all [withChildren,reps]
  | _ => trivial

variable {c : Context} {v : Value × Store} {n tip : Name} {ts : FieldTypes} {t : Spec.Term}

def ScalarType.treeLayer (n tip : Name) (ts : FieldTypes) : ScalarType :=
  .choice (.record tip 1 .nil) (.record n 0 (ts.withChildren (.tree n tip ts)))

theorem TreeValue.fields {vs : List Value} {us : List Spec.Term} {lv rv lt rt}
    (data : RecordFields c (ts.reps c) vs us) (cl : Closed lt) (cr : Closed rt)
    (left : TreeValue c n tip (ts.reps c) lv lt) (right : TreeValue c n tip (ts.reps c) rv rt) :
    RecordFields c ((ts.withChildren (.tree n tip ts)).reps c) (vs ++ [lv,rv]) (us ++ [lt,rt]) := by
  rw [FieldTypes.withChildren_reps]
  generalize eq : ts.reps c = ps at data ⊢
  clear eq
  induction data with
  | nil =>
    apply RecordFields.cons cl (fun _ => left)
    exact .cons cr (fun _ => right) .nil
  | cons cl f _ ih => exact .cons cl f ih

theorem TreeValue.expose (h : ((ScalarType.tree n tip ts).rep c).holds v t) :
    ((ScalarType.treeLayer n tip ts).rep c).holds v t := by
  obtain ⟨x,s⟩ := v
  change TreeValue c n tip _ x t at h
  cases h with
  | stuck => exact .inl (.inr ⟨_,rfl⟩)
  | leaf ret => exact .inl (.inl ⟨_,rfl,_,ret,.nil⟩)
  | fork ret data cl cr l r =>
    exact .inr (.inl ⟨_,rfl,_,ret,by rw [List.toList_toArray];exact fields data cl cr l r⟩)

theorem splitFields {ps : List (ValueRep c)} {l r : ValueRep c}
    {vs : List Value} {ds : List Spec.Term}
    (items : RecordFields c (ps ++ [l,r]) vs ds) :
    ∃ vs' ds' lv rv lt rt, vs = vs' ++ [lv,rv] ∧ ds = ds' ++ [lt,rt] ∧
      RecordFields c ps vs' ds' ∧ Closed lt ∧ Closed rt ∧
      (∀ s, l.holds (lv,s) lt) ∧ (∀ s, r.holds (rv,s) rt) := by
  induction ps generalizing vs ds with
  | nil =>
    cases items with | cons cl left tail =>
      cases tail with | cons cr right last =>
        cases last
        exact ⟨[],[],_,_,_,_,rfl,rfl,.nil,cl,cr,left,right⟩
  | cons a ps ih =>
    cases items with | cons hd v tail =>
      obtain ⟨pre,fields,lv,rv,lt,rt,rfl,rfl,cells,l,r,lh,rh⟩ := ih tail
      exact ⟨_::pre,_::fields,lv,rv,lt,rt,rfl,rfl,.cons hd v cells,l,r,lh,rh⟩

theorem TreeValue.ofNode
    (h : ((ScalarType.record n 0 (ts.withChildren (.tree n tip ts))).rep c).holds v t) :
    ((ScalarType.tree n tip ts).rep c).holds v t := by
  obtain ⟨x,s⟩ := v
  change TreeValue c n tip _ x t
  rcases h with ⟨⟨vs⟩,eq,ds,ret,cells⟩ | ⟨why,eq⟩
  · change x = .ctor n 0 ⟨vs⟩ at eq
    subst x
    change RecordFields c ((ts.withChildren (.tree n tip ts)).reps c) vs ds at cells
    rw [FieldTypes.withChildren_reps] at cells
    obtain ⟨_,_,_,_,_,_,rfl,rfl,data,cl,cr,hl,hr⟩ := splitFields cells
    exact .fork ret data cl cr (hl s) (hr s)
  · change x = .stuck why at eq
    subst x
    exact .stuck why

theorem TreeValue.ofTip (h : ((ScalarType.record tip 1 .nil).rep c).holds v t) :
    ((ScalarType.tree n tip ts).rep c).holds v t := by
  obtain ⟨x,s⟩ := v
  change TreeValue c n tip _ x t
  rcases h with ⟨⟨vs⟩,eq,ds,ret,cells⟩ | ⟨why,eq⟩
  · change x = .ctor tip 1 ⟨vs⟩ at eq
    subst x
    change RecordFields c [] vs ds at cells
    cases cells
    exact .leaf ret
  · change x = .stuck why at eq
    subst x
    exact .stuck why

end Lean.Kernel.VM.Refinement
