/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Semantics.SetLemmas

/-!
Extra conditions for reduction. `IsModel` constrains a constructor's type
and its recursor, but does not say where `field` reads the constructor arguments.
The projection table supplies the layout of each permitted projection.
-/

@[expose] public section

namespace Lean.Semantics
open SetTheory

universe u
variable {V : Type u} [SetTheory V]

abbrev Interpretation (V : Type u) := Name → List Nat → V

/-- The application condition in con-leche. A proof applies to any argument.
For a graph, the argument must belong to its domain. -/
def AppliesTo (f a : V) : Prop :=
  f = pt ∨ ∃ (F : V → V) (A : V), f = graph F A ∧ IsTy A ∧ a ∈ˢ A

def SpineOk : V → List V → Prop
  | _, [] => True
  | f, a :: as => AppliesTo f a ∧ SpineOk (app f a) as

noncomputable def appList : V → List V → V
  | f, [] => f
  | f, a :: as => appList (app f a) as

structure ProjectionInfo where
  structName : Name
  ctor : Name
  levels : Nat
  numParams : Nat
  numFields : Nat
  idx : Nat

/-- The computational clause of con-leche's `TowerEntryLaw`. We only need
the equation when the projection is data. The argument list includes the
constructor parameters, which precede the fields. -/
def ProjectionLaw (M : Interpretation V) (p : ProjectionInfo) : Prop :=
  ∀ (us : List Nat) (params fields : List V),
    us.length = p.levels → params.length = p.numParams → fields.length = p.numFields →
    SpineOk (M p.ctor us) (params ++ fields) →
    let x := field (p.idx + 1) (appList (M p.ctor us) (params ++ fields))
    x ≠ pt → x = fields.getD p.idx empty

structure ReductionModel (M : Interpretation V) (C : ConstantInfo → Prop)
    (P : ProjectionInfo → Prop) : Prop where
  model : IsModel V M C
  projection : ∀ p, P p → p.idx < p.numFields ∧ ProjectionLaw M p

theorem field_pt (i : Nat) : field i (pt : V) = pt := by
  have hn : ¬ ∃ x y : V, pt = kpair x y := by
    rintro ⟨x, y, h⟩
    exact pt_ne_kpair x y h
  induction i with
  | zero => simp [field, sfst, hn]
  | succ i ih => simpa [field, ssnd, hn] using ih

theorem appList_pt (xs : List V) : appList pt xs = pt := by
  induction xs <;> simp_all [appList, app_pt]

theorem appList_append (f : V) (xs ys : List V) :
    appList f (xs ++ ys) = appList (appList f xs) ys := by
  induction xs generalizing f <;> simp_all [appList]

theorem spine_append (f : V) (xs ys : List V) :
    SpineOk f (xs ++ ys) ↔ SpineOk f xs ∧ SpineOk (appList f xs) ys := by
  induction xs generalizing f <;> simp_all [SpineOk, appList, and_assoc]

theorem applies_lam {A a : V} {F : V → V} (h : AppliesTo (lamV A F) a)
    (hn : lamV A F ≠ pt) : a ∈ˢ A := by
  obtain ⟨G, B, he, _, ha⟩ := h.resolve_left hn
  have eq : lamV A F = graph F A := by
    unfold lamV lamR at *
    split
    · next h => exact (hn (ite_eq_left h)).elim
    · rfl
  have hmem : kpair a (G a) ∈ˢ graph F A := by
    rw [← eq, he]
    exact mem_graph.mpr ⟨a, ha, rfl⟩
  obtain ⟨x, hx, hp⟩ := mem_graph.mp hmem
  rwa [(kpair_inj hp).1]

theorem applies_of_mem {A a f : V} {B : V → V} (hf : f ∈ˢ piV A B)
    (hA : IsTy A) (ha : a ∈ˢ A) : AppliesTo f a := by
  by_cases eq : f = pt
  · exact .inl eq
  unfold piV piR at hf
  split at hf
  · exact (eq (of_truth hf).2).elim
  obtain ⟨hsub, htotal⟩ := mem_piSet.mp hf
  refine Or.inr ⟨app f, A, ?_, hA, ha⟩
  apply SetTheory.ext
  intro p
  rw [mem_graph]
  constructor
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := mem_sigmaPairs.mp (hsub _ hp)
    obtain ⟨z, hz, hu⟩ := htotal x hx
    exact ⟨x, hx, by rw [app_eq_of_unique eq hz hu, hu y hp]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hu⟩ := htotal x hx
    rwa [app_eq_of_unique eq hy hu]

end Lean.Semantics
