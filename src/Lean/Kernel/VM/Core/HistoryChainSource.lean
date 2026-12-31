/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-!
For an equation consuming several predecessors, the step can inspect
both components of its history. Check the constructor returned by the
history function, including the recursive occurrence in the second field.
-/

namespace Lean.Kernel.VM.Core.History.Chain
open Lean Refinement Derive BRec
open Soundness (Closed run_ok fill)

abbrev rows : FamilyRows := [(``PProd.mk,[some 0,none])]
abbrev chain (out : MethodResult) := ScalarType.family rows (field out .nil)

theorem entries (c : Refinement.Context) (out : MethodResult) (ts : FieldTypes) :
    (field out ts).reps c = BRec.itemRep c out :: ts.reps c := by cases out <;> rfl

def paired : Head → Head
  | .call 4 [a, h] => .ctor ``PProd.mk [.app (.app (.hole 4) a) h, h]
  | other => other

structure Equations (c : Refinement.Context) (go : Pattern) (s : Scheme) : Prop where
  empty : Derive.run c.env c.limit s.empty (.app go (.hole 2)) = some (paired s.base)
  full : Derive.run c.env c.limit s.full (.app go (.hole 2)) = some (paired (s.step go))

def equations (c : Refinement.Context) (go : Pattern) (s : Scheme) : Option (PLift (Equations c go s)) :=
  if h : Derive.run c.env c.limit s.empty (.app go (.hole 2)) = some (paired s.base) ∧
      Derive.run c.env c.limit s.full (.app go (.hole 2)) = some (paired (s.step go)) then
    some ⟨h.1,h.2⟩
  else none

variable {c : Refinement.Context} {go : Pattern} {m f t a x xs : Spec.Term}

theorem Equations.zero (eq : Equations c go natural) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ret : Returns c t [] (.nat 0)) :
    Returns c (history go m f t) [] (.ctor ``PProd.mk [
      .app (.app f (.const ``Nat.zero 0)) (.const ``PUnit.unit 1),.const ``PUnit.unit 1]) := by
  unfold history
  rw [← rule.filled m f t .stuck]
  apply Returns.of_gives
  exact run_ok (ctx := c.model) (c := natural.empty) (input_closed hm hf ht) (by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩) eq.empty ⟨0,fun _ _ => rfl⟩

theorem Equations.succ {i : Nat} (eq : Equations c go natural) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ret : Returns c t [] (.nat (i+1))) :
    Returns c (history go m f t) [] (.ctor ``PProd.mk [
      .app (.app f (.app (.const ``Nat.succ 0) (.lit (.natVal i)))) (history go m f (.lit (.natVal i))),
      history go m f (.lit (.natVal i))]) := by
  unfold history
  rw [← rule.filled m f t (.lit (.natVal i))]
  apply Returns.of_gives
  exact run_ok (ctx := c.model) (c := natural.full) (input_closed hm hf ht (.lit (.natVal i))) (by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩) eq.full ⟨0,fun _ _ => rfl⟩

theorem Equations.nil (eq : Equations c go list) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ha : Closed a)
    (ret : Returns c t [] (.ctor ``List.nil [])) :
    Returns c (history go m f t a) [] (.ctor ``PProd.mk [
      .app (.app f (.app (.const ``List.nil 1) a)) (.const ``PUnit.unit 1),
      .const ``PUnit.unit 1]) := by
  unfold history
  rw [← rule.filled m f t .stuck a]
  apply Returns.of_gives
  exact run_ok (ctx := c.model) (c := list.empty) (input_closed hm hf ht (a := a) (ha := ha)) (by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩) eq.empty ⟨0,fun _ _ => rfl⟩

theorem Equations.cons (eq : Equations c go list) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ha : Closed a) (hx : Closed x)
    (hxs : Closed xs) (ret : Returns c t [] (.ctor ``List.cons [x,xs])) :
    Returns c (history go m f t a) [] (.ctor ``PProd.mk [
      .app (.app f (.app (.app (.app (.const ``List.cons 1) a) x) xs)) (history go m f xs a),
      history go m f xs a]) := by
  unfold history
  rw [← rule.filled m f t xs a x]
  apply Returns.of_gives
  exact run_ok (ctx := c.model) (c := list.full) (input_closed hm hf ht xs hxs a ha x hx) (by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩) eq.full ⟨0,fun _ _ => rfl⟩

structure PairFields (c : Refinement.Context) (t a b : Spec.Term) : Prop where
  ret : Returns c t [] (.ctor ``PProd.mk [a,b])
  first : Closed a
  second : Closed b

theorem closeFields {u : Spec.Term}
    (ret : Returns c t [] (.ctor ``PProd.mk [.app (.app f x) u,u]))
    (hf : Closed f) (hx : Closed x) (hu : Closed u) :
    PairFields c t (.app (.app f x) u) u :=
  ⟨ret,by intro v i; simp only [Spec.subst,hf v i,hx v i,hu v i],hu⟩

theorem Equations.zeroFields (eq : Equations c go natural) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ret : Returns c t [] (.nat 0)) :
    PairFields c (history go m f t)
      (.app (.app f (.const ``Nat.zero 0)) (.const ``PUnit.unit 1)) (.const ``PUnit.unit 1) :=
  closeFields (eq.zero rule hm hf ht ret) hf (fun _ _ => rfl) (fun _ _ => rfl)

theorem Equations.succFields {i : Nat} (eq : Equations c go natural) {pat : Pattern} {sch : Scheme}
    (rule : Rules c go pat sch) (hm : Closed m) (hf : Closed f) (ht : Closed t)
    (ret : Returns c t [] (.nat (i+1))) :
    PairFields c (history go m f t)
      (.app (.app f (.app (.const ``Nat.succ 0) (.lit (.natVal i)))) (history go m f (.lit (.natVal i))))
      (history go m f (.lit (.natVal i))) :=
  closeFields (eq.succ rule hm hf ht ret) hf (fun _ _ => rfl)
    (rule.history_closed hm hf (fun _ _ => rfl))

theorem Equations.nilFields (eq : Equations c go list) {pat : Pattern} {sch : Scheme} (rule : Rules c go pat sch)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (ha : Closed a)
    (ret : Returns c t [] (.ctor ``List.nil [])) :
    PairFields c (history go m f t a)
      (.app (.app f (.app (.const ``List.nil 1) a)) (.const ``PUnit.unit 1)) (.const ``PUnit.unit 1) :=
  closeFields (eq.nil rule hm hf ht ha ret) hf
    (by intro v i; simp only [Spec.subst,ha v i]) (fun _ _ => rfl)

theorem Equations.consFields (eq : Equations c go list) {pat : Pattern} {sch : Scheme}
    (rule : Rules c go pat sch) (hm : Closed m) (hf : Closed f) (ht : Closed t) (ha : Closed a)
    (hx : Closed x) (hxs : Closed xs) (ret : Returns c t [] (.ctor ``List.cons [x,xs])) :
    PairFields c (history go m f t a)
      (.app (.app f (.app (.app (.app (.const ``List.cons 1) a) x) xs)) (history go m f xs a))
      (history go m f xs a) :=
  closeFields (eq.cons rule hm hf ht ha hx hxs ret) hf
    (by intro v i; simp only [Spec.subst,ha v i,hx v i,hxs v i])
    (rule.history_closed hm hf hxs a ha)

theorem expose {out : MethodResult} {v : Value × Store} {t : Spec.Term}
    (h : ((chain out).rep c).holds v t) :
    ((ScalarType.record ``PProd.mk 0 (field out (.cons (chain out) .nil))).rep c).holds v t := by
  change FamilyValue c rows _ v.1 t at h
  rw [entries] at h
  change (RecordRep c _ _ _).holds v t
  rw [entries]
  cases v with
  | mk v s =>
    change FamilyValue c rows _ v t at h
    cases h with
    | stuck why => exact .inr ⟨why,rfl⟩
    | @ctor tag n row vs us t get ret fields =>
      cases tag with
      | succ i => simp [rows] at get
      | zero =>
        simp [rows] at get
        obtain ⟨rfl,rfl⟩ := get
        cases fields with
        | field first cl rep tail =>
          simp [FieldTypes.reps] at first
          subst_vars
          cases tail with
          | child ct body rest =>
            cases rest
            refine .inl ⟨_,rfl,_,ret,.cons cl rep (.cons ct ?_ .nil)⟩
            intro u
            change FamilyValue c rows ((Core.field out .nil).reps c) _ _
            rw [entries]
            exact body

end Lean.Kernel.VM.Core.History.Chain
