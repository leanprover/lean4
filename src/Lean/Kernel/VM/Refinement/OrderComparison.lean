/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.IntegerCode
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.IntegerNeg
import all Lean.Kernel.VM.Refinement.Symbolic

/-! The sign of a checked sum suffices for both integer comparisons. -/

namespace Lean.Kernel.VM.Refinement.Integer.Order
open Lean Derive
open Soundness (Closed fill holds slots slots_closed)

variable {c : Context} {t u a b : Spec.Term} {s : Store}

def result (c : Context) (ans : Bool) : Bool :=
  let facts := test (!ans)
  match view c facts (.app (.const ``Int.decNonneg 0) (.hole 0)) with
  | some (.ctor ``Decidable.intro [v,pf]) =>
    v.bounded 0 && pf.bounded 0 && decide (view c facts v = some (.ctor (boolName ans) []))
  | _ => false

def components (c : Context) : Bool :=
  (Definition.checkBody c.env ``Int.sub 0 Arithmetic.subBody).isSome &&
  decide (view c [] (.app (.app minus (.hole 4)) (.hole 5)) = some (.binary ``Int.sub)) &&
  decide (Arithmetic.resolves c) && checkNeg c true && result c false && result c true

def standard (c : Context) : Bool :=
  Arithmetic.validate c .add (.const ``Int.add []) && components c

def literal (c : Context) : Bool :=
  match view c [] one with
  | some (.ctor ``Int.ofNat [p]) => p.bounded 0 && decide (view c [] p = some (.num 1))
  | _ => false

def extra (c : Context) (strict : Bool) : Bool :=
  (Definition.checkBody c.env (name strict) 0 (body strict)).isSome && (!strict || literal c)

def validate (c : Context) (strict : Bool) := standard c && extra c strict

def baseOrder (c : Context) (sum := Arithmetic.addition c) : Option (PLift (standard c = true)) := do
  let ⟨ok⟩ ← sum
  if h : components c then return ⟨Bool.and_eq_true_iff.mpr ⟨ok,h⟩⟩ else none

def certify (c : Context) (strict : Bool) (base := baseOrder c) :
    Option (PLift (validate c strict = true)) := do
  let ⟨common⟩ ← base
  if ok : extra c strict then return ⟨Bool.and_eq_true_iff.mpr ⟨common, ok⟩⟩
  else none

theorem result_ok {ans : Bool}
    (ct : Closed t) (ca : Closed a) (ret : Returns c t [] (.ctor (ctor (!ans)) [a]))
    (checked : result c ans) :
    (decision.rep c).holds (.dec ans,s) (.app (.const ``Int.decNonneg 0) t) := by
  let σ := slots t a t t t t t
  have hc := slots_closed ct ca ct ct ct ct ct
  have ok : holds c.model σ (test (!ans)) := by
    intro z hz
    cases List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩
  simp only [result] at checked
  split at checked
  · rename_i v pf eq
    simp only [Bool.and_eq_true] at checked
    have obj : Returns c (fill σ (.app (.const ``Int.decNonneg 0) (.hole 0))) []
        (.ctor ``Decidable.intro [fill σ v,fill σ pf]) :=
      view_ok hc ok eq ⟨0,fun _ _ => rfl⟩
    have field : Returns c (fill σ v) [] (boolHead ans) :=
      view_ok hc ok (of_decide_eq_true checked.2) ⟨0,fun _ _ => rfl⟩
    refine .inl ⟨#[.bool ans,.erased], ?_, _, obj, ?_⟩
    · cases ans <;> rfl
    · exact .cons (Soundness.fill_closed hc checked.1.1) (fun _ => .inl ⟨_,rfl,field⟩)
        (.cons (Soundness.fill_closed hc checked.1.2) (fun _ => .inl rfl) .nil)
  · exact False.elim (Bool.false_ne_true checked)

def diff (u t : Spec.Term) : Spec.Term := .app (.app (fill (fun _ => .stuck) minus) u) t

theorem subtract {v : Spec.Value}
    (ok : view c [] (.app (.app minus (.hole 4)) (.hole 5)) = some (.binary ``Int.sub))
    (cu : Closed u) (ct : Closed t) (ret : Returns c (bin ``Int.sub u t) [] v) :
    Returns c (diff u t) [] v := by
  obtain ⟨k,hk⟩ := ret.unapp.unapp.eventually
  have closed := slots_closed cu ct cu ct cu ct cu
  exact view_ok closed (by simp [Soundness.holds]) ok ⟨k,fun m hm => hk (m+1) (by omega)⟩

def comparison (t u : Spec.Term) : Spec.Term :=
  .app (.const ``Int.decNonneg 0) (diff u t)

theorem standard_ok {i j : Int} (limit : EnoughBytes c) (ok : standard c)
    (ct : Closed t) (cu : Closed u) (ca : Closed a) (cb : Closed b)
    (bi : intField (-i) < cap) (bj : intField j < cap)
    (hi : Returns c t [] (.ctor (intCtor i) [a])) (fx : Returns c a [] (.nat (intField i)))
    (hj : Returns c u [] (.ctor (intCtor j) [b])) (fy : Returns c b [] (.nat (intField j))) :
    (decision.rep c).holds (.dec (decide (i ≤ j)),s) (comparison t u) := by
  simp only [standard,components,Bool.and_eq_true,Option.isSome_iff_exists,decide_eq_true_eq,
    and_assoc] at ok
  obtain ⟨add,⟨⟨defn⟩,_⟩,sub,alias,neg,no,yes⟩ := ok
  let ρ := Locals.empty.push t ct
  have closed := ρ.read_closed (negSource true (.bvar 0))
  obtain ⟨p,cp,h,f⟩ := negateField neg limit ρ (.bvar 0) (i := i) ((bounded_iff _).2 bi) ca hi fx
  obtain ⟨w,cw,sum,_⟩ := Arithmetic.validated ρ limit add cu closed cb cp bj bi hj fy h f
  have sign : intCtor (j + -i) = ctor (!decide (i ≤ j)) := by
    have eq : decide (i ≤ j) = decide (0 ≤ j + -i) := by apply decide_eq_decide.mpr; omega
    rw [eq]
    generalize j + -i = v
    cases v <;> simp [intCtor,ctor]
  have cd : Closed (diff u t) :=
    Soundness.fill_closed (p := .app (.app minus (.hole 0)) (.hole 1))
      (slots_closed cu ct cu ct cu ct cu) rfl
  apply result_ok cd cw _ (by cases decide (i ≤ j) <;> assumption)
  rw [← sign]
  apply subtract sub cu ct
  apply Reduces.pair (x := u) (y := t) (defn.reduces (c := c) rfl)
  simp only [Spec.term,Arithmetic.add,negSource,Spec.read,Spec.subst,ite_true,BEq.rfl,cu t 0,
    show 0 < (2 : Nat) from by decide,show (0 == (1 : Nat)) = false from rfl, Bool.false_eq_true,ite_false]
  exact Arithmetic.add_ok alias cu closed sum

def shiftedTerm (t : Spec.Term) := fill (fun _ => t) increment

theorem shifted_ok {i : Int} (limit : EnoughBytes c) (base : standard c) (ok : literal c)
    (ct : Closed t) (ca : Closed a) (small : intField i < cap)
    (hi : Returns c t [] (.ctor (intCtor i) [a])) (fx : Returns c a [] (.nat (intField i))) :
    ∃ r, Closed r ∧ Returns c (shiftedTerm t) [] (.ctor (intCtor (i+1)) [r]) ∧
      Returns c r [] (.nat (intField (i+1))) := by
  simp only [standard,components,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at base
  obtain ⟨sumOK,_,_,alias,_⟩ := base
  unfold literal at ok
  split at ok
  · rename_i p hp
    have ⟨bound,hp'⟩ := Bool.and_eq_true_iff.mp ok
    have closed : ∀ i : Nat, Closed ((fun _ => t) i) := fun _ => ct
    have holds : Soundness.holds c.model (fun _ => t) [] := by simp [Soundness.holds]
    have right := view_ok closed holds hp (v := .ctor _ _) ⟨0,fun _ _ => rfl⟩
    have nat := view_ok closed holds (of_decide_eq_true hp') (v := .nat 1) ⟨0,fun _ _ => rfl⟩
    have oneClosed := Soundness.fill_closed (p := one) closed rfl
    have fits : 1 < cap := Nat.one_lt_pow (by decide : Scalar.maxBits ≠ 0) (by decide : 1 < 2)
    obtain ⟨w,cw,sum,field⟩ := Arithmetic.validated .empty (j := 1) limit sumOK ct oneClosed ca
      (Soundness.fill_closed closed bound) small fits hi fx right nat
    refine ⟨w,cw,Arithmetic.add_ok alias ct oneClosed sum, field ?_⟩
    change intField (i+1) ≤ cap
    cases i with
    | ofNat x => exact small
    | negSucc x =>
      cases x with
      | zero => exact Nat.zero_le _
      | succ x => exact Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self x) small)
  · exact False.elim (Bool.false_ne_true ok)

theorem sound {i j : Int} {strict : Bool} (limit : EnoughBytes c) (ok : validate c strict)
    (ct : Closed t) (cu : Closed u) (ca : Closed a) (cb : Closed b)
    (bi : Scalar.bounded i.natAbs) (bj : Scalar.bounded j.natAbs)
    (hi : Returns c t [] (.ctor (intCtor i) [a])) (fx : Returns c a [] (.nat (intField i)))
    (hj : Returns c u [] (.ctor (intCtor j) [b])) (fy : Returns c b [] (.nat (intField j))) :
    (decision.rep c).holds (.dec (answer strict i j),s) (bin (name strict) t u) := by
  simp only [validate,extra,Bool.and_eq_true, Option.isSome_iff_exists] at ok
  obtain ⟨base, ⟨⟨defn⟩,_⟩, err⟩ := ok
  have red := Reduces.pair (x := t) (y := u) (defn.reduces (c := c) (by cases strict <;> rfl))
  apply (decision.rep c).expand red
  cases strict
  · change (decision.rep c).holds _ (comparison (Spec.subst t u) u)
    rw [ct u 0]
    have bound : intField (-i) < cap := field_bound (by simpa only [Int.natAbs_neg] using bi)
    exact standard_ok limit base ct cu ca cb bound (field_bound bj) hi fx hj fy
  · simp only [Bool.not_true,Bool.false_or] at err
    have small := field_bound bi
    obtain ⟨r,cr,hr,fr⟩ := shifted_ok limit base err ct ca small hi fx
    have closed : Closed (shiftedTerm t) := Soundness.fill_closed (p := increment) (fun _ => ct) rfl
    have bound : intField (-(i+1)) < cap := by
      cases i with
      | ofNat x => exact small
      | negSucc x => cases x <;> exact small
    change (decision.rep c).holds _ (comparison (shiftedTerm (Spec.subst t u)) u)
    rw [ct u 0,show answer true i j = decide (i+1 ≤ j) by
      simp only [answer,ite_true]; exact decide_eq_decide.mpr (by omega)]
    exact standard_ok limit base closed cu cr cb bound (field_bound bj) hr fr hj fy

end Lean.Kernel.VM.Refinement.Integer.Order
