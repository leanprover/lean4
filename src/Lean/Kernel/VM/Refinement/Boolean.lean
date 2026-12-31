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
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.ValueEq
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the primitive function stored in the compiled program on every
Boolean input. Test the full constructor value, including its tag and fields.
The result is valid for any implementation of the primitive.
-/

namespace Lean.Kernel.VM.Refinement
open Lean Derive

def validateResult (c : Context) (pat : Pattern) (tests : Tests) (v : Value) :=
  [false, true].any fun b => Memo.sameValue v (.bool b) && checkCase c pat tests b

def validateUnary (c : Context) (pat : Pattern) (f : Value → Value) :=
  [false, true].all fun x => validateResult c pat [(0,x)] (f (.bool x))

def validateBinary (c : Context) (pat : Pattern) (f : Value → Value → Value) :=
  [false, true].all fun x =>
    [false, true].all fun y => validateResult c pat [(0,x),(1,y)] (f (.bool x) (.bool y))

variable {c : Context} {σ : Nat → Spec.Term} {tests : Tests} {pat : Pattern} {v : Value}
  {p : Program} {s : Store} {env : Array Value} {d i : Nat} {x y : Code}

theorem validateResult_sound (checked : validateResult c pat tests v) (closed : ∀ i, Soundness.Closed (σ i))
    (ok : Satisfies c σ tests) (s : Store) :
    (BoolRep c).holds (v,s) (Soundness.fill σ pat) := by
  obtain ⟨b, _, h⟩ := List.any_eq_true.mp checked
  simp only [Bool.and_eq_true, Memo.sameValue_eq] at h
  exact .inl ⟨b, h.1, checkCase_sound h.2 closed ok⟩

theorem Realizes.checkedUnary {f : Value → Value}
    (checked : validateUnary c pat f) (closed : ∀ i, Soundness.Closed (σ i))
    (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.unary f))
    (arg : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s (demand p d env x) (σ 0)) :
    Realizes (Remember p (BoolRep c)) s (eval p (d+1) env (.call i #[x])) (Soundness.fill σ pat) := by
  refine Realizes.unaryPrim valid bound entry arg ?_
  intro v s' h
  rcases h with ⟨a, ev, ha⟩ | ⟨e, ev⟩
  · change v = .bool a at ev
    subst v
    rw [show unaryResult f (.bool a) = f (.bool a) by cases a <;> rfl]
    apply validateResult_sound (List.all_eq_true.mp checked a (by cases a <;> simp)) closed
    intro i b h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  · change v = .stuck e at ev
    subst v
    exact .inr ⟨e, rfl⟩

theorem Realizes.booleanBinary {f : Value → Value → Value}
    {ty : ScalarType}
    (checked : ∀ a b s, Satisfies c σ [(0,a),(1,b)] →
      (ty.rep c).holds (f (.bool a) (.bool b),s) (Soundness.fill σ pat))
    (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s (demand p d env x) (σ 0))
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s (demand p d env y) (σ 1)) :
    Realizes (Remember p (ty.rep c)) s (eval p (d+1) env (.call i #[x,y])) (Soundness.fill σ pat) := by
  refine Realizes.binaryPrim valid bound entry lhs rhs ?_
  intro v w s' s'' hv hw
  rcases hv with ⟨a, ev, ha⟩ | ⟨e, ev⟩
  · change v = .bool a at ev
    subst v
    rcases hw with ⟨b, ew, hb⟩ | ⟨e, ew⟩
    · change w = .bool b at ew
      subst w
      rw [show binaryResult f (.bool a) (.bool b) = f (.bool a) (.bool b) by cases a <;> cases b <;> rfl]
      exact checked a b s'' (satisfies_two ha hb)
    · change w = .stuck e at ew
      subst w
      cases a <;> exact ty.stuck _ _ _ _
  · change v = .stuck e at ev
    subst v
    exact ty.stuck _ _ _ _

theorem Realizes.checkedBinary {f : Value → Value → Value}
    (checked : validateBinary c pat f) (closed : ∀ i, Soundness.Closed (σ i))
    (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s (demand p d env x) (σ 0))
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s (demand p d env y) (σ 1)) :
    Realizes (Remember p (BoolRep c)) s (eval p (d+1) env (.call i #[x,y])) (Soundness.fill σ pat) := by
  refine Realizes.booleanBinary (ty := .bool) (pat := pat) ?_ valid bound entry lhs rhs
  intro a b s facts
  have check := List.all_eq_true.mp checked a (by cases a <;> simp)
  exact validateResult_sound (List.all_eq_true.mp check b (by cases b <;> simp)) closed facts s

theorem Realizes.short {stop out : Bool} {alts : Array Code}
    (checked : checkShort c pat stop out) (closed : ∀ i, Soundness.Closed (σ i))
    (fields : ∀ e, p.fields? ``Bool (.stuck e) = none)
    (lhs : Realizes (Remember p (BoolRep c)) (debit s) (demand p d env x) (σ 0))
    (stopArm : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (NullaryCtor c (boolName out) out.toNat))
      s (eval p d env alts[stop.toNat]!) (.const (boolName out) 0))
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (BoolRep c)) s
      (eval p d env alts[(!stop).toNat]!) (σ 1)) :
    Realizes (Remember p (BoolRep c)) s
      (eval p (d+1) env (.cases ``Bool x #[``Bool.false, ``Bool.true] alts)) (Soundness.fill σ pat) := by
  rw [eval.eq_def]
  apply Realizes.tick
  simp only [exposeSlot_demand]
  refine Realizes.bind lhs ?_ ?_
  · intro v
    repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
  intro v s' h
  obtain ⟨h, prev⟩ := h
  rcases h with ⟨a, ev, ha⟩ | ⟨e, ev⟩
  · change v = .bool a at ev
    subst v
    rw [show Value.bool a = .ctor (boolName a) a.toNat #[] by cases a <;> rfl]
    have lookup : #[``Bool.false, ``Bool.true][a.toNat]? = some (boolName a) := by cases a <;> rfl
    obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp lookup
    simp only [index, ite_true]
    rw [show extend env #[] = env from rfl]
    intro live
    by_cases h : a = stop
    · subst a
      obtain ⟨⟨fs, _, vs, eq, rfl, _⟩, post⟩ := stopArm s' prev live
      exact ⟨.inl ⟨out, eq.trans (by cases out <;> rfl), checkShort_stop checked closed ha⟩, post⟩
    · have eq : a = !stop := by cases a <;> cases stop <;> simp_all
      subst a
      obtain ⟨result, post⟩ := rhs s' prev live
      exact ⟨result.imp_left fun ⟨b, eq, hb⟩ => ⟨b, eq, checkShort_next checked closed ha hb⟩, post⟩
  · change v = .stuck e at ev
    subst v
    simp only [fields]
    exact fun _ => ⟨.inr ⟨e, rfl⟩, prev⟩

end Lean.Kernel.VM.Refinement
