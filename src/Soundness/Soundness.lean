/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Soundness.Primitive
public import Lean.Kernel.Nbe.Soundness
import all Lean.Kernel.Nbe.Soundness
import all Lean.Kernel.Nbe
import all Soundness.Primitive
import all Soundness.Basic
import all Lean.Kernel.Nbe.Spec
import all Lean.Declaration
import all Init.Prelude

/-!
If `Spec.evalBool` returns a Boolean, the input and that Boolean have the same
denotation under the assumptions of `evalBool_sound`.

The proof is by induction on fuel. The induction hypothesis relates an erased
term and its pending arguments to their values in the model.
It only has to recover a constructor or literal when the result is data.
-/

namespace Soundness

open Lean.Kernel.Nbe Lean.Semantics Lean.Semantics.SetTheory
open Lean (Name)
universe u

variable {V : Type u} [SetTheory V] {M : Interpretation V} {s : Scope} {env : Decls}
  {limit : Nat} {C : ConstantInfo → Prop} {P : ProjectionInfo → Prop}

/-- Conditions on the declarations and projections used by a computation.
These are equations on values in the model. They do not refer to an evaluation
of the input. -/
public structure Agreement (s : Scope) (env : Decls) (M : Interpretation V)
    (C : ConstantInfo → Prop) (P : ProjectionInfo → Prop) : Prop where
  model : ReductionModel M C P
  projections : Covered s env P
  literals : LiteralLaws s env M P
  bool : C (.statement ⟨``Bool, [], .sort (.succ .zero)⟩)
  booleans : ∀ b, C (.statement ⟨tag b, [], .const ``Bool []⟩) ∧ Layout env (tag b) 0 0 0
  entry : ∀ (n : Name) (us : List Nat), s.decl n us.length → Entry s env M C n us

theorem simulation (ok : Agreement s env M C P) (limit fuel : Nat) :
    Simulates s env M (Spec.eval env limit fuel) := by
  induction fuel with
  | zero => intro t x ht args ha hs hn v h; contradiction
  | succ fuel ih =>
    intro t x ht args ha hs hn v h
    rw [Spec.eval] at h
    cases ht with
    | var hi => simp at hi
    | proof => exact (not_point hn rfl).elim
    | const hc =>
      exact constant ok.model.model (ok.entry _ _ hc) (fun b => (ok.booleans b).2) ih ha hs hn h
    | stuck => contradiction
    | @lit _ l =>
      cases args with
      | cons => cases l <;> contradiction
      | nil =>
        cases l <;> simp [Spec.step] at h <;> subst v
        · exact .nat
        · exact .str
        · exact .bytes
    | bytes hp => exact byteList_result ok.literals hp h
    | pi =>
      rw [Spec.step] at h
      split at h <;> simp at h
      subst v
      exact .type
    | proj hp ht => exact projection ok.model ok.projections ok.literals hp ih ha hs hn ht h
    | @app _ f a F A hf hx hfa => exact ih hf ((a, A) :: args) (ha.cons hx) ⟨hfa, hs⟩ hn h
    | letE h₁ h₂ => exact ih (Rep.subst (Γ := []) h₂ h₁) args ha hs hn h
    | @lam _ b A F hb =>
      cases args with
      | nil => contradiction
      | cons a as =>
        have hy : a.2 ∈ˢ A := applies_lam hs.1 (not_point hn)
        have htail := hs.2
        change SpineOk (app (lamV A F) a.2) (as.map Prod.snd) at htail
        change appList (app (lamV A F) a.2) (as.map Prod.snd) ≠ pt at hn
        change Form _ _ _ _ (appList (app (lamV A F) a.2) (as.map Prod.snd))
        rw [beta hy] at htail hn ⊢
        exact ih (Rep.subst (Γ := []) (hb _ hy) (ha a (by simp))) as
          (fun z hz => ha z (.tail a hz)) htail hn h

theorem observed {o : Option Spec.Value} {b : Bool} (h : Spec.observe o = bit b) :
    o = some (.ctor (tag b) []) := by
  unfold Spec.observe at h
  split at h <;> cases b <;> first | rfl | contradiction

variable {e : Lean.Expr} {E : Expr} {φ : Name → Nat} {b : Bool} {fuel : Nat}

/-- If the specification returns a Boolean, the input denotes that Boolean. -/
public theorem evalBool_sound (ok : Agreement s env M C P)
    (ht : translate e = some E) (hv : Valid s M φ [] E)
    (mem : Expr.eval M φ σ₀ ρ₀ E ∈ˢ M ``Bool [])
    (h : Spec.evalBool env e fuel limit = bit b) :
    Expr.eval M φ σ₀ ρ₀ E = M (tag b) [] := by
  have hB : M ``Bool [] ∈ˢ univ 1 := (ok.model.model _ ok.bool [] rfl).1
  obtain prop | strict := is_type hB
  · have hb : M (tag b) [] ∈ˢ M ``Bool [] := (ok.model.model _ (ok.booleans b).1 [] rfl).1
    exact (mem_pt_only prop mem).trans (mem_pt_only prop hb).symm
  unfold Spec.evalBool at h
  split at h
  · cases b <;> contradiction
  · have hn : Expr.eval M φ σ₀ ρ₀ E ≠ pt := fun he => strict.2 (he ▸ mem)
    exact (simulation ok limit fuel (read ht hv) [] .nil trivial hn (observed h)).bool

public theorem nbe_sound (ok : Agreement s env M C P)
    (ht : translate e = some E) (hv : Valid s M φ [] E)
    (mem : Expr.eval M φ σ₀ ρ₀ E ∈ˢ M ``Bool []) {cacheSize : Nat}
    (h : evalBool env e fuel limit cacheSize = bit b) :
    Expr.eval M φ σ₀ ρ₀ E = M (tag b) [] := by
  obtain ⟨_, hs⟩ := Lean.Kernel.Nbe.evalBool_sound h (by cases b <;> simp [bit])
  exact evalBool_sound ok ht hv mem hs

public theorem decision_sound (ok : Agreement s env M C P)
    (ht : translate e = some E) (hv : Valid s M φ [] E)
    (mem : Expr.eval M φ σ₀ ρ₀ E ∈ˢ M ``Bool [])
    {max : USize} {check : Nat → BaseIO Bool} {state : ST.Internal.Void IO.RealWorld}
    (h : (evalDecisionWith env e max check state).val = bit b) :
    Expr.eval M φ σ₀ ρ₀ E = M (tag b) [] := by
  obtain ⟨_, hs⟩ := evalDecisionWith_sound h (by cases b <;> simp [bit])
  exact evalBool_sound ok ht hv mem hs

theorem cached_sound {env : Lean.Kernel.Environment} (ok : Agreement s env M C P)
    (ht : translate e = some E) (hv : Valid s M φ [] E)
    (mem : Expr.eval M φ σ₀ ρ₀ E ∈ˢ M ``Bool [])
    {max : USize} {ref : CodeCache env max} {state : ST.Internal.Void IO.RealWorld}
    (h : (evalDecisionCached env e max ref state).val = bit b) :
    Expr.eval M φ σ₀ ρ₀ E = M (tag b) [] := by
  obtain ⟨_, hs⟩ := evalDecisionCached_sound h (by cases b <;> simp [bit])
  exact evalBool_sound ok ht hv mem hs

end Soundness
