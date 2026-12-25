/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Formula
import all Lean.Kernel.Nbe.WordProofs

/-!
Each arithmetic instruction produces the same numeral as the specification at
sufficient fuel. Operands outside the compiled fragment resume ordinary reduction.
-/

namespace Lean.Kernel.Nbe.Soundness.FormulaProof

open Machine Machine.Formula NumericProof
variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {e b : Expr} {ρ : Array Closure} {σ : Nat → Spec.Term} {j : Job}

theorem eval_ok {n : Nat} {t : Tree} {k : Number → Action}
    (hc : checkedNatLiteral ctx) (h : tree? ctx n e = some t) (hl : Locals w ρ σ)
    (next : ∀ u (a : Number), Ext w u → Computes ctx (Spec.read e 0 σ) a.val → Sim ctx u (k a) j) :
    Sim ctx w (Formula.eval ctx ρ k t) j := by
  induction n generalizing e t w ρ σ k with
  | zero => contradiction
  | succ n ih =>
    unfold tree? at h
    split at h
    · contradiction
    · cases h
      rw [Formula.eval]
      split <;> try exact .stuck
      rename_i x hx
      rw [← hc]
      refine .operand (hl.bound _ x hx) ?_
      simpa only [Computes, Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] using next
    · split at h <;> try contradiction
      cases h
      exact next _ _ (.refl _) (.step ⟨0,fun _ _ => rfl⟩)
    · split at h <;> try contradiction
      cases h
      exact next _ _ (.refl _) (natLiteral_ok hc (read_closed _ _ hl.closed) (read_closed _ _ hl.closed))
    · split at h
      · cases h
        exact .forceNat (hl.close _) next
      simp only [obind, pure, Option.some.injEq] at h
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      rw [Formula.eval]
      rename_i he _
      cases Nat.succ.inj he
      refine ih ha hl ?_
      intro u x gx hx
      refine ih hb (hl.ext gx) ?_
      intro z y gy hy
      split <;> try exact .stuck
      exact next _ _ (gx.trans gy) (ScalarProof.calculate_ok hx hy (by assumption))
    · cases h
      exact .forceNat (hl.close _) next

theorem bindArgs {f : Action}
    (h : ArgsRel w cs ts) (hl : Locals w ρ σ) (hp : skipBinders e cs.length = some b)
    (next : ∀ σ', Locals w (ρ ++ cs.toArray) σ' → Sim ctx w f (call ctx (Spec.read b 0 σ') [])) :
    Sim ctx w f (call ctx (Spec.read e 0 σ) ts) := by
  induction h generalizing e ρ σ with
  | nil =>
    simp [skipBinders] at hp; subst b
    exact next _ (by simpa using hl)
  | cons hx _ ih =>
    cases e <;> try contradiction
    apply Sim.step
    simp only [Spec.read, Spec.step, read_push _ _ hl.closed]
    refine ih (hl.push hx) hp ?_
    intro τ hτ
    apply next τ
    suffices he : ∀ (c : Closure) (cs : Args), ρ ++ (c::cs).toArray = ρ.push c ++ cs.toArray by
      rw [he]
      exact hτ
    intro c cs
    apply Array.toList_inj.mp
    simp

theorem sim_formula {p : Plan} (hp : Formula.compile? ctx e = some p) (h : ArgsRel w cs ts) :
    Sim ctx w (p.run ctx e cs) (call ctx (Spec.term e) ts) := by
  unfold Formula.compile? at hp
  rw [guarded] at hp
  obtain ⟨_,hp⟩ := hp
  split at hp <;> try contradiction
  rename_i body hs
  split at hp <;> try contradiction
  rw [guarded] at hp
  simp only [Bool.and_eq_true, obind, pure, Option.some.injEq] at hp
  obtain ⟨⟨_,hc⟩,t,ht,rfl⟩ := hp
  simp only [Plan.run, beq_iff_eq]
  split <;> try exact .call (.term _ _) h
  rename_i hsize
  rw [← hsize] at hs
  have empty : Locals w #[] (fun _ => .stuck) := ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  apply bindArgs h empty hs
  intro σ hl
  simp only [Array.empty_append] at hl
  exact eval_ok hc ht hl (fun _ _ _ hv => .done .nat hv)

end Lean.Kernel.Nbe.Soundness.FormulaProof
