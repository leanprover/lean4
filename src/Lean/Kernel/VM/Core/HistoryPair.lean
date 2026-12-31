/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.SpecProofs
import all Lean.Kernel.VM.DeriveProofs

/-! Check the two-field eliminator used by course-of-values histories. -/

namespace Lean.Kernel.VM.Core.History.Chain
open Lean Refinement
open Soundness (Closed)

def PairRule (c : Refinement.Context) : Prop :=
  ∀ ⦃α β motive minor t a b : Spec.Term⦄, Closed minor → Closed a →
    Returns c t [] (.ctor ``PProd.mk [a,b]) →
    Reduces c (apps (.const ``PProd.rec 3) [α,β,motive,minor,t]) (apps minor [a,b])

variable {c : Refinement.Context} {minor a b : Spec.Term}

theorem unproj {t u : Spec.Term} {n s : Name} {i : Nat} {fields : List Spec.Term} {info : ConstructorVal}
    (obj : Returns c t [] (.ctor n fields)) (lookup : c.env.find? n = some (.ctorInfo info))
    (ind : info.induct = s) (field : fields[i]? = some u) :
    Reduces c u (.proj s i t) := by
  intro args v h
  obtain ⟨k, hk⟩ := obj.eventually
  obtain ⟨l, hl⟩ := h.eventually
  refine ⟨max k l, ?_⟩
  simpa [Spec.eval, Spec.step, hk _ (Nat.le_max_left k l), Spec.project, lookup,
    ind, guard, field] using hl (max k l + 1) (Nat.le_succ_of_le (Nat.le_max_right k l))

theorem etaPair (hm : Closed minor) (ha : Closed a) :
    Reduces c (apps (.lam (.lam (.app (.app minor (.var 1)) (.var 0)))) [a,b])
      (apps minor [a,b]) := by
  intro args v h
  obtain ⟨k,step⟩ := h
  refine (Returns.apps_iff _).mpr ⟨k+2,?_⟩
  change Spec.eval c.env c.limit k
    (Spec.subst (.app (.app (Spec.subst minor a 1) a) (.var 0)) b) args = _
  simp only [Spec.subst,hm a 1,hm b 0,ha b 0]
  exact step

def pairRule? (c : Refinement.Context) : Option (PLift (PairRule c)) := do
  let ⟨.recInfo r,lookup⟩ ← (c.env.find? ``PProd.rec).attach | none
  let ⟨.inductInfo ind,hit⟩ ← (c.env.find? r.getMajorInduct).attach | none
  let ⟨.sort u,sort⟩ ← (some ind.type.getForallBody).attach | none
  let ⟨rule,find⟩ ← (r.rules.find? (·.ctor == ``PProd.mk)).attach
  if ok : r.levelParams.length = 3 ∧ r.getMajorIdx = 4 ∧ r.getFirstIndexIdx = 4 ∧
      Spec.canReduceRec r ind u ∧ rule.nfields = 2 then
    match body : Spec.term rule.rhs with
    | .lam (.lam (.lam (.lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))))) =>
      return ⟨by
        intro α β motive minor t a b hm ha ret
        obtain ⟨arity,major,front,can,len⟩ := ok
        refine (Reduces.recursor rfl lookup arity (by rw [major]; rfl)
          hit (Option.some.inj sort) can ret rfl find len).trans ?_
        rw [body,front,major]
        intro args v h
        obtain ⟨k,step⟩ := (Returns.apps_iff [a,b]).mp (etaPair hm ha h)
        refine (Returns.apps_iff _).mpr ⟨k+4,?_⟩
        exact step⟩
    | _ => none
  else none

def PairCasesRule (c : Refinement.Context) : Prop :=
  ∀ ⦃α β motive t minor a b : Spec.Term⦄, Closed α → Closed β → Closed motive → Closed t →
    Closed minor → Closed a → Returns c t [] (.ctor ``PProd.mk [a,b]) →
    Reduces c (apps (.const ``PProd.casesOn 3) [α,β,motive,t,minor]) (apps minor [a,b])

def pairCasesRule? (c : Refinement.Context) : Option (PLift (PairCasesRule c)) := do
  let ⟨recRule⟩ ← pairRule? c
  let ⟨.defnInfo d,lookup⟩ ← (c.env.find? ``PProd.casesOn).attach | none
  let ⟨.safe,safe⟩ ← (some d.safety).attach | none
  if arity : d.levelParams.length = 3 then
    match body : Spec.term d.value with
    | .lam (.lam (.lam (.lam (.lam
        (.app (.app (.app (.app (.app (.const ``PProd.rec 3) (.var 4)) (.var 3)) (.var 2))
          (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))) (.var 1)))))) =>
      return ⟨by
        intro α β motive t minor a b hα hβ hm ht hminor ha ret
        refine ((Reduces.delta rfl lookup arity (Option.some.inj safe)).applyMany _).trans ?_
        rw [body]
        have eta : Closed (.lam (.lam (.app (.app minor (.var 1)) (.var 0)))) := by
          intro x i
          simp [Spec.subst,hminor x (i+1+1)]
        intro args v h
        obtain ⟨k,step⟩ := recRule (α := α) (β := β) (motive := motive) eta ha ret
          (etaPair hminor ha h)
        refine (Returns.apps_iff _).mpr ⟨k+5,?_⟩
        unfold Closed at hα hβ hm ht
        simp [Spec.eval, Spec.step, Spec.subst, hα, hβ, hm, ht]
        exact step⟩
    | _ => none
  else none

end Lean.Kernel.VM.Core.History.Chain
