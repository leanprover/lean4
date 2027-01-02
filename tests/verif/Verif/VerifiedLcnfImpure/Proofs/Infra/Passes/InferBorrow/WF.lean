module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
import all Lean.Compiler.LCNF.Basic

/-!
The outputs of `inferBorrow` satisfy the well-formedness invariants of
`Semantics/Generic/Invariants.lean` and stay in the same pipeline phase: `Code.BorrowEq` keeps the
binders, the free variables, the alternatives and the types.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

theorem Code.BorrowEq.binders {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : Code.binders c₂ = Code.binders c₁ := by
  induction h using
      Code.BorrowEq.rec (motive_2 := fun alts₁ alts₂ _ => Alts.binders alts₂ = Alts.binders alts₁)
    <;> grind [Code.binders, Alts.binders]

theorem Rel.uniqueBinders {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hu : Decl.UniqueBinders d₁)
    : Decl.UniqueBinders d₂ := by
  have hv := hr.value
  have hids : Decl.paramIds d₂ = Decl.paramIds d₁ := hr.params.fvarIds
  unfold Decl.UniqueBinders at *
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.BorrowEq] at hv hu ⊢ <;> rw [hids]
  · rw [hv.binders]; exact hu
  all_goals first | exact hv.elim | exact hu

/-! ## Conditions on all instructions -/

theorem Alts.BorrowEq.infos {alts₁ alts₂ : List (Alt .impure)} (h : Alts.BorrowEq alts₁ alts₂)
    : alts₂.map Alt.info? = alts₁.map Alt.info? := by
  induction h using Alts.BorrowEq.rec (motive_1 := fun _ _ _ => True) <;> simp_all [Alt.info?]

/-- `Code.BorrowEq` preserves `Code.All P` if each of its rules preserves `P`. -/
theorem Code.BorrowEq.all
    {P : Code .impure → Prop} (hP : ∀ {c₁ c₂}, Code.BorrowEq c₁ c₂ → P c₁ → P c₂)
    {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : Code.All P c₁ → Code.All P c₂ := by
  induction h using
    Code.BorrowEq.rec (motive_2 := fun as as' _ => Alts.All P as → Alts.All P as') with
  | «let» d h ih => exact fun hc => ⟨hP (.let d h) hc.1, ih hc.2⟩
  | letValues ps f as h ih => exact fun hc => ⟨hP (.letValues ps f as h) hc.1, ih hc.2⟩
  | jp j bn ps₁ ps₂ t hp hb hk ihb ihk =>
    exact fun hc => ⟨hP (.jp j bn ps₁ ps₂ t hp hb hk) hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | cases tn rt d h ih => exact fun hc => ⟨hP (.cases tn rt d h) hc.1, ih hc.2⟩
  | sset x i o y t h ih => exact fun hc => ⟨hP (.sset x i o y t h) hc.1, ih hc.2⟩
  | uset x i y h ih => exact fun hc => ⟨hP (.uset x i y h) hc.1, ih hc.2⟩
  | ctorAlt _ _ _ ihk iha hc | default _ _ ihk iha hc => exact ⟨ihk hc.1, iha hc.2⟩
  | nil => trivial
  | _ => exact id

/--
`Code.BorrowEq` preserves a condition on the instructions that does not depend on borrow
annotations.
-/
theorem Code.BorrowEq.allH
    {H : Head → Prop}
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine h.all fun h => ?_
  cases h with
  | jp _ _ _ _ _ hp => exact hjp _ _ _ _ _ hp
  | cases _ _ _ h => simp only [Head.lift_cases, Cases.alts, h.infos]; exact id
  | _ => exact id

theorem Rel.allH
    {H : Head → Prop}
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.AllH H d₁ → Decl.AllH H d₂ := by
  refine Decl.All.of_value fun c₂ hc₂ => ?_
  have hv := hr.value
  rw [hc₂] at hv
  rcases hv₁ : d₁.value with c₁ | e <;> rw [hv₁] at hv
  · exact ⟨c₁, rfl, Code.BorrowEq.allH hjp hv⟩
  · exact hv.elim

/-! ## Well-formedness -/

mutual

/-- `Code.BorrowEq` keeps the free variables. -/
theorem Code.BorrowEq.syntax {c₁ c₂ : Code .impure}
    : Code.BorrowEq c₁ c₂ → Code.fv c₂ = Code.fv c₁ ∧ Code.jfv c₂ = Code.jfv c₁
  | .let _ h => by
    obtain ⟨hfv, hjfv⟩ := h.syntax
    constructor <;> funext y <;> simp only [Code.fv, Code.jfv, hfv, hjfv]
  | .jp _ _ _ _ _ hps hb hk => by
    obtain ⟨hfvb, hjfvb⟩ := hb.syntax
    obtain ⟨hfvk, hjfvk⟩ := hk.syntax
    constructor <;> funext y
      <;> simp only [Code.fv, Code.jfv, hps.fvarIds, hfvb, hfvk, hjfvb, hjfvk]
  | .cases _ _ _ h | .sset _ _ _ _ _ h | .uset _ _ _ h | .letValues _ _ _ h => by
    obtain ⟨hfv, hjfv⟩ := h.syntax
    constructor <;> funext y <;> simp only [Code.fv, Code.jfv, hfv, hjfv]
  | .return _ | .returnValues _ | .jmp .. | .unreach _ => ⟨rfl, rfl⟩

theorem Alts.BorrowEq.syntax {alts₁ alts₂ : List (Alt .impure)}
    : Alts.BorrowEq alts₁ alts₂ → Alts.fv alts₂ = Alts.fv alts₁ ∧ Alts.jfv alts₂ = Alts.jfv alts₁
  | .nil => ⟨rfl, rfl⟩
  | .ctorAlt _ hk ha | .default hk ha => by
    obtain ⟨hfvk, hjfvk⟩ := hk.syntax
    obtain ⟨hfv, hjfv⟩ := ha.syntax
    constructor <;> funext y <;> simp only [Alts.fv, Alts.jfv, hfvk, hfv, hjfvk, hjfv]

end

theorem Rel.casesWF {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : Decl.CasesWF d₁ → Decl.CasesWF d₂ :=
  hr.allH fun _ _ _ _ _ _ => id

theorem Rel.wf {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hwf : Decl.WF d₁) : Decl.WF d₂ := by
  have hcl := hwf.closed
  have hv := hr.value
  have hids : Decl.paramIds d₂ = Decl.paramIds d₁ := hr.params.fvarIds
  refine ⟨hr.uniqueBinders hwf.uniqueBinders, ?_, hr.casesWF hwf.casesWF⟩
  unfold Decl.Closed at *
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.BorrowEq] at hv hcl ⊢
    <;> first | exact hv.elim | trivial | skip
  obtain ⟨hfv, hjfv⟩ := hv.syntax
  rw [hids, hfv, hjfv]
  exact hcl

theorem decls_inferBorrow_wf
    {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList)
    : Decls.WF decls' :=
  hwf.of_listRel hrel (fun _ _ hr => hr.name_eq) fun d hd _ hr => hr.wf (hwf.decls d hd)

end Lean.Compiler.LCNF.InferBorrowSpec
