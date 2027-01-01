module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Code
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The outputs of `insertResetReuse` satisfy the well-formedness invariants of
`Semantics/Generic/Invariants.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-! ## Conditions on all instructions -/

theorem Alts.RRCore.infos
    {b : Bool} {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RRCore b R W d alts₁ alts₂)
    : alts₂.map Alt.info? = alts₁.map Alt.info? := by
  induction h using Alts.RRCore.rec (motive_1 := fun _ _ _ _ _ => True) <;> simp_all [Alt.info?]

/-- `Code.RR` preserves `Code.All P` if each of its rules preserves `P`. -/
theorem Code.RRCore.all
    {P : Code .impure → Prop} (hP : ∀ {R W c₁ c₂}, Code.RR R W c₁ c₂ → P c₁ → P c₂)
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    : Code.All P c₁ → Code.All P c₂ := by
  induction h using
    Code.RRCore.rec (motive_2 := fun _ _ _ as as' _ => Alts.All P as → Alts.All P as') with
  | reset w bn x info hx hr h ih => exact fun hc => ⟨hP (.reset w bn x info hx hr h) hc.root, ih hc⟩
  | «let» d h ih => exact fun hc => ⟨hP (.let d h) hc.1, ih hc.2⟩
  | letValues ps f args h ih => exact fun hc => ⟨hP (.letValues ps f args h) hc.1, ih hc.2⟩
  | reuse d w info i ys hw hv hl h ih =>
    exact fun hc => ⟨hP (.reuse d w info i ys hw hv hl h) hc.1, ih hc.2⟩
  | @reconstruct _ W' x info _ hrec hx hr =>
    exact fun hc => hP (.reconstruct (W := W') x info hrec hx hr) hc.root
  | jp j bn ps₁ ps₂ t hp hb hk ihb ihk =>
    exact fun hc => ⟨hP (.jp j bn ps₁ ps₂ t hp hb hk) hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | cases tn rt d h ih => exact fun hc => ⟨hP (.cases tn rt d h) hc.1, ih hc.2⟩
  | sset x i o y t h ih => exact fun hc => ⟨hP (.sset x i o y t h) hc.1, ih hc.2⟩
  | uset x i y h ih => exact fun hc => ⟨hP (.uset x i y h) hc.1, ih hc.2⟩
  | ctorAlt _ _ _ ihk iha hc | default _ _ ihk iha hc => exact ⟨ihk hc.1, iha hc.2⟩
  | nil => trivial
  | _ => exact id

/--
`Code.RR` preserves a condition on the instructions that holds of the inserted `reset`s, of
`return`s, that the change of a `ctor` into a `reuse` preserves, and that does not depend on
borrow annotations.
-/
theorem Code.RRCore.allH
    {H : Head → Prop}
    (hreset : ∀ w bn x (info : CtorInfo), H (.let ⟨w, bn, ImpureType.tobject, .reset info.size x⟩))
    (hreuse : ∀ (decl : LetDecl .impure) w (info i : CtorInfo) ys,
      decl.value = .ctor i ys → H (.let decl)
        → H (.let { decl with value := .reuse w i (info.cidx != i.cidx) ys }))
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    (hret : ∀ x, H (.return x))
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine h.all fun h => ?_
  cases h with
  | reset => exact fun _ => hreset ..
  | reuse _ _ _ _ _ _ hv => exact hreuse _ _ _ _ _ hv
  | reconstruct x _ _ _ _ => exact fun _ => hret x
  | jp _ _ _ _ _ hp => exact hjp _ _ _ _ _ hp
  | cases _ _ _ h => simp only [Head.lift_cases, Cases.alts, h.infos]; exact id
  | _ => exact id

theorem Rel.allH
    {H : Head → Prop}
    (hreset : ∀ w bn x (info : CtorInfo), H (.let ⟨w, bn, ImpureType.tobject, .reset info.size x⟩))
    (hreuse : ∀ (decl : LetDecl .impure) w (info i : CtorInfo) ys,
      decl.value = .ctor i ys → H (.let decl)
        → H (.let { decl with value := .reuse w i (info.cidx != i.cidx) ys }))
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    (hret : ∀ x, H (.return x))
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.AllH H d₁ → Decl.AllH H d₂ := by
  refine Decl.All.of_value fun c₂ hc₂ => ?_
  have hv := hr.value
  rw [hc₂] at hv
  rcases hv₁ : d₁.value with c₁ | e <;> rw [hv₁] at hv
  · exact ⟨c₁, rfl, Code.RRCore.allH hreset hreuse hjp hret hv⟩
  · exact hv.elim

/-! ## Well-formedness -/

/-- The free variables of the output of `Code.RR` are those of its input and the tokens. -/
theorem Code.RRCore.syntax {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    : (∀ y, Code.fv c₂ y → Code.fv c₁ y ∨ (∃ i, R y i) ∨ ∃ i, W y i)
      ∧ (∀ y, Code.jfv c₂ y → Code.jfv c₁ y) := by
  induction h using
      Code.RRCore.rec
        (motive_2 := fun R W discr alts₁ alts₂ _ =>
          (∀ y, Alts.fv alts₂ y → Alts.fv alts₁ y ∨ y = discr ∨ (∃ i, R y i) ∨ ∃ i, W y i)
            ∧ (∀ y, Alts.jfv alts₂ y → Alts.jfv alts₁ y))
    <;> grind [Code.fv, Alts.fv, Code.jfv, Alts.jfv, LetValue.fv, IsReconstruct.fv_discr]

theorem Rel.casesWF {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : Decl.CasesWF d₁ → Decl.CasesWF d₂ :=
  hr.allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => id)
    (fun _ => trivial)

theorem Rel.wf {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hwf : Decl.WF d₁) : Decl.WF d₂ := by
  have hcl := hwf.closed
  have hv := hr.value
  have hids : Decl.paramIds d₂ = Decl.paramIds d₁ := hr.params.fvarIds
  refine ⟨hr.fresh, ?_, hr.casesWF hwf.casesWF⟩
  unfold Decl.Closed at *
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hcl ⊢ <;> first | exact hv.elim | trivial | skip
  obtain ⟨hfv, hjfv⟩ := hv.syntax
  rw [hids]
  refine ⟨fun y hy => ?_, fun y hy => hcl.2 y (hjfv y hy)⟩
  rcases hfv y hy with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact hcl.1 y h
  · exact h.elim
  · exact h.elim

theorem decls_resetReuse_wf
    {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList)
    : Decls.WF decls' :=
  hwf.of_listRel hrel (fun _ _ hr => hr.name_eq) fun d hd _ hr => hr.wf (hwf.decls d hd)

end Lean.Compiler.LCNF.ResetReuseSpec
