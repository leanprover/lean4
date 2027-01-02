module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Monotonicity of `Impure.Decl.wp`, and module correctness of related declarations at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

/-! ## Monotonicity -/

variable {sig : Sigs} {Δ₁ Δ₂ : Env}

theorem Impure.Decl.wp_mono
    {Q₁ Q₂ : Impure.Post}
    (hΔ : Δ₁.Le Δ₂) (hQ : ∀ t r, Q₁ t r → Q₂ t r)
    {decl : Decl .impure} {args : List Val} {t : Impure.Trace}
    : Decl.wp sig Δ₁ decl args t Q₁ → Decl.wp sig Δ₂ decl args t Q₂ := by
  have hK
      : ∀ t' r,
        (∃ seg, t' = t ++ seg ∧ r.HasTy decl.type
            ∧ (∀ rl, sig.resultLayout decl.name = some rl → r.HasResultLayout rl) ∧ Q₁ seg r)
          → ∃ seg, t' = t ++ seg ∧ r.HasTy decl.type
            ∧ (∀ rl, sig.resultLayout decl.name = some rl → r.HasResultLayout rl) ∧ Q₂ seg r :=
    fun _ _ ⟨seg, he, hr, hrl, hq⟩ => ⟨seg, he, hr, hrl, hQ _ _ hq⟩
  unfold Decl.wp
  cases decl.value with
  | code c => exact fun ⟨ht, h⟩ => ⟨ht, Code.Wp.mono hΔ (.refl _) hK h⟩
  | extern => exact fun ⟨ht, h⟩ => ⟨ht, Impure.Call.mono hΔ hK h⟩

/-! ## Modules -/

theorem DeclValue.code_back
    {R : DeclValue .impure → DeclValue .impure → Prop} {v₁ v₂ : DeclValue .impure}
    (h : R v₁ v₂) (hR : ∀ e c, ¬ R (.extern e) (.code c))
    : (∃ c, v₂ = .code c) → ∃ c, v₁ = .code c := by
  rintro ⟨c, rfl⟩
  cases v₁ with
  | code c₁ => exact ⟨c₁, rfl⟩
  | extern e => exact (hR e c h).elim

theorem DeclValue.code_of_mapCode {v : DeclValue .impure} {f : Code .impure → Code .impure}
    : (∃ c, v.mapCode f = .code c) → ∃ c, v = .code c := by
  rintro ⟨c, hc⟩
  cases v with
  | code c₁ => exact ⟨c₁, rfl⟩
  | extern e => simp [DeclValue.mapCode] at hc

/--
If every declaration of `decls'` is related to a declaration of `decls` with the same name and
types that it refines, Impure-level module correctness carries over.
-/
theorem Impure.ModuleOk.of_listRel
    {R : Decl .impure → Decl .impure → Prop} {Δ : Env} {decls decls' : Array (Decl .impure)}
    (hrel : AlphaEqv.ListRel R decls.toList decls'.toList)
    (hR : ∀ d ∈ decls, ∀ d',
      R d d' → d'.name = d.name ∧ ∀ args t Q, Decl.wp sig Δ d args t Q → Decl.wp sig Δ d' args t Q)
    (hsig : ∀ d ∈ decls, ∀ d', R d d' → ∀ s, Impure.Decl.SigAgrees s d → Impure.Decl.SigAgrees s d')
    (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ decls' := by
  have ⟨h1, h2⟩ :=
    Decls.moduleOk_of_listRel (Ctx := List Val × Impure.Trace × Impure.Post) (S := sig)
      (Ag := fun s d => Impure.Decl.SigAgrees s.signature d) (Δ := fun n c => Δ n c.1 c.2.1 c.2.2)
      (Wp := fun d c => Decl.wp sig Δ d c.1 c.2.1 c.2.2) hrel
      (fun d hd d' hr => let ⟨hn, hw⟩ := hR d hd d' hr; ⟨hn, fun c => hw c.1 c.2.1 c.2.2⟩)
      (fun d hd d' hr s => hsig d hd d' hr s.signature)
      (fun d hd c => h.1 d hd c.1 c.2.1 c.2.2) h.2
  exact ⟨fun d' hd' args t Q => h1 d' hd' (args, t, Q), h2⟩

/-- Parameters with the same types accept the same typed arguments. -/
theorem Impure.Val.HasTys.of_types_eq
    : {ps₁ ps₂ : List (Param .impure)} → ps₁.map (·.type) = ps₂.map (·.type)
      → ∀ {vs}, Val.HasTys ps₁ vs → Val.HasTys ps₂ vs
  | [], [], _, [], _ => trivial
  | p₁ :: ps₁, p₂ :: ps₂, h, v :: vs, ⟨hv, hvs⟩ => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1 ▸ hv, Val.HasTys.of_types_eq h.2 hvs⟩
  | [], [], _, _ :: _, h
  | _ :: _, _ :: _, _, [], h =>
    h.elim
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ => by
    simp at h

theorem Impure.Val.mkCtor_hasTy
    {info : CtorInfo} {objs : List Val} {r : Val} (h : Val.mkCtor info objs = some r)
    : r.HasTy info.type := by
  simp only [Val.mkCtor] at h
  split at h
  · next hl =>
      cases h
      unfold CtorInfo.type CtorInfo.isRef
      by_cases hr : (info.size > 0 || info.usize > 0 || info.ssize > 0) = true
      · simp only [hr, ↓ reduceIte]
        show Val.IsPtrKind (.ctor
          ⟨info.cidx, objs, List.replicate info.usize none, .empty info.ssize⟩)
        simp only [Val.IsPtrKind, ← List.length_eq_zero_iff, hl, List.length_replicate,
          ScalarArea.size_empty]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
        omega
      · simp only [hr, Bool.false_eq_true, ↓ reduceIte]
        show Val.IsBoxKind (.ctor
          ⟨info.cidx, objs, List.replicate info.usize none, .empty info.ssize⟩)
        simp only [Val.IsBoxKind, ← List.length_eq_zero_iff, hl, List.length_replicate,
          ScalarArea.size_empty]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
        omega
  · cases h

end Lean.Compiler.LCNF.Sem
