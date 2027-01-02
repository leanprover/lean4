module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Main
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Sem
import all Lean.Compiler.LCNF.Types

/-!
Impure-level correctness of the `explicitBoxing` pass: the output satisfies the typed contracts of
the input transported to the closure convention after the pass (`Impure.Env.boxCloTransport`), with the
signatures of the impure declaration store after the pass, where the new auxiliary declarations
have their own semantics as contracts (`Impure.Env.withDecls`). After the pass, every callee whose
closures are retargeted has a boxed version in the store (`BoxedSigsExist`).

In the step-indexed variant (`boxingIdxEnv`), a declaration that is not new has the transported
contracts at half the index, and a new declaration has no contract at index 0 and is one index
behind.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Impure

theorem Impure.Env.boxCloTransport_mono {env : Environment} {sigs : Sigs} {Δ Δ' : Env} (h : Δ.Le Δ')
    : (Env.boxCloTransport env sigs Δ).Le (Env.boxCloTransport env sigs Δ') :=
  fun _ _ _ _ ⟨args₁, P₁, ha, hΔ, hP⟩ => ⟨args₁, P₁, ha, h _ _ _ _ hΔ, hP⟩

/--
A transported contract of a call of `f` without arguments is satisfiable by a value of the result
type of `f`, if `f` has the result type of the input or is the boxed version of a function without
such contracts.
-/
theorem Impure.Env.boxCloTransport_nullaryTotal
    {env : Environment} {sigs sigs' : Sigs} {Δ : Env} (hT : Env.NullaryTotal sigs Δ)
    (hN : Env.NoBoxedVals env sigs' Δ) (hB : ∀ g t P, NeedsBoxed env sigs' g → ¬ Δ g [] t P)
    (hnullRL : ∀ g t P, Δ g [] t P → sigs'.resultLayout g = none)
    {f : Name} (hf : unboxedName env sigs' f = f → sigs'.ret f = sigs.ret f)
    {t : Impure.Trace} {P : Impure.Post} (h : Env.boxCloTransport env sigs' Δ f [] t P)
    : ∃ r, P [] r ∧ (∀ rt, sigs'.ret f = some rt → r.HasTy rt)
      ∧ (∀ rl, sigs'.resultLayout f = some rl → r.HasResultLayout rl) := by
  obtain ⟨args₁, P₁, ha, hΔ, hP⟩ := h
  cases ha
  by_cases hu : unboxedName env sigs' f = f
  · rw [hu] at hΔ hP
    have hrl0 : sigs'.resultLayout f = none := hnullRL f _ P₁ hΔ
    rw [hf hu] at hP ⊢
    obtain ⟨r, ⟨hr, r₂, hb⟩, hty⟩ := hT _ _ _ (hN _ _ _ _ _ .nil hΔ)
    exact ⟨r₂, hP [] r hr hty (fun rl h => by rw [hrl0] at h; cases h) r₂ hb,
      fun rt h => (hb.hasTy_iff rt).2 (hty rt h),
      fun rl h => by rw [hrl0] at h; cases h⟩
  · obtain ⟨g, hg, rfl⟩ : ∃ g, NeedsBoxed env sigs' g ∧ f = mkBoxedName g :=
      Classical.byContradiction fun hn => hu (by simp only [unboxedName, hn, ↓ reduceDIte])
    rw [unboxedName_boxed hg] at hΔ
    exact (hB g _ P₁ hg hΔ).elim

end Lean.Compiler.LCNF.Sem

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType
open Sem.Impure

/-! ## Contracts -/

variable
  {sig : Sigs} {Δ : Env} {ds : List (Decl .impure)} {d : Decl .impure} {v : LetValue .impure}
  {env : Environment} {cache : List (AuxDeclCacheKey × Name)} {auxs : List (List (Decl .impure))}
  {S S' : Std.HashMap Name (Signature .impure)} {R R' : Std.HashMap Name ResultLayout}
  {decls : Array (Decl .impure)}

theorem withDecls_of_not {f : Name} (h : ∀ d ∈ ds, d.name ≠ f)
    : Env.withDecls sig Δ ds f = Δ f := by
  simp only [Env.withDecls, find?_name_none h]

theorem withDecls_of_mem (hnd : (ds.map (·.name)).Nodup) (hd : d ∈ ds)
    : Env.withDecls sig Δ ds d.name = Decl.wp sig Δ d := by
  simp only [Env.withDecls, find?_name_eq hnd hd]

theorem withDecls_mono {Δ' : Env} (h : Δ.Le Δ')
    : (Env.withDecls sig Δ ds).Le (Env.withDecls sig Δ' ds) := by
  intro f args t P hP
  unfold Env.withDecls at hP ⊢
  cases hf : ds.find? (·.name == f) with
  | some d =>
    simp only [hf] at hP ⊢
    exact Decl.wp_mono h (fun _ _ => id) hP
  | none =>
    simp only [hf] at hP ⊢
    exact h _ _ _ _ hP

theorem ConstImpureWp.congr
    {Δ' : Env}
    (hc : IsConst v) (h : ∀ c, v = .fap c #[] → Δ' c = Δ c)
    {t : Impure.Trace} {K : Impure.Post}
    : ConstImpureWp sig Δ' v t K ↔ ConstImpureWp sig Δ v t K := by
  cases v <;> simp only [IsConst] at hc
  · exact Iff.rfl
  · subst hc; simp only [ConstImpureWp, Impure.Call, h _ rfl]

theorem ConstImpureWp.exists
    (hT : ∀ c,
      v = .fap c #[] → ∀ t P, Δ c [] t P → ∃ r, P [] r
        ∧ (∀ rt, sig.ret c = some rt → r.HasTy rt)
        ∧ (∀ rl, sig.resultLayout c = some rl → r.HasResultLayout rl))
    (hc : IsConst v)
    {t : Impure.Trace} {K : Impure.Post} (h : ConstImpureWp sig Δ v t K)
    : ∃ r, K t r := by
  cases v <;> simp only [IsConst] at hc
  · exact ⟨_, h⟩
  · subst hc
    obtain ⟨-, P, hP, hK⟩ := h
    obtain ⟨r, hr, ht, hrl⟩ := hT _ rfl _ _ hP
    exact ⟨r, by simpa using hK [] r hr ht hrl⟩

theorem boxConstDecl_impureWp_congr
    {t₁ t₂ : Expr} (hd : BoxConstDecl v t₁ t₂ d)
    (hc : IsConst v) (hrl : sig.resultLayout d.name = none)
    {Δ' : Env} {t : Impure.Trace} {Q : Impure.Post} (h : ∀ c, v = .fap c #[] → Δ' c = Δ c)
    : Decl.wp sig Δ d [] t Q → Decl.wp sig Δ' d [] t Q := fun hw =>
  (boxConstDecl_impureWp_iff hd hc hrl).2
    ((ConstImpureWp.congr hc h).2 ((boxConstDecl_impureWp_iff hd hc hrl).1 hw))

theorem withDecls_nullaryTotal
    (hds : ∀ d ∈ ds, ∃ v t₁ t₂,
      IsConst v ∧ BoxConstDecl v t₁ t₂ d ∧ ∀ c, v = .fap c #[] → ∀ d' ∈ ds, d'.name ≠ c)
    (hsig : ∀ d ∈ ds, sig.ret d.name = some d.type)
    (hrl : ∀ d ∈ ds, sig.resultLayout d.name = none)
    (h : ∀ f,
      (∀ d ∈ ds, d.name ≠ f)
        → ∀ t P, Δ f [] t P → ∃ r, P [] r
          ∧ (∀ rt, sig.ret f = some rt → r.HasTy rt)
          ∧ (∀ rl, sig.resultLayout f = some rl → r.HasResultLayout rl))
    : Env.NullaryTotal sig (Env.withDecls sig Δ ds) := by
  intro f t P hP
  cases hd : ds.find? (·.name == f) with
  | some d =>
    simp only [Env.withDecls, hd] at hP
    have hdm := List.mem_of_find?_eq_some hd
    have hf : d.name = f := by simpa using List.find?_some hd
    obtain ⟨v, t₁, t₂, hc, hb, hcd⟩ := hds d hdm
    obtain ⟨r, -, ht₂, seg, hseg, hr⟩ :=
      ConstImpureWp.exists (fun c hv => h c (hcd c hv)) hc
        ((boxConstDecl_impureWp_iff hb hc (hrl d hdm)).1 hP)
    obtain rfl : seg = [] := by simpa using hseg
    refine ⟨r, hr, fun rt hrt => ?_⟩
    rw [← hf, hsig d hdm] at hrt
    cases hrt
    exact ht₂.of_beq hb.2.1
  | none =>
    simp only [Env.withDecls, hd] at hP
    obtain ⟨r, hr, ht, -⟩ :=
      h f (fun d hd' he => by simpa [he] using List.find?_eq_none.1 hd d hd') t P hP
    exact ⟨r, hr, ht⟩

/-- `SimHyps` for the contracts after the pass, from the assumptions on those of the input. -/
theorem simHyps_of
    {Aux : AuxName} {Δ₁ Δ₂ Δb : Env}
    (hA : ModuleAssumptions env sig cache Δ₁ (mkSigs S R)) (hAux : AuxSpec cache auxs Aux)
    (hnullRL : ∀ (g : Name) (sg : Signature .impure), S[g]? = some sg → sg.params = #[] → R[g]? = none)
    (hform
      : ∀ d ∈ auxs.flatten, BoxingNameForm d.name ∧ S[d.name]? = none ∧ ∀ g, d.name ≠ mkBoxedName g)
    (hcache : ∀ e ∈ cache, ¬ IsBoxedName e.2 ∧ ∀ d ∈ auxs.flatten, e.2 ≠ d.name)
    (hT : ∀ g args t P,
      (∀ d ∈ auxs.flatten, d.name ≠ g) → Env.boxCloTransport env sig Δ₁ g args t P → Δ₂ g args t P)
    (haux : ∀ d ∈ auxs.flatten, Δ₂ d.name = Decl.wp sig Δb d)
    (hb : ∀ c args t P,
      ¬ BoxingNameForm c → Env.boxCloTransport env sig Δ₁ c args t P → Δb c args t P)
    (hparams : ∀ f, ¬ BoxingNameForm f → sig.params f = Sigs.params (mkSigs S R) f)
    (hret : ∀ g rt,
      (¬ IsBoxedName g ∨ NeedsBoxed env sig g) → Sigs.ret (mkSigs S R) g = some rt → sig.ret g = some rt)
    (hrl : ∀ g rl,
      (¬ IsBoxedName g ∨ NeedsBoxed env sig g)
        → Sigs.resultLayout (mkSigs S R) g = some rl → sig.resultLayout g = some rl)
    (hauxSig : ∀ d ∈ auxs.flatten, sig.params d.name = some d.params)
    (hauxRL : ∀ d ∈ auxs.flatten, sig.resultLayout d.name = none)
    (hcacheSig : ∀ e ∈ cache, sig.params e.2 = Sigs.params (mkSigs S R) e.2)
    (hcacheSound : AuxCacheSound S cache)
    (hclo : ∀ g ps, ¬ IsBoxedName g → Sigs.params (mkSigs S R) g = some ps → sig.params g = some ps)
    (hcloB : ∀ g ps,
      NeedsBoxed env sig g → Sigs.params (mkSigs S R) g = some ps
        → ∃ ps', sig.params (mkBoxedName g) = some ps' ∧ ParamsWeaker ps.toList ps'.toList)
    (harity : ∀ g,
      NeedsBoxed env sig g
        → (sig.params (mkBoxedName g)).map (·.size) = (Sigs.params (mkSigs S R) g).map (·.size))
    : SimHyps env sig Aux S R sig Δ₁ Δ₂ where
  typed := hA.typed
  nullRL := hnullRL
  call g a₁ a₂ t P hn hf ha hd := by
    have hna : ∀ d ∈ auxs.flatten, d.name ≠ g := by grind
    exact hT g a₂ _ _ hna
      (Env.boxCloTransport_call (unboxedName_of_not hn) (hret g · (.inl hn)) (hrl g · (.inl hn)) ha hd)
  boxed g hBg a₁ a₂ t P ha hd := by
    have hna : ∀ d ∈ auxs.flatten, d.name ≠ mkBoxedName g := fun d hd' => (hform d hd').2.2 g
    exact hT _ a₂ _ _ hna
      (Env.boxCloTransport_call (unboxedName_boxed hBg) (hret g · (.inr hBg)) (hrl g · (.inr hBg)) ha hd)
  arity := harity
  det f t P hP := by
    obtain ⟨r, hr, -, hΔr⟩ := hA.nullaryDet f t P hP
    exact ⟨
      r,
      hr,
      fun _ =>
        Spec.nullary_silent (hA.nullaryConst f).1
          (Spec.nullary_historyAgnostic (hA.nullaryConst f).2 hΔr)
    ⟩
  aux a v t₁ t₂ ha hc hcn r hok ht₁ ht₂ := by
    have hconst
        : ∀ t,
          ConstImpureWp (mkSigs S R) Δ₁ v t (fun t' r' =>
            r'.HasTy t₁ ∧ r'.HasTy t₂ ∧ ∃ seg, t' = t ++ seg ∧ seg = [] ∧ r' = r) := by
      intro t
      cases v <;> simp only [IsConst] at hc
      · obtain ⟨hcv, -, -⟩ := hok
        simp only [ConstVal] at hcv
        subst hcv
        exact ⟨ht₁, ht₂, [], by simp, rfl, rfl⟩
      · subst hc
        obtain ⟨hcv, -, -⟩ := hok
        exact ⟨
          hA.typed.nullary (hcv t),
          _,
          hcv t,
          fun t' r' ⟨he, e⟩ _ _ => by subst e; exact ⟨ht₁, ht₂, t', rfl, he, rfl⟩
        ⟩
    rcases hAux a v t₁ t₂ ha with ⟨as, has, d, hd, rfl, hbd⟩ | ⟨d, hmem, hbd⟩
    · have hdf : d ∈ auxs.flatten := List.mem_flatten.2 ⟨as, has, hd⟩
      refine ⟨fun ps hps => ?_, fun t => ?_⟩
      · rw [hauxSig d hdf, hbd.1] at hps
        cases hps
        trivial
      rw [haux d hdf]
      refine (boxConstDecl_impureWp_iff hbd hc (hauxRL d hdf)).2 ?_
      cases v <;> simp only [IsConst] at hc
      · exact hconst t
      · subst hc
        obtain ⟨hps, P, hP, hK⟩ := hconst t
        have hcn' := hcn _ _ rfl
        have hcb := not_isBoxedName hcn'
        refine ⟨
          by rw [hparams _ hcn']; exact hps,
          _,
          hb _ _ _ _ hcn'
            (Env.boxCloTransport_call (unboxedName_of_not hcb) (hret _ · (.inl hcb))
              (hrl _ · (.inl hcb)) .nil hP),
          fun t' r₂ ⟨r₁, hr₁, ht, hrl₁, hbx⟩ _ _ => ?_
        ⟩
        obtain ⟨h₁, h₂, seg, hseg, hsn, rfl⟩ := hK t' r₁ hr₁ ht hrl₁
        rw [(hok.2.1 r₂).1 hbx]
        exact ⟨h₁, h₂, seg, hseg, hsn, rfl⟩
    · have hna : ∀ d' ∈ auxs.flatten, d'.name ≠ a := fun d' hd' he =>
        (hcache _ hmem).2 d' hd' he.symm
      have hbd_a : BoxConstDecl v t₁ t₂ { d with name := a } := hbd
      have hrl_a : (mkSigs S R).resultLayout a = none := by
        obtain ⟨-, sg, hSg, hsz, -, -⟩ := hcacheSound d a hmem
        have hp0 : sg.params = #[] := Array.eq_empty_of_size_eq_zero (by rw [hsz, hbd.1]; rfl)
        simp [Sigs.resultLayout, mkSigs, hSg, hnullRL a sg hSg hp0]
      have hΔa := fun t =>
        hA.cached d a hmem t _ ((boxConstDecl_impureWp_iff hbd_a hc hrl_a).2 (hconst t))
      have hsa : sig.params a = Sigs.params (mkSigs S R) a := hcacheSig _ hmem
      refine ⟨by rw [hsa]; exact hA.typed.nullary (hΔa []), fun t => ?_⟩
      refine hT a [] _ _ hna
        ⟨[], fun t' r' => t' = [] ∧ r' = r, .nil, ?_, fun t' r₁ hr₁ _ _ r₂ hbx => ?_⟩
      · rw [unboxedName_of_not (hcache _ hmem).1]
        exact hΔa t
      · obtain ⟨he, rfl⟩ := hr₁
        exact ⟨he, (hok.2.1 r₂).1 hbx⟩
  params := hparams
  clo := hclo
  cloB := hcloB

/-! ## Signatures after the pass -/

theorem sigsOut_params
    (hframe : ∀ f, ¬ BoxingNameForm f → S'[f]? = S[f]?) (f : Name) (hf : ¬ BoxingNameForm f)
    : Sigs.params (mkSigs S' R') f = Sigs.params (mkSigs S R) f := by
  simp only [Sigs.params, mkSigs, hframe f hf]
  cases S[f]? <;> rfl

theorem sigsOut_clo
    (hframe : ∀ f, ¬ IsBoxedName f → (S[f]?).isSome → S'[f]? = S[f]?)
    (g : Name) (ps : Array (Param .impure))
    (hn : ¬ IsBoxedName g) (h : Sigs.params (mkSigs S R) g = some ps)
    : Sigs.params (mkSigs S' R') g = some ps := by
  simp only [Sigs.params, mkSigs] at h ⊢
  cases hS : S[g]? with
  | none => simp [hS] at h
  | some sg => simp [hframe g hn (by simp [hS]), hS] at h ⊢; exact h

theorem sigsOut_ret
    (hframe : ∀ f, ¬ IsBoxedName f → (S[f]?).isSome → S'[f]? = S[f]?)
    (g : Name) (rt : Expr) (hn : ¬ IsBoxedName g) (h : Sigs.ret (mkSigs S R) g = some rt)
    : Sigs.ret (mkSigs S' R') g = some rt := by
  simp only [Sigs.ret, mkSigs] at h ⊢
  cases hS : S[g]? with
  | none => simp [hS] at h
  | some sg => simp [hframe g hn (by simp [hS]), hS] at h ⊢; exact h

theorem sigsOut_resultLayout
    (hframe : ∀ f, ¬ IsBoxedName f → (S[f]?).isSome → S'[f]? = S[f]?)
    (g : Name) (rl : ResultLayout) (hn : ¬ IsBoxedName g)
    (h : Sigs.resultLayout (mkSigs S R) g = some rl)
    : Sigs.resultLayout (mkSigs S' R) g = some rl := by
  simp only [Sigs.resultLayout, mkSigs] at h ⊢
  cases hS : S[g]? with
  | none => simp [hS] at h
  | some sg => simp [hframe g hn (by simp [hS]), hS] at h ⊢; exact h

theorem sigsOut_cloB
    (hex : BoxedSigsExist env S S' R R')
    (g : Name) (ps : Array (Param .impure))
    (hB : NeedsBoxed env (mkSigs S R) g) (h : Sigs.params (mkSigs S R) g = some ps)
    : ∃ ps',
      Sigs.params (mkSigs S' R') (mkBoxedName g) = some ps' ∧ ParamsWeaker ps.toList ps'.toList := by
  simp only [Sigs.params, mkSigs] at h
  cases hS : S[g]? with
  | none => simp [hS] at h
  | some sg =>
    simp only [hS, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨sg', hsg', hbo, -⟩ := hex g sg hB hS
    refine ⟨
      sg'.params,
      by simp [Sigs.params, mkSigs, hsg'],
      ParamsWeaker.of_boxed (by simpa using hbo.arity) fun i hi hi' => by
        simpa using (hbo.params i (by simpa using hi) (by simpa using hi')).1
    ⟩

theorem sigsOut_arity_boxed
    (hex : BoxedSigsExist env S S' R R') (g : Name) (hB : NeedsBoxed env (mkSigs S R) g)
    : (Sigs.params (mkSigs S' R') (mkBoxedName g)).map (·.size)
      = (Sigs.params (mkSigs S R) g).map (·.size) := by
  obtain ⟨-, sg, hsg, -⟩ := id hB
  simp only [mkSigs] at hsg
  cases hS : S[g]? with
  | none => simp [hS] at hsg
  | some sg₀ =>
    simp only [hS, Option.some.injEq] at hsg
    obtain ⟨sg', hsg', hbo, -⟩ := hex g sg₀ hB hS
    simp [Sigs.params, mkSigs, hS, hsg', hbo.arity]

theorem needsBoxed_borrowed
    (hext : ∀ f fB, (f, fB) ∈ borrowedVariants → isExtern env fB = true)
    (hsig : ∀ f fB,
      (f, fB) ∈ borrowedVariants → ∃ sig, S[fB]? = some sig ∧ sig.name = fB ∧ 0 < sig.params.size)
    : ∀ f fB, (f, fB) ∈ borrowedVariants → NeedsBoxed env (mkSigs S R) fB := by
  intro f fB h
  obtain ⟨sig, hs, hn, hp⟩ := hsig f fB h
  refine ⟨?_, ⟨sig, R[fB]?⟩, by simp [mkSigs, hs], ?_⟩
  · rintro ⟨g, rfl⟩
    simp [borrowedVariants, builtins, mkBoxedName] at h
  · simp [RequiresBoxedVersion, hp, hn, hext f fB h]

/-! ## Boxed versions -/

theorem Rel.toSignature_eq
    {Br : Name → Prop} {Aux : AuxName} {d₁ d₂ : Decl .impure} (h : Rel Br Aux S R d₁ d₂)
    : d₂.toSignature = d₁.toSignature := by
  obtain ⟨mid, hm, -, -, rfl⟩ := h
  exact congrArg (·.toSignature) hm

/-- A boxed version satisfies the transported contract of the declaration it boxes. -/
theorem boxedVersion_ok
    {o b : Decl .impure}
    (hb : IsBoxedVersion o b) (hB : NeedsBoxed env (mkSigs S' R) o.name) (hn : ¬ IsBoxedName o.name)
    (hsig : S[o.name]? = some o.toSignature) (hS' : S'[o.name]? = S[o.name]?)
    (hrl_b : (mkSigs S' R).resultLayout b.name = none)
    (ho_ub : Decl.UniqueBinders o)
    {Δ₂ : Env}
    (hty : TypedContracts (mkSigs S R) Δ)
    (hcall : ∀ args t P, Env.boxCloTransport env (mkSigs S' R) Δ o.name args t P → Δ₂ o.name args t P)
    (hwp_o : ∀ args t Q,
      Env.boxCloTransport env (mkSigs S' R) Δ o.name args t Q → Decl.wp (mkSigs S' R) Δ₂ o args t Q)
    {args₂ : List Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : Env.boxCloTransport env (mkSigs S' R) Δ b.name args₂ t Q)
    : Decl.wp (mkSigs S' R) Δ₂ b args₂ t Q := by
  obtain ⟨c, hv, hc | ⟨i, h₁, h₂, ho, rfl⟩⟩ := hb.body
  · rw [hb.name] at h
    simp only [Env.boxCloTransport, unboxedName_boxed hB] at h
    obtain ⟨args₁, P₁, ha, hΔ, hpost⟩ := h
    have htys₂ : Val.HasTys o.params.toList args₂ :=
      (ha.hasTys_iff _).2 (hty.args _ _ _ _ hΔ ⟨o.toSignature, R[o.name]?⟩ (by simp [mkSigs, hsig]))
    have hret : Sigs.ret (mkSigs S' R) o.name = some o.type := by simp [Sigs.ret, mkSigs, hS', hsig]
    refine isBoxedVersion_impureWp hb hv hc hrl_b htys₂
      (fun ps' hps' => ?_)
      (hcall _ _ _ (Env.boxCloTransport_call (unboxedName_of_not hn) (fun _ => id) (fun _ => id) ha hΔ)) ?_
    · simp only [Sigs.params, mkSigs, hS', hsig, Option.map_some, Option.some.injEq] at hps'
      subst hps'; exact htys₂
    · rintro t' r₂ ⟨r₁, hP, hty₁, hrl₁, hbx⟩ hty₂ _
      exact ⟨hty₂ _ hret, hpost t' r₁ hP hty₁ hrl₁ r₂ hbx⟩
  · have hΔo : Env.boxCloTransport env (mkSigs S' R) Δ o.name args₂ t Q := by
      rw [hb.name] at h
      simpa only [Env.boxCloTransport, unboxedName_boxed hB, unboxedName_of_not hn] using h
    exact isBoxedSelector_impureWp hb ho_ub hrl_b h₁ h₂ ho hv (hwp_o args₂ t Q hΔo)

/-! ## The module -/

/--
The Impure-level correctness of the pass, for the shape of its output, the freshness of the new names,
the store after the pass, and the existence of the boxed versions.
-/
theorem impureModuleOk_explicitBoxing
    {outs boxeds : List (Decl .impure)} {decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hnames : BoxingNamesFree decls)
    (hs : Shape env (BoxedRequired env (mkSigs S R)) S R cache decls auxs outs boxeds decls')
    (hfr : NamesFresh decls auxs boxeds) (hsaved : ∀ d ∈ decls, S[d.name]? = some d.toSignature)
    (hframe : ∀ n, (∀ d ∈ auxs.flatten ++ boxeds, d.name ≠ n) → S'[n]? = S[n]?)
    (hfresh : ∀ d ∈ decls, ∀ i,
      S[d.name ++ (`_boxed_const).appendIndexAfter i]? = none
        ∧ ∀ e ∈ cache, e.2 ≠ d.name ++ (`_boxed_const).appendIndexAfter i)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hnullRL : ∀ (f : Name) (sg : Signature .impure), S[f]? = some sg → sg.params.isEmpty → R[f]? = none)
    (hcacheB : ∀ e ∈ cache, ¬ IsBoxedName e.2)
    (hcacheSound : AuxCacheSound S cache)
    (hex : BoxedSigsExist env S S' R R)
    (hauxSigs : ∀ d ∈ auxs.flatten, S'[d.name]? = some d.toSignature)
    (hNB : NeedsBoxed env (mkSigs S' R) = NeedsBoxed env (mkSigs S R))
    : ∀ Δ,
        ModuleAssumptions env (mkSigs S' R) cache Δ (mkSigs S R) → ModuleOk (mkSigs S R) Δ decls
          → ModuleOk (mkSigs S' R)
            (Env.withDecls (mkSigs S' R) (Env.boxCloTransport env (mkSigs S' R) Δ) auxs.flatten) decls' := by
  obtain ⟨Aux, hrel, hlen, hauxs, hAux, hbox, hdecls'⟩ := hs
  have hB : ∀ f, ¬ IsBoxedName f → (BoxedRequired env (mkSigs S R) f ↔ NeedsBoxed env (mkSigs S' R) f) := by
    intro f hf
    rw [hNB]
    exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩
  have hmemD : ∀ {d}, d ∈ decls.toList → d ∈ decls := fun h => by simpa using h
  -- names
  have hnd : (auxs.flatten.map (·.name)).Nodup := by
    have := hfr.nodup
    simp only [newNames, List.map_append] at this
    exact (List.nodup_append.1 this).1
  have hauxName
      : ∀ d ∈ auxs.flatten, ∃ src ∈ decls.toList, ∃ i,
        d.name = src.name ++ (`_boxed_const).appendIndexAfter i := by
    intro d hd
    obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
    exact hfr.auxNames as has d hd'
  have hform
      : ∀ d ∈ auxs.flatten,
        BoxingNameForm d.name ∧ S[d.name]? = none ∧ ∀ g, d.name ≠ mkBoxedName g := by
    intro d hd
    obtain ⟨src, hsrc, i, he⟩ := hauxName d hd
    refine ⟨.inr ⟨_, _, he⟩, he ▸ (hfresh src (hmemD hsrc) i).1, fun g => ?_⟩
    rw [he]
    exact PassProof.boxedConstName_ne_mkBoxedName (hnames src (hmemD hsrc)).1 i g
  have hauxRL : ∀ d ∈ auxs.flatten, R[d.name]? = none := by
    intro d hd
    obtain ⟨src, hsrc, i, he⟩ := hauxName d hd
    exact he ▸ (hunsavedRL src (hmemD hsrc)).2 i
  have hcache : ∀ e ∈ cache, ¬ IsBoxedName e.2 ∧ ∀ d ∈ auxs.flatten, e.2 ≠ d.name := by
    intro e he
    refine ⟨hcacheB e he, fun d hd => ?_⟩
    obtain ⟨src, hsrc, i, hn⟩ := hauxName d hd
    rw [hn]
    exact (hfresh src (hmemD hsrc) i).2 e he
  have hboxInfo
      : ∀ b ∈ boxeds, ∃ d₁ ∈ decls.toList, ∃ o,
        Rel (BoxedRequired env (mkSigs S R)) Aux S R d₁ o
          ∧ RequiresBoxedVersion env ⟨o.toSignature, R[o.name]?⟩ = true
          ∧ IsBoxedVersion o b := by
    intro b hb
    obtain ⟨o, ho, hbv⟩ := hbox.exists_of_mem_right hb
    obtain ⟨hopre, hreq⟩ := List.mem_filter.1 ho
    rcases mem_pre hopre with ⟨as, has, hoa⟩ | hout
    · obtain ⟨v, t₁, t₂, -, hbd, -⟩ := hauxs as has o hoa
      exact (RequiresBoxedVersion.params_ne hreq (hauxRL o (List.mem_flatten.2 ⟨as, has, hoa⟩)) hbd.1).elim
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
      exact ⟨d₁, hd₁, o, hr, hreq, hbv⟩
  have hboxRL : ∀ b ∈ boxeds, R[b.name]? = none := by
    intro b hb
    obtain ⟨d₁, hd₁, o, hr, -, hbv⟩ := hboxInfo b hb
    rw [hbv.name, hr.name_eq]
    exact (hunsavedRL d₁ (hmemD hd₁)).1
  have hnewForm : ∀ d ∈ auxs.flatten ++ boxeds, BoxingNameForm d.name := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (hform d hd).1
    · obtain ⟨-, -, o, -, -, hbv⟩ := hboxInfo d hd
      exact .inl ⟨o.name, hbv.name⟩
  have hframe₁ : ∀ f, ¬ BoxingNameForm f → S'[f]? = S[f]? := fun f hf =>
    hframe f fun d hd he => hf (he ▸ hnewForm d hd)
  have hframe₂ : ∀ f, ¬ IsBoxedName f → (S[f]?).isSome → S'[f]? = S[f]? := by
    intro f hf hS
    refine hframe f fun d hd he => ?_
    rcases List.mem_append.1 hd with hd | hd
    · rw [← he, (hform d hd).2.1] at hS; simp at hS
    · obtain ⟨-, -, o, -, -, hbv⟩ := hboxInfo d hd
      exact hf ⟨o.name, he ▸ hbv.name⟩
  have hnotAux : ∀ f, ¬ BoxingNameForm f → ∀ d ∈ auxs.flatten, d.name ≠ f := fun f hf d hd he =>
    hf (he ▸ (hform d hd).1)
  have hnotW : ∀ f, ¬ BoxingNameForm f → f ∉ newNames auxs boxeds := by
    intro f hf hW
    simp only [newNames, List.mem_map] at hW
    obtain ⟨d, hd, rfl⟩ := hW
    exact hf (hnewForm d hd)
  have hparams := sigsOut_params (R := R) (R' := R) hframe₁
  have hauxSig : ∀ d ∈ auxs.flatten, Sigs.params (mkSigs S' R) d.name = some d.params := fun d hd => by
    simp [Sigs.params, mkSigs, hauxSigs d hd]
  have hauxRL_sigs : ∀ d ∈ auxs.flatten, Sigs.resultLayout (mkSigs S' R) d.name = none := fun d hd => by
    simp [Sigs.resultLayout, mkSigs, hauxSigs d hd, hauxRL d hd]
  have hcacheSig : ∀ e ∈ cache, Sigs.params (mkSigs S' R) e.2 = Sigs.params (mkSigs S R) e.2 := by
    intro e he
    simp only [Sigs.params, mkSigs]
    rw [hframe e.2 fun d hd hn => ?_]
    rcases List.mem_append.1 hd with hd | hd
    · exact (hcache e he).2 d hd hn.symm
    · obtain ⟨-, -, o, -, -, hbv⟩ := hboxInfo d hd
      exact hcacheB e he ⟨o.name, hn ▸ hbv.name⟩
  have hclo := sigsOut_clo (R := R) (R' := R) hframe₂
  have hcloB := sigsOut_cloB hex
  have hretS := sigsOut_ret (R := R) (R' := R) hframe₂
  have hrlS := sigsOut_resultLayout (R := R) hframe₂
  have hret
      : ∀ g rt,
        (¬ IsBoxedName g ∨ NeedsBoxed env (mkSigs S' R) g) → Sigs.ret (mkSigs S R) g = some rt
          → Sigs.ret (mkSigs S' R) g = some rt := fun g rt hg =>
    hretS g rt (hg.elim id (·.1))
  have hrl
      : ∀ g rl,
        (¬ IsBoxedName g ∨ NeedsBoxed env (mkSigs S' R) g)
          → Sigs.resultLayout (mkSigs S R) g = some rl
          → Sigs.resultLayout (mkSigs S' R) g = some rl := fun g rl hg =>
    hrlS g rl (hg.elim id (·.1))
  have hretTy
      : ∀ d₁ ∈ decls, ∀ v₁ : Val,
        v₁.HasTy d₁.type
          → ∀ rt, Sigs.ret (mkSigs S' R) d₁.name = some rt → v₁.HasTy rt := fun d₁ hd₁ v₁ hv rt h => by
    simp only [Sigs.ret, mkSigs, hframe₁ _ (hnames d₁ hd₁).2.1, hsaved d₁ hd₁, Option.map_some,
        Option.some.injEq]
      at h
    exact h ▸ hv
  have hnullRL' : ∀ (g : Name) (sg : Signature .impure), S[g]? = some sg → sg.params = #[] → R[g]? = none :=
    fun g sg hS hp => hnullRL g sg hS (by simp [hp])
  have hnullS' : ∀ (f : Name) (ps : Array (Param .impure)),
      (mkSigs S' R).params f = some ps → ps.isEmpty = true → (mkSigs S' R).resultLayout f = none := by
    intro f ps hps hemp
    by_cases hnew : ∃ d ∈ auxs.flatten ++ boxeds, d.name = f
    · obtain ⟨d, hd, rfl⟩ := hnew
      have hr : R[d.name]? = none :=
        (List.mem_append.1 hd).elim (hauxRL d) (hboxRL d)
      simp only [Sigs.resultLayout, mkSigs]
      cases S'[d.name]? <;> simp [hr]
    · have hfrf : S'[f]? = S[f]? := hframe f fun d hd he => hnew ⟨d, hd, he⟩
      simp only [Sigs.params, Sigs.resultLayout, mkSigs, hfrf] at hps ⊢
      cases hS : S[f]? with
      | none => simp [hS] at hps
      | some sg =>
        simp only [hS, Option.map_some, Option.some.injEq] at hps
        subst hps
        simp [hnullRL f sg hS hemp]
  -- the declarations of the output
  have hcases : ∀ d' ∈ decls', (∃ as ∈ auxs, d' ∈ as) ∨ d' ∈ outs ∨ d' ∈ boxeds := by
    intro d' hd'
    have hd'' : d' ∈ decls'.toList := by simpa using hd'
    rw [hdecls'] at hd''
    rcases List.mem_append.1 hd'' with hpre | hb
    · rcases mem_pre hpre with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr hb)
  have hauxW : ∀ d ∈ auxs.flatten, d.name ∈ newNames auxs boxeds := fun d hd => by
    simp only [newNames, List.map_append, List.mem_append, List.mem_map]
    exact .inl ⟨d, hd, rfl⟩
  have hboxW : ∀ b ∈ boxeds, b.name ∈ newNames auxs boxeds := fun b hb => by
    simp only [newNames, List.map_append, List.mem_append, List.mem_map]
    exact .inr ⟨b, hb, rfl⟩
  have hauxCallee
      : ∀ as ∈ auxs, ∀ d ∈ as, ∀ v t₁ t₂,
        BoxConstDecl v t₁ t₂ d → ∀ c, v = .fap c #[] → c ∉ newNames auxs boxeds := by
    intro as has d hd v t₁ t₂ hbd c hv
    subst hv
    exact hfr.auxCallees as has d hd c ⟨t₁, t₂, hbd⟩
  have hboxedOk
      : ∀ b ∈ boxeds, ∃ d₁ ∈ decls.toList, ∃ o,
        Rel (BoxedRequired env (mkSigs S R)) Aux S R d₁ o
          ∧ IsBoxedVersion o b ∧ NeedsBoxed env (mkSigs S' R) o.name ∧ ¬ IsBoxedName o.name
          ∧ S[o.name]? = some o.toSignature ∧ S'[o.name]? = S[o.name]?
          ∧ ¬ BoxingNameForm o.name := by
    intro b hb
    obtain ⟨d₁, hd₁, o, hr, hreq, hbv⟩ := hboxInfo b hb
    have hnm := (hnames d₁ (hmemD hd₁)).2.1
    have hon : o.name = d₁.name := hr.name_eq
    have hsig : S[o.name]? = some o.toSignature := by
      rw [hon, hr.toSignature_eq]; exact hsaved d₁ (hmemD hd₁)
    have hn : ¬ IsBoxedName o.name := hon ▸ not_isBoxedName hnm
    exact ⟨d₁, hd₁, o, hr, hbv,
      hNB ▸ ⟨hn, ⟨o.toSignature, R[o.name]?⟩, by simp [mkSigs, hsig], hreq⟩,
      hn, hsig, hframe₁ _ (hon ▸ hnm), hon ▸ hnm⟩
  have hauxsC
      : ∀ d ∈ auxs.flatten, ∃ v t₁ t₂,
        IsConst v ∧ BoxConstDecl v t₁ t₂ d
          ∧ ∀ c, v = .fap c #[] → ∀ d' ∈ auxs.flatten, d'.name ≠ c := by
    intro d hd
    obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
    obtain ⟨v, t₁, t₂, hc, hbd, -⟩ := hauxs as has d hd'
    exact ⟨
      v,
      t₁,
      t₂,
      hc,
      hbd,
      fun c hv d' hd'' he => hauxCallee as has d hd' v t₁ t₂ hbd c hv (he ▸ hauxW d' hd'')
    ⟩
  have hauxRet : ∀ d ∈ auxs.flatten, Sigs.ret (mkSigs S' R) d.name = some d.type := fun d hd => by
    simp [Sigs.ret, mkSigs, hauxSigs d hd]
  have hnull
      : ∀ {Δ : Env},
        TypedContracts (mkSigs S R) Δ → ∀ g t P, NeedsBoxed env (mkSigs S' R) g → ¬ Δ g [] t P := by
    rintro Δ hty g t P hg hP
    rw [hNB] at hg
    obtain ⟨-, sg, hsg, hreq⟩ := hg
    have h0 := hty.args g [] t P hP sg hsg
    cases hps : sg.signature.params.toList with
    | nil =>
      have hp0 : sg.signature.params = #[] := Array.toList_eq_nil_iff.1 hps
      simp only [mkSigs] at hsg
      cases hS : S[g]? with
      | none => simp [hS] at hsg
      | some sg₀ =>
        simp only [hS, Option.some.injEq] at hsg
        subst hsg
        dsimp only at hp0
        have hrl0 : R[g]? = none := hnullRL g sg₀ hS (by simp [hp0])
        simp [RequiresBoxedVersion, hp0, hrl0] at hreq
    | cons p ps => rw [hps] at h0; simp [Val.HasTys] at h0
  have hnullRL_Δ : ∀ {Δ : Env}, TypedContracts (mkSigs S R) Δ
      → ∀ g t P, Δ g [] t P → (mkSigs S' R).resultLayout g = none := by
    intro Δ hty g t P hΔ
    by_cases hnew : ∃ d ∈ auxs.flatten ++ boxeds, d.name = g
    · obtain ⟨d, hd, rfl⟩ := hnew
      have hr : R[d.name]? = none := (List.mem_append.1 hd).elim (hauxRL d) (hboxRL d)
      simp only [Sigs.resultLayout, mkSigs]; cases S'[d.name]? <;> simp [hr]
    · have hfrg : S'[g]? = S[g]? := hframe g fun d hd he => hnew ⟨d, hd, he⟩
      simp only [Sigs.resultLayout, mkSigs, hfrg]
      cases hS : S[g]? with
      | none => rfl
      | some sg =>
        have h0 := hty.args g [] t P hΔ ⟨sg, R[g]?⟩ (by simp [mkSigs, hS])
        have hp0 : sg.params.isEmpty = true := by
          cases hp : sg.params.toList with
          | nil => simp [Array.toList_eq_nil_iff.1 hp]
          | cons _ _ => rw [hp] at h0; simp [Val.HasTys] at h0
        simp [hnullRL g sg hS hp0]
  have hTr
      : ∀ {Δ : Env},
        ModuleAssumptions env (mkSigs S' R) cache Δ (mkSigs S R)
          → ∀ f,
            (∀ d ∈ auxs.flatten, d.name ≠ f)
              → ∀ t P,
                Env.boxCloTransport env (mkSigs S' R) Δ f [] t P
                  → ∃ r, P [] r
                    ∧ (∀ rt, Sigs.ret (mkSigs S' R) f = some rt → r.HasTy rt)
                    ∧ (∀ rl, Sigs.resultLayout (mkSigs S' R) f = some rl → r.HasResultLayout rl) := by
    intro Δ hA f hf t P hP
    refine Env.boxCloTransport_nullaryTotal (fun g t' P' hP' =>
      let ⟨r, hr, ht, _⟩ := hA.nullaryDet g t' P' hP'; ⟨r, hr, ht⟩) hA.noBoxedVals (hnull hA.typed)
      (hnullRL_Δ hA.typed)
      (fun hu => ?_)
      hP
    simp only [Sigs.ret, mkSigs]
    rw [hframe f fun d hd he => ?_]
    rcases List.mem_append.1 hd with hd | hd
    · exact hf d hd he
    · obtain ⟨-, -, o, -, hbv, hBo, hn, -⟩ := hboxedOk d hd
      rw [← he, hbv.name, unboxedName_boxed hBo] at hu
      exact hn ⟨o.name, hu⟩
  have hagr : ∀ d' ∈ decls', ∃ sig, mkSigs S' R d'.name = some sig ∧ Impure.Decl.SigAgrees sig.signature d' := by
    intro d' hd'
    rcases hcases d' hd' with ⟨as, has, hd⟩ | hout | hb
    · exact ⟨⟨d'.toSignature, R[d'.name]?⟩, by simp [mkSigs, hauxSigs d' (List.mem_flatten.2 ⟨as, has, hd⟩)], rfl, rfl⟩
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
      refine ⟨⟨d'.toSignature, R[d'.name]?⟩, ?_, rfl, rfl⟩
      simp [mkSigs, hframe₁ _ (hnames d₁ (hmemD hd₁)).2.1, hsaved d₁ (hmemD hd₁),
        hr.toSignature_eq]
    · obtain ⟨-, -, o, -, hbv, hBo, -, hsig, -⟩ := hboxedOk d' hb
      obtain ⟨sig', hsig', hbo, -⟩ := hex o.name o.toSignature (hNB ▸ hBo) hsig
      refine ⟨⟨sig', R[d'.name]?⟩, by simp [mkSigs, hbv.name ▸ hsig'], by rw [hbo.type, hbv.type], ?_⟩
      have hsz : sig'.params.size = d'.params.size := hbo.arity.trans hbv.params.symm
      refine List.ext_getElem (by simpa using hsz) fun i h₁ h₂ => ?_
      simp only [List.getElem_map, Array.getElem_toList]
      simp only [List.length_map, Array.length_toList] at h₁ h₂
      rw [(hbo.params i h₁ (hbo.arity ▸ h₁)).1, (hbv.paramTypes i h₂ (hbv.params ▸ h₂)).1]
  have mkSim : ∀ {Δ₁ Δ₂ : Env} (hA : ModuleAssumptions env (mkSigs S' R) cache Δ₁ (mkSigs S R)),
      (∀ g args t P, (∀ d ∈ auxs.flatten, d.name ≠ g) →
        Env.boxCloTransport env (mkSigs S' R) Δ₁ g args t P → Δ₂ g args t P) →
      (∀ d ∈ auxs.flatten, Δ₂ d.name = Decl.wp (mkSigs S' R) (Env.boxCloTransport env (mkSigs S' R) Δ₁) d) →
      SimHyps env (mkSigs S' R) Aux S R (mkSigs S' R) Δ₁ Δ₂ := fun hA hT_env haux_env =>
    simHyps_of hA hAux hnullRL' hform hcache hT_env haux_env (fun _ _ _ _ _ => id)
      hparams hret hrl hauxSig hauxRL_sigs hcacheSig hcacheSound
      hclo
      (fun g ps hg => hcloB g ps (hNB ▸ hg))
      (fun g hg => sigsOut_arity_boxed hex g (hNB ▸ hg))
  have haux_wp : ∀ {Δb Δ₂ : Env} {as d' args t Q} (has : as ∈ auxs) (hd : d' ∈ as),
      (∀ c, c ∉ newNames auxs boxeds → Δ₂ c = Δb c) →
      Decl.wp (mkSigs S' R) Δb d' args t Q → Decl.wp (mkSigs S' R) Δ₂ d' args t Q := by
    intro Δb Δ₂ as d' args t Q has hd hcal hΔd
    obtain ⟨v, t₁, t₂, hc, hbd, -⟩ := hauxs as has d' hd
    have : args = [] := by have h := hΔd.1; rw [hbd.1] at h; simpa using h.length_eq
    subst this
    exact boxConstDecl_impureWp_congr hbd hc (hauxRL_sigs d' (List.mem_flatten.2 ⟨as, has, hd⟩))
      (fun c hv => hcal c (hauxCallee as has d' hd v t₁ t₂ hbd c hv)) hΔd
  intro Δ hA h
  have hT : Env.NullaryTotal (mkSigs S' R)
      (Env.withDecls (mkSigs S' R) (Env.boxCloTransport env (mkSigs S' R) Δ) auxs.flatten) :=
    withDecls_nullaryTotal hauxsC hauxRet hauxRL_sigs (hTr hA)
  have hsim := mkSim hA
    (fun _ _ _ _ hna h => by rw [withDecls_of_not hna]; exact h)
    (fun _ hd => withDecls_of_mem hnd hd)
  have hout_wp : ∀ {d₁ o}, d₁ ∈ decls.toList → Rel (BoxedRequired env (mkSigs S R)) Aux S R d₁ o →
      ∀ args t Q,
        Env.boxCloTransport env (mkSigs S' R) Δ o.name args t Q →
        Decl.wp (mkSigs S' R)
          (Env.withDecls (mkSigs S' R) (Env.boxCloTransport env (mkSigs S' R) Δ) auxs.flatten) o args t Q := by
    intro d₁ o hd₁ hr args t Q hΔo
    have hd₁' := hmemD hd₁
    have hnm := hnames d₁ hd₁'
    rw [hr.name_eq] at hΔo
    simp only [Env.boxCloTransport, unboxedName_of_not (not_isBoxedName hnm.2.1)] at hΔo
    obtain ⟨args₁, P₁, ha, hΔ₁, hpost⟩ := hΔo
    have hS'd₁ : S'[d₁.name]? = some d₁.toSignature := by
      rw [hframe₁ _ hnm.2.1, hsaved d₁ hd₁']
    refine hr.refines hB hsim hT hnullS'
      (by simp [hsaved d₁ hd₁'])
      (by simp [Sigs.resultLayout, mkSigs, hS'd₁])
      (fun t' v₁ v₂ hb hty hrl₁ hp =>
        hpost t' v₁ hp (hretTy d₁ hd₁' v₁ hty)
          (fun rl hrl' => hrl₁ rl (by
            simp only [Sigs.resultLayout, mkSigs, hS'd₁] at hrl'
            simp [Sigs.resultLayout, mkSigs, hsaved d₁ hd₁', hrl']))
          v₂ hb)
      (hwf.decls d₁ hd₁') hnm.2.2 hnm.2.1 ha
      (fun P hP => hsim.call _ _ _ _ P (not_isBoxedName hnm.2.1) (.inl hnm.2.1) ha hP)
      (h.1 d₁ hd₁' args₁ t P₁ hΔ₁)
  refine ⟨fun d' hd' args t Q hΔd => ?_, hagr⟩
  rcases hcases d' hd' with ⟨as, has, hd⟩ | hout | hb
  · rw [withDecls_of_mem hnd (List.mem_flatten.2 ⟨as, has, hd⟩)] at hΔd
    exact haux_wp has hd (fun c hc => withDecls_of_not fun d hd'' he => hc (he ▸ hauxW d hd'')) hΔd
  · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
    have hnm := hnames d₁ (hmemD hd₁)
    rw [hr.name_eq, withDecls_of_not (hnotAux _ hnm.2.1), ← hr.name_eq] at hΔd
    exact hout_wp hd₁ hr args t Q hΔd
  · obtain ⟨d₁, hd₁, o, hr, hbv, hBo, hn, hsig, hS', hnm⟩ := hboxedOk d' hb
    rw [withDecls_of_not (fun d hd => hbv.name ▸ (hform d hd).2.2 _)] at hΔd
    have hrl_b : (mkSigs S' R).resultLayout d'.name = none := by
      simp only [Sigs.resultLayout, mkSigs]; cases S'[d'.name]? <;> simp [hboxRL d' hb]
    exact boxedVersion_ok hbv hBo hn hsig hS' hrl_b (hr.wf (hwf.decls d₁ (hmemD hd₁))).uniqueBinders
      hA.typed (fun _ _ _ h' => by rw [withDecls_of_not (hnotAux o.name hnm)]; exact h')
      (hout_wp hd₁ hr) hΔd

theorem nodup_name_eq
    {l : List (Decl .impure)} (hnd : (l.map (·.name)).Nodup)
    {d' : Decl .impure}
    (hd : d ∈ l) (hd' : d' ∈ l) (he : d'.name = d.name)
    : d' = d := by
  have h₁ := find?_name_eq hnd hd
  have h₂ := find?_name_eq hnd hd'
  rw [he, h₁] at h₂
  exact (Option.some.inj h₂).symm

/-- After the pass, the store has boxed versions of the callees whose closures are retargeted. -/
theorem boxedSigsExist_of
    {outs boxeds : List (Decl .impure)} {decls' : Array (Decl .impure)}
    (hnames : BoxingNamesFree decls)
    (hs : Shape env (BoxedRequired env (mkSigs S R)) S R cache decls auxs outs boxeds decls')
    (hfr : NamesFresh decls auxs boxeds) (hsaved : ∀ d ∈ decls, S[d.name]? = some d.toSignature)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hsavedS : ∀ d ∈ auxs.flatten ++ boxeds, ∃ d' ∈ auxs.flatten ++ boxeds,
      d'.name = d.name ∧ S'[d.name]? = some d'.toSignature)
    (hframe : ∀ n, (∀ d ∈ auxs.flatten ++ boxeds, d.name ≠ n) → S'[n]? = S[n]?)
    (himp : ∀ f sig,
      NeedsBoxed env (mkSigs S R) f → S[f]? = some sig → (∀ d ∈ decls, d.name ≠ f)
        → ∃ sig', S[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig ∧ R[mkBoxedName f]? = none)
    : BoxedSigsExist env S S' R R := by
  obtain ⟨Aux, hrel, hlen, hauxs, -, hbox, -⟩ := hs
  have hnd : ((auxs.flatten ++ boxeds).map (·.name)).Nodup := by simpa [newNames] using hfr.nodup
  have hauxRL : ∀ d ∈ auxs.flatten, R[d.name]? = none := by
    intro d hd
    obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
    obtain ⟨src, hsrc, i, he⟩ := hfr.auxNames as has d hd'
    exact he ▸ (hunsavedRL src (by simpa using hsrc)).2 i
  intro f sig hB hS
  by_cases hf : ∃ d₁ ∈ decls, d₁.name = f
  · obtain ⟨d₁, hd₁, rfl⟩ := hf
    rw [hsaved d₁ hd₁] at hS
    cases hS
    obtain ⟨o, ho, hr⟩ := hrel.exists_of_mem_left (by simpa using hd₁)
    have ho' : o ∈ (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten :=
      (perm_pre hlen).mem_iff.2 (List.mem_append_right _ ho)
    have hsigo := hr.toSignature_eq
    have hon : o.name = d₁.name := hr.name_eq
    obtain ⟨sg, hsg, hreq⟩ := hB.2
    simp only [mkSigs, hsaved d₁ hd₁, Option.some.injEq] at hsg
    subst hsg
    have hreqo : RequiresBoxedVersion env ⟨o.toSignature, R[o.name]?⟩ = true := by
      rw [hsigo]; exact hreq
    obtain ⟨b, hb, hbv⟩ := hbox.exists_of_mem_left (List.mem_filter.2 ⟨ho', hreqo⟩)
    have hbm : b ∈ auxs.flatten ++ boxeds := List.mem_append_right _ hb
    obtain ⟨d', hd', hn', hS'⟩ := hsavedS b hbm
    have := nodup_name_eq hnd hbm hd' hn'
    subst this
    have hop : o.params = d₁.params := hr.params_eq
    have hot : o.type = d₁.type := congrArg (·.type) hsigo
    refine ⟨d'.toSignature, by rw [← hon, ← hbv.name]; exact hS', ⟨?_, ?_, ?_⟩,
      (hunsavedRL d₁ hd₁).1⟩
    · show d'.type = d₁.type.boxed
      rw [hbv.type, hot]
    · show d'.params.size = d₁.params.size
      rw [hbv.params, hop]
    · intro i h h'
      have := hbv.paramTypes i h (by rw [hop]; exact h')
      simp only [hop] at this
      exact this
  · obtain ⟨sig', hS'', hbo, hrl'⟩ := himp f sig hB hS fun d hd he => hf ⟨d, hd, he⟩
    refine ⟨sig', ?_, hbo, hrl'⟩
    rw [hframe _ fun d hd he => ?_]
    · exact hS''
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
      obtain ⟨src, hsrc, i, hn⟩ := hfr.auxNames as has d hd'
      rw [hn] at he
      exact PassProof.boxedConstName_ne_mkBoxedName (hnames src (by simpa using hsrc)).1 i f he
    · obtain ⟨o, ho, hbv⟩ := hbox.exists_of_mem_right hd
      obtain ⟨hopre, hreq⟩ := List.mem_filter.1 ho
      rcases mem_pre hopre with ⟨as, has, hoa⟩ | hout
      · obtain ⟨v, t₁, t₂, -, hbd, -⟩ := hauxs as has o hoa
        exact RequiresBoxedVersion.params_ne hreq (hauxRL o (List.mem_flatten.2 ⟨as, has, hoa⟩)) hbd.1
      · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
        rw [hbv.name, hr.name_eq] at he
        exact hf ⟨d₁, by simpa using hd₁, mkBoxedName_inj he⟩

end Lean.Compiler.LCNF.ExplicitBoxingSpec
