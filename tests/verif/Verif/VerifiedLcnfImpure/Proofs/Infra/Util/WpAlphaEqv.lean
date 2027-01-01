module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpRenames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.AlphaEqv

/-!
Soundness of `Code.alphaEqv` for the Impure-level semantics. Types that `eqvType` relates make the
same claims, since only constants are types of values.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.AlphaEqv

open Sem InternalizeSpec
open Sem.Impure

/-! ## Types -/

theorem _root_.Lean.Compiler.LCNF.Sem.Impure.Val.HasTy.const {ty : Expr} {v : Val} (h : v.HasTy ty)
    : ∃ n, ty = .const n [] := by
  unfold Val.HasTy at h
  split at h <;> first | exact ⟨_, rfl⟩ | skip
  split at h
  · exact ScalarTy.ofExpr?_eq_some ‹_›
  · exact h.elim

theorem eqvType_hasTy {σ : FVarIdMap FVarId} {e₁ e₂ : Expr} (h : (eqvType e₁ e₂).run σ = true)
    : Val.HasTy e₁ = Val.HasTy e₂ := by
  have hnc : ∀ e, (∀ n, e ≠ .const n []) → Val.HasTy e = fun _ => False := fun e he =>
    funext fun v => propext ⟨fun hv => (he _ (Val.HasTy.const hv).choose_spec).elim, False.elim⟩
  unfold eqvType at h
  split at h
  · rw [hnc _ (by simp), hnc _ (by simp)]
  · rw [hnc _ (by simp), hnc _ (by simp)]
  · rw [hnc _ (by simp), hnc _ (by simp)]
  · have h' : (e₁ == e₂) = true := h
    by_cases h₁ : ∃ n, e₁ = .const n []
    · obtain ⟨n, rfl⟩ := h₁; rw [exprBEq_const _ _ _ h']
    · by_cases h₂ : ∃ n, e₂ = .const n []
      · obtain ⟨n, rfl⟩ := h₂
        rw [exprBEq_symm] at h'
        rw [exprBEq_const _ _ _ h']
      · rw [hnc _ (fun n he => h₁ ⟨n, he⟩), hnc _ (fun n he => h₂ ⟨n, he⟩)]

theorem withParams_go_types
    {ps₁ ps₂ : Array (Param pu)} {x : EqvM Bool} (hsize : ps₂.size = ps₁.size)
    (i : Nat) (σ : FVarIdMap FVarId) (h : (withParams.go ps₁ ps₂ x hsize i).run σ = true)
    : ListRel
      (fun p₁ p₂ => Val.HasTy p₁.type = Val.HasTy p₂.type)
      (ps₁.toList.drop i) (ps₂.toList.drop i) := by
  induction i using withParams.go.induct ps₁ ps₂ hsize generalizing σ with
  | case1 i h₁ h₂ ih =>
    rw [withParams.go.eq_def] at h
    simp only [h₁, ↓ reduceDIte] at h
    rw [List.drop_eq_getElem_cons (l := ps₁.toList) (by simpa using h₁),
      List.drop_eq_getElem_cons (l := ps₂.toList) (by simpa using h₂)]
    rw [ReaderT.run_bind, id_bind] at h
    split at h
    · next heq =>
        refine ⟨?_, ih _ h⟩
        simp only [Array.getElem_toList]
        exact eqvType_hasTy heq
    · simp [id_pure] at h
  | case2 i h₁ =>
    rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    trivial

theorem withParams_types
    {ps₁ ps₂ : Array (Param pu)} {x : EqvM Bool} {σ : FVarIdMap FVarId}
    (h : (withParams ps₁ ps₂ x).run σ = true)
    : ListRel (fun p₁ p₂ => Val.HasTy p₁.type = Val.HasTy p₂.type) ps₁.toList ps₂.toList := by
  unfold withParams at h
  split at h
  · next hsize => simpa using withParams_go_types hsize 0 σ h
  · simp [id_pure] at h

theorem hasTys_of_listRel
    : {ps₁ ps₂ : List (Param .impure)}
      → ListRel (fun p₁ p₂ => Val.HasTy p₁.type = Val.HasTy p₂.type) ps₁ ps₂
      → ∀ {vs}, Val.HasTys ps₁ vs → Val.HasTys ps₂ vs
  | [], [], _, [], _ => trivial
  | _ :: _, _ :: _, h, _ :: _, ⟨hv, hvs⟩ => ⟨h.1 ▸ hv, hasTys_of_listRel h.2 hvs⟩
  | [], [], _, _ :: _, h
  | _ :: _, _ :: _, _, [], h =>
    h.elim
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    h.elim

/-! ## Values -/

theorem Impure.LetValue.wp_of_eqv
    {sig : Sigs} {Δ : Env} {t : Impure.Trace} {K : Impure.Post} {σ : FVarIdMap FVarId} {ρ₁ ρ₂ : ValEnv}
    {ty₁ ty₂ : Expr} {v₁ v₂ : LetValue .impure}
    (h : (eqvLetValue v₁ v₂).run σ = true) (ht : ScalarTy.ofExpr? ty₁ = ScalarTy.ofExpr? ty₂)
    (hρ : ∀ y, LetValue.fv v₂ y → ρ₂ y = ρ₁ (ren σ y))
    : LetValue.wp sig Δ ρ₁ ty₁ v₁ t K = LetValue.wp sig Δ ρ₂ ty₂ v₂ t K := by
  have hargs
      : ∀ {as₁ as₂ : Array (Arg .impure)},
        (eqvArgs as₁ as₂).run σ = true → (∀ y, .fvar y ∈ as₂ → LetValue.fv v₂ y)
          → ρ₁.evalArgs as₁ = ρ₂.evalArgs as₂ := fun h hs =>
    evalArgs_of_eqvArgs h fun y hy => hρ y (hs y hy)
  unfold eqvLetValue at h
  split at h
    <;> simp only [andM_run, ReaderT.run_pure, id_pure, id_bool_eq, Bool.and_eq_true, beq_iff_eq,
        eqvFVar_run]
      at h
    <;> simp only [LetValue.fv] at hρ hargs <;> simp only [LetValue.wp]
  all_goals
    first
    | (simp at h; done)
    | rfl
    | (
        (try simp only [and_assoc] at h)
        repeat (obtain ⟨h', h⟩ := h)
        subst_vars
        (try rw [hargs ‹(eqvArgs _ _).run σ = true› (fun y hy => by simp [hy])])
        (try rw [hρ _ (by simp)])
        (try rw [ht])
        (try rfl)
        done
      )

/-! ## Soundness -/

theorem Impure.Code.Wp.of_eqv
    {sig : Sigs} {Δ : Env} {Q : Impure.Post}
    (c₁ c₂ : Code .impure) (σ : FVarIdMap FVarId)
    {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv} {t : Impure.Trace}
    (h : (eqv c₁ c₂).run σ = true) (hi : AlphaInv σ c₁ c₂) (hr : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂)
    (hw : Code.Wp sig Δ J₁ ρ₁ t Q c₁)
    : Code.Wp sig Δ J₂ ρ₂ t Q c₂ := by
  induction h using eqv_induction generalizing J₁ J₂ ρ₁ ρ₂ t with
  | let_ σ decl₁ k₁ decl₂ k₂ _ ht hv _ ih =>
    have hρv : ∀ y, LetValue.fv decl₂.value y → ρ₂ y = ρ₁ (ren σ y) := fun y hy =>
      hr.val y (by simp [Code.fv, hy])
    let .let K hK hty hk := hw
    refine .let K (Impure.LetValue.wp_of_eqv hv (eqvType_scalarTy exprEqvSpec ht) hρv ▸ hK)
      (fun t' r hr' => eqvType_hasTy ht ▸ hty t' r hr')
      fun t' r hr' => ih ?_ ?_ (hk t' r hr')
    · exact hi.bind (.refl _) (.refl _)
        (fun y hy hne => by rcases hy with hy | hy <;> simp_all [FV, Code.fv, Code.jfv])
        hi.wf₁.2 hi.wf₂.2
    · exact hr.bindVal hi (by simp [Code.binders]) (by simp [Code.binders])
        (fun y hy hne => by simp_all [Code.fv])
        (fun y hy => by simp_all [Code.jfv])
        r
  | jp σ decl₁ k₁ decl₂ k₂ _ _ hwp _ _ ihb ihk =>
    have hpt := withParams_types hwp
    have hsize := (withParams_run hwp).1
    have hlen : decl₁.params.toList.length = decl₂.params.toList.length := by simp [hsize]
    have hw₁ := (Code.casesWF_jp _ _).1 hi.wf₁
    have hw₂ := (Code.casesWF_jp _ _).1 hi.wf₂
    have hbk : ∀ (j : FVarId) (ps b k : List FVarId), (j :: k).Sublist (j :: (ps ++ b ++ k)) :=
      fun j ps b k => .cons_cons _ (List.sublist_append_right _ _)
    have hbb : ∀ (j : FVarId) (ps b k : List FVarId), (ps ++ b).Sublist (j :: (ps ++ b ++ k)) :=
      fun j ps b k => (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
    have hbp : ∀ (j : FVarId) (ps b k : List FVarId), (j :: ps).Sublist (j :: (ps ++ b ++ k)) :=
      fun j ps b k =>
        .cons_cons _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
    have hfv₂ := Code.fv_jp decl₂ k₂
    have hjfv₂ := Code.jfv_jp decl₂ k₂
    rw [Code.Wp.jp_iff'] at hw ⊢
    intro X hX
    refine ihk ?_ ?_
      (hw X fun t' vs hvs hty hb₁ => hX t' vs (by rw [hvs, hsize]) (hasTys_of_listRel hpt hty) ?_)
    · refine hi.bind ?_ ?_ (fun y hy hne => ?_) hw₁.2 hw₂.2
      · rw [Code.binders_jp]; exact hbk _ _ _ _
      · rw [Code.binders_jp]; exact hbk _ _ _ _
      · rcases hy with hy | hy
        · exact .inl ((hfv₂ y).2 (.inr hy))
        · exact .inr ((hjfv₂ y).2 (.inr ⟨hne, hy⟩))
    · refine hr.bindJp hi ?_ ?_
        (fun y hy => (hfv₂ y).2 (.inr hy))
        (fun y hy hne => (hjfv₂ y).2 (.inr ⟨hne, hy⟩))
        X
      · rw [Code.binders_jp]; exact List.mem_cons_self
      · rw [Code.binders_jp]; exact List.mem_cons_self
    · refine ihb ?_ ?_ hb₁
      · refine hi.params hlen ?_ ?_ (fun y hy hp => ?_) hw₁.1 hw₂.1
        · rw [Code.binders_jp]; exact hbb _ _ _ _
        · rw [Code.binders_jp]; exact hbb _ _ _ _
        · rcases hy with hy | hy
          · exact .inl ((hfv₂ y).2 (.inl ⟨hp, hy⟩))
          · exact .inr ((hjfv₂ y).2 (.inl hy))
      · refine hr.params hi hlen (by simpa [hsize] using hvs) ?_ ?_
          (fun y hy hp => (hfv₂ y).2 (.inl ⟨hp, hy⟩))
          (fun y hy => (hjfv₂ y).2 (.inl hy))
          X
        · rw [Code.binders_jp]; exact hbp _ _ _ _
        · rw [Code.binders_jp]; exact hbp _ _ _ _
  | jmp σ j₂ as₁ as₂ _ hargs =>
    let .jmp has hj := hw
    exact .jmp
      ((evalArgs_of_eqvArgs hargs fun y hy => hr.val y (by simpa [Code.fv] using hy)).symm.trans
        has)
      (hr.jmp j₂ _ _ (by simp [Code.jfv]) hj)
  | ret σ x₂ =>
    let .ret hx hq := hw; exact .ret ((hr.val x₂ (by simp [Code.fv])).trans hx) hq
  | unreach =>
    nomatch hw
  | inc _ _ _ _ _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ _ _ _ _ ih | del _ _ _ _ _ _ _ _ ih =>
    cases hw <;> constructor
      <;> exact ih
        (hi.sub (.refl _) (.refl _)
          (fun y hy => by rcases hy with hy | hy <;> simp_all [FV, Code.fv, Code.jfv])
          hi.wf₁.2 hi.wf₂.2)
        (hr.sub (fun y hy => by simp_all [Code.fv]) (fun y hy => by simp_all [Code.jfv])) ‹_›
  | oset _ _ _ _ _ _ _ _ _ _ he _ ih
  | uset _ _ _ _ _ _ _ _ _ _ ih
  | sset _ _ _ _ _ _ _ _ _ _ _ _ he _ ih
  | setTag _ _ _ _ _ _ _ _ _ ih =>
    cases hw <;> constructor
      <;> first
        | (rw [hr.val _ (.inl rfl)]; assumption)
        | (rw [hr.val _ (.inr (.inl rfl))]; assumption)
        | (rw [← evalArg_of_eqvArg he fun z hz => hr.val z (.inr (.inl hz))]; assumption)
        | (rw [← eqvType_scalarTy exprEqvSpec he]; assumption)
        | assumption
        | exact ih
            (hi.sub (.refl _) (.refl _)
              (fun y hy => by rcases hy with hy | hy <;> simp_all [FV, Code.fv, Code.jfv])
              hi.wf₁.2 hi.wf₂.2)
            (hr.set hi (.inl rfl)
              (fun y hy => by simp_all [Code.fv])
              (fun y hy => by simp_all [Code.jfv])
              _)
            ‹_›
  | cases σ cs₁ cs₂ _ htn hd _ halts ih =>
    obtain ⟨hnd₁, hdef₁, hwf₁⟩ := (Code.casesWF_cases cs₁).1 hi.wf₁
    obtain ⟨hnd₂, hdef₂, hwf₂⟩ := (Code.casesWF_cases cs₂).1 hi.wf₂
    obtain ⟨dv, tag, k, hdv, hs, hsh, hsel, hk⟩ := Code.Wp.cases_of hnd₁ hw
    have hrel := altsRel_of_listRel halts
    have hsel' : selectAlt tag (sortAlts cs₁.alts).toList = some k := by
      rw [← selectAlt_perm (sortAlts_perm cs₁.alts).symm hnd₁ hdef₁ tag]; exact hsel
    obtain ⟨-, k₂, hsel₂, hkk⟩ := hrel.selectAlt hsel'
    have hsel₂' : selectAlt tag cs₂.alts.toList = some k₂ := by
      rw [selectAlt_perm (sortAlts_perm cs₂.alts).symm hnd₂ hdef₂ tag]; exact hsel₂
    obtain ⟨a, ha, rfl⟩ := selectAlt_mem hsel
    obtain ⟨b, hb, rfl⟩ := selectAlt_mem hsel₂'
    have ha' : a ∈ cs₁.alts := by simpa using ha
    have hb' : b ∈ cs₂.alts := by simpa using hb
    refine Code.Wp.cases_intro (dv := dv) ?_ (htn ▸ hs) ?_ hsel₂' ?_
    · rw [hr.val _ ((Code.fv_cases _ _).2 (.inl rfl)), ← hd]; exact hdv
    · intro info k' hk' hm hc
      obtain ⟨k₁, hk₁, hm₁⟩ := hrel.ctor_mem_right ((sortAlts_perm _).mem_iff.2 hm)
      exact hsh info k₁ hk₁ ((sortAlts_perm _).mem_iff.1 hm₁) hc
    · refine ih a ha' _ hkk ?_ ?_ hk
      · refine hi.sub (Code.binders_sublist_of_mem ha') (Code.binders_sublist_of_mem hb')
          (fun y hy => ?_)
          (hwf₁ a ha') (hwf₂ b hb')
        rcases hy with hy | hy
        · exact .inl ((Code.fv_cases _ _).2 (.inr ⟨b, hb', hy⟩))
        · exact .inr ((Code.jfv_cases _ _).2 ⟨b, hb', hy⟩)
      · exact hr.sub
          (fun y hy => (Code.fv_cases _ _).2 (.inr ⟨b, hb', hy⟩))
          (fun y hy => (Code.jfv_cases _ _).2 ⟨b, hb', hy⟩)
  | letValues σ ps₁ ps₂ f as₁ as₂ k₁ k₂ _ _ _ hargs hwp _ ih =>
    have hpt := withParams_types hwp
    have hsize := (withParams_run hwp).1
    have hlen : ps₁.toList.length = ps₂.toList.length := by simp [hsize]
    let .letValues K has hcall hk := hw
    have has' : ρ₂.evalArgs as₂ = some _ :=
      (evalArgs_of_eqvArgs hargs fun y hy => hr.val y (.inl hy)).symm.trans has
    refine .letValues (fun t' rvs => rvs.length = ps₁.toList.length ∧ K t' rvs) has' ?_ ?_
    · refine Impure.Call.mono (.refl _) (fun t' r hres => ?_) hcall
      simp only [Option.Holds_bind, Option.Holds_pure] at hres ⊢
      obtain ⟨rvs, hu, hrl, hty, hkr⟩ := hres
      exact ⟨rvs, hu, by rw [hrl, hlen], hasTys_of_listRel hpt hty, hrl, hkr⟩
    · intro t' rvs ⟨hvs, hkr⟩
      refine ih ?_ ?_ (hk t' rvs hkr)
      · exact hi.params hlen (.refl _) (.refl _)
          (fun y hy hp => by rcases hy with hy | hy; exact .inl (.inr ⟨hp, hy⟩); exact .inr hy)
          hi.wf₁.2 hi.wf₂.2
      · have hn₁ : (ps₁.toList.map (·.fvarId)).Nodup :=
          hi.nodup₁.sublist (List.sublist_append_left _ _)
        refine ⟨bindAll_insertParams hlen (hvs.trans hlen) hn₁ fun y hy hp => ?_, fun y t'' vs hy => ?_⟩
        · exact ⟨
            hr.val y (.inr ⟨hp, hy⟩),
            fun hm => hi.fresh y (.inl (.inr ⟨hp, hy⟩)) (List.mem_append_left _ hm)
          ⟩
        · have hp : y ∉ ps₂.toList.map (·.fvarId) := fun hm =>
            hi.not_mem₂ (.inr hy) (List.mem_append_left _ hm)
          rw [ren_insertParams_of_not_mem hp]
          exact hr.jmp y t'' vs hy
  | returnValues σ as₁ as₂ _ _ _ hargs =>
    let .returnValues has hmk hq := hw
    exact .returnValues
      ((evalArgs_of_eqvArgs hargs fun y hy => hr.val y hy).symm.trans has) hmk hq

end Lean.Compiler.LCNF.AlphaEqv

namespace Lean.Compiler.LCNF.Sem

open AlphaEqv
open Impure

/-- Soundness of `Code.alphaEqv` at the Impure level. -/
theorem Impure.Code.Wp.of_alphaEqv
    {c₁ c₂ : Code .impure} (h : Code.alphaEqv c₁ c₂ = true) (hn₁ : (Code.binders c₁).Nodup)
    (hh₂ : Code.Hygienic c₂) (hfresh : ∀ y, Code.fv c₂ y ∨ Code.jfv c₂ y → y ∉ Code.binders c₁)
    (hw₁ : Code.CasesWF c₁) (hw₂ : Code.CasesWF c₂)
    {sig : Sigs} {Δ : Env} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace} {Q : Impure.Post}
    : Code.Wp sig Δ J ρ t Q c₁ → Code.Wp sig Δ J ρ t Q c₂ :=
  AlphaEqv.Impure.Code.Wp.of_eqv c₁ c₂ {} h
    ⟨
      hn₁,
      hh₂,
      fun y hy => by simpa using hfresh y hy,
      fun y z _ _ he => by simpa using he,
      hw₁,
      hw₂
    ⟩
    ⟨fun y _ => by simp, fun y _ vs _ hj => by simpa using hj⟩

end Lean.Compiler.LCNF.Sem
