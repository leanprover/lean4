module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic

/-! Renaming refines in the Impure-level semantics. -/

@[expose] public section

namespace Lean.Compiler.LCNF.InternalizeSpec

open Sem AlphaEqv
open Sem.Impure

theorem Impure.LetValue.wp_rename
    {sig : Sigs} {Δ : Env} {type : Expr} {t : Impure.Trace} {K : Impure.Post} {σ : Ren} {ρ₁ ρ₂ : ValEnv}
    {v : LetValue .impure} (h : ∀ y, LetValue.fv v y → ρ₂ (σ y) = ρ₁ y)
    : LetValue.wp sig Δ ρ₂ type (LetValue.rename σ v) t K = LetValue.wp sig Δ ρ₁ type v t K := by
  have hargs
      : ∀ as : Array (Arg .impure),
        (∀ x, .fvar x ∈ as → LetValue.fv v x)
          → ρ₂.evalArgs (as.map (Arg.rename σ)) = ρ₁.evalArgs as := fun as has =>
    evalArgs_rename fun x hx => h x (has x hx)
  cases v <;> simp only [LetValue.fv] at h hargs <;> simp only [LetValue.rename, LetValue.wp]
  case fvar f as => rw [h f (.inl rfl), hargs as fun _ => .inr]
  case ctor => rw [hargs _ fun _ => id]
  case fap => rw [hargs _ fun _ => id]
  case pap => rw [hargs _ fun _ => id]
  case reuse y _ _ as _ => rw [h y (.inl rfl), hargs as fun _ => .inr]
  all_goals first | rfl | rw [h _ rfl]

theorem Impure.Code.Wp.of_renames
    {sig : Sigs} {Δ : Env} {Q : Impure.Post}
    (c₁ c₂ : Code .impure) (σ : Ren)
    {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv} {t : Impure.Trace}
    (h : Code.Renames σ c₁ c₂) (hi : RenInv σ c₁ c₂) (hr : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂)
    (hw : Code.Wp sig Δ J₁ ρ₁ t Q c₁)
    : Code.Wp sig Δ J₂ ρ₂ t Q c₂ := by
  induction h using Code.Renames.induction generalizing J₁ J₂ ρ₁ ρ₂ t with
  | let_ σ d₁ k₁ d₂ k₂ _ _ ht hv _ ih =>
    let .let K hK hty hk := hw
    refine .let K (by rw [hv, ht, Impure.LetValue.wp_rename fun y hy => hr.val y (.inl hy)]; exact hK)
      (ht ▸ hty) fun t' r hr' => ih hi.let_ (hr.let_ hi r) (hk t' r hr')
  | letValues σ ps₁ f as k₁ _ ps₂ k₂ _ _ hps _ ih =>
    have hlen := hps.length_eq
    let .letValues K hargs hvc hk := hw
    refine .letValues (fun t' rvs => rvs.length = ps₂.toList.length ∧ K t' rvs)
      ((evalArgs_rename fun y hy => hr.val y (.inl hy)).trans hargs) ?_
      fun t' vs ⟨hvs, hK⟩ => ih (hi.letValues hlen) (hr.letValues hi hlen hvs) (hk t' vs hK)
    refine Impure.Call.mono (.refl _) (fun t' r hr' => ?_) hvc
    cases hu : r.unpackUnboxedRet with
    | none => simp [hu] at hr'
    | some rvs =>
      simp only [hu, Option.Holds] at hr' ⊢
      exact ⟨by rw [hr'.1, hlen], Val.HasTys.of_types_eq hps.types_eq.symm hr'.2.1,
        by rw [hr'.1, hlen], hr'.2.2⟩
  | jp σ decl₁ k₁ decl₂ k₂ _ _ _ hps _ _ ihb ihk =>
    have hlen := hps.length_eq
    rw [Code.Wp.jp_iff'] at hw ⊢
    intro X hX
    refine ihk hi.jpCont (hr.jpCont hi X)
      (hw X fun t' vs hvs hty hb₁ =>
        hX t' vs (by rw [hvs]; simpa using hlen) (Val.HasTys.of_types_eq hps.types_eq.symm hty) ?_)
    exact ihb (hi.jpBody hlen) (hr.jpBody hi hlen (by rw [← hlen]; simpa using hvs) X) hb₁
  | cases σ cs₁ cs₂ _ htn _ hd halts ih =>
    refine Code.Wp.cases_of_altsRel htn (by rw [hd, hr.val _ ((Code.fv_cases _ _).2 (.inl rfl))])
      halts
      (fun a ha b hb hk hk₁ => ?_)
      hw
    have ha' : a ∈ cs₁.alts := by simpa using ha
    exact ih a ha' _ hk (hi.alt ha' (by simpa using hb)) (hr.alt ha') hk₁
  | jmp σ j as =>
    let .jmp has hj := hw
    exact .jmp ((evalArgs_rename fun y hy => hr.val y hy).trans has) (hr.jmp j _ _ rfl hj)
  | ret σ x =>
    let .ret hx hq := hw; exact .ret ((hr.val x rfl).trans hx) hq
  | returnValues σ as _ _ =>
    let .returnValues hargs hmk hq := hw
    exact .returnValues ((evalArgs_rename fun y hy => hr.val y hy).trans hargs) hmk hq
  | unreach =>
    nomatch hw
  | inc _ _ _ _ _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ _ _ _ _ ih | del _ _ _ _ _ _ _ _ ih =>
    cases hw <;> constructor
      <;> exact ih (hi.sub (.refl _) (fun y hy => .inr hy) (fun y hy => hy) hi.sep)
        (hr.sub (fun y hy => .inr hy) (fun y hy => hy)) ‹_›
  | oset _ _ _ _ _ _ _ _ _ _ ih
  | uset _ _ _ _ _ _ _ _ _ _ ih
  | sset _ _ _ _ _ _ _ _ _ _ _ _ ih
  | setTag _ _ _ _ _ _ _ _ _ ih =>
    cases hw <;> constructor
      <;> first
        | (rw [hr.val _ (.inl rfl)]; assumption)
        | (rw [hr.val _ (.inr (.inl rfl))]; assumption)
        | (rw [Arg.evalArg_rename fun z hz => hr.val z (.inr (.inl hz))]; assumption)
        | assumption
        | exact ih
            (hi.sub (.refl _) (fun y hy => by simp [Code.fv, hy]) (fun y hy => by exact hy) hi.sep)
            (hr.set hi (.inl rfl) (fun y hy => by simp [Code.fv, hy]) (fun y hy => by exact hy) _)
            ‹_›

/-- A renaming of a closed declaration refines it at the Impure level. -/
theorem Impure.Decl.wp_of_renames
    {sig : Sigs} {Δ : Env} {d₁ d₂ : Decl .impure} {args : List Val} {t : Impure.Trace}
    {Q : Impure.Post} (h : Decl.Renames d₁ d₂) (hc : Decl.Closed d₁) (hs : Decl.KindsSep d₁)
    : Decl.wp sig Δ d₁ args t Q → Decl.wp sig Δ d₂ args t Q := by
  have ht : d₂.type = d₁.type := by have := congrArg (·.type) h.eq; simpa using this
  have hn : d₂.name = d₁.name := by have := congrArg (·.name) h.eq; simpa using this
  unfold Decl.wp
  rintro ⟨hty, hw⟩
  refine ⟨Val.HasTys.of_types_eq h.params.types_eq.symm hty, ?_⟩
  revert hw
  rcases hv₁ : d₁.value with c₁ | e
  · obtain ⟨c₂, hv₂, hr⟩ := h.code hv₁
    simp only [hv₂, ht, hn]
    simp only [Decl.Closed, Decl.KindsSep, hv₁] at hc hs
    have hu := h.fresh
    simp only [Decl.UniqueBinders, hv₂, List.nodup_append] at hu
    have hlen' := h.params.length_eq
    intro hw
    refine Impure.Code.Wp.of_renames c₁ c₂ _ hr ⟨hu.2.1, fun y hy hm => ?_, fun y z hy hz he => ?_, hs⟩
      ⟨fun y hy => ?_, fun y _ vs hy => absurd hy (hc.2 y)⟩ hw
    · rcases hy with hy | hy
      · exact hu.2.2 _ (Ren.setParams_mem id hlen' (hc.1 y hy)) _ hm rfl
      · exact hc.2 y hy
    · exact Ren.setParams_inj id hlen' hu.1 (hc.1 y hy) (hc.1 z hz) he
    · exact bindAll_setParams hlen' (by rw [← hlen']; simpa using hty.length_eq) hu.1 y fun hp =>
        absurd (hc.1 y hy) hp
  · simp only [h.extern hv₁, hn, ht]
    exact id

end Lean.Compiler.LCNF.InternalizeSpec
