module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HeapLemmas
import all Lean.Compiler.LCNF.Basic

/-!
Soundness of `InternalizeSpec.Code.Renames` with respect to the Heap-level semantics `Heap.Code.Wp`:
a consistent renaming to pairwise distinct new variables refines the original code. This is the
Heap-level counterpart of `Proofs/Infra/Util/Renames.lean` and reuses its syntactic invariant
`RenInv`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InternalizeSpec

open Sem AlphaEqv
open Sem.Heap

/-! ## Atoms -/

theorem Arg.hevalArg_rename
    {σ : Ren} {ρ₁ ρ₂ : ValEnv} {a : Arg .impure} (h : ∀ y, a = .fvar y → ρ₂ (σ y) = ρ₁ y)
    : ρ₂.evalArg (Arg.rename σ a) = ρ₁.evalArg a := by
  cases a with
  | erased => rfl
  | fvar y => exact h y rfl
  | type _ h => nomatch h

theorem hevalArgs_rename
    {σ : Ren} {ρ₁ ρ₂ : ValEnv} {as : Array (Arg .impure)}
    (h : ∀ y, Arg.fvar y ∈ as → ρ₂ (σ y) = ρ₁ y)
    : ρ₂.evalArgs (as.map (Arg.rename σ)) = ρ₁.evalArgs as := by
  rcases as with ⟨as⟩
  simp only [ValEnv.evalArgs, List.map_toArray, List.mem_toArray] at *
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : ρ₂.evalArg (Arg.rename σ a) = ρ₁.evalArg a :=
      Arg.hevalArg_rename fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.mapM_cons, ha, ih fun y hy => h y (by simp [hy])]

theorem Heap.LetValue.wp_rename
    {S : Sigs} {Δ : Env} {type : Expr} {t : Impure.Trace} {st : Heap.State}
    {K : Impure.Trace → Val → Heap.State → Prop} {σ : Ren}
    {ρ₁ ρ₂ : ValEnv} {v : LetValue .impure} (h : ∀ y, LetValue.fv v y → ρ₂ (σ y) = ρ₁ y)
    : LetValue.wp S Δ ρ₂ type (LetValue.rename σ v) t st K = LetValue.wp S Δ ρ₁ type v t st K := by
  have hargs
      : ∀ as : Array (Arg .impure),
        (∀ x, .fvar x ∈ as → LetValue.fv v x)
          → ρ₂.evalArgs (as.map (Arg.rename σ)) = ρ₁.evalArgs as := fun as has =>
    hevalArgs_rename fun x hx => h x (has x hx)
  cases v <;> simp only [LetValue.fv] at h hargs <;> simp only [LetValue.rename, LetValue.wp]
  case fvar f as => rw [h f (.inl rfl), hargs as fun _ => .inr]
  case ctor => rw [hargs _ fun _ => id]
  case fap => rw [hargs _ fun _ => id]
  case pap => rw [hargs _ fun _ => id]
  case reuse y _ _ as _ => rw [h y (.inl rfl), hargs as fun _ => .inr]
  all_goals first | rfl | rw [h _ rfl]

/-- Binding the parameters relates environments that were related outside of the parameters. -/
theorem hbindAll_setParams {σ : Ren}
    : ∀ {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {ρ₁ ρ₂ : ValEnv},
      ps₁.length = ps₂.length → vs.length = ps₂.length → (ps₂.map (·.fvarId)).Nodup
        → ∀ y,
          (y ∉ ps₁.map (·.fvarId) → ρ₂ (σ y) = ρ₁ y ∧ σ y ∉ ps₂.map (·.fvarId))
            → ρ₂.bindAll ps₂ vs (σ.setParams ps₁ ps₂ y) = ρ₁.bindAll ps₁ vs y
  | p₁ :: ps₁, p₂ :: ps₂, v :: vs, ρ₁, ρ₂, hlen, hvs, hnd, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hvs
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [ValEnv.bindAll_cons, Ren.setParams]
    refine hbindAll_setParams (σ := σ.set p₁.fvarId p₂.fvarId) hlen hvs hnd.2 y fun hy => ?_
    by_cases he : y = p₁.fvarId
    · subst he; refine ⟨by simp, ?_⟩; rw [Ren.set_same]; exact hnd.1
    · rw [Ren.set_ne _ _ he]
      have := h (by simp [he, hy])
      simp only [List.map_cons, List.mem_cons, not_or] at this
      rw [ValEnv.set_ne _ _ this.2.1, ValEnv.set_ne _ _ he, this.1]
      exact ⟨rfl, this.2.2⟩
  | [], [], vs, ρ₁, ρ₂, _, _, _, y, h => by
    simpa [Ren.setParams] using (h (by simp)).1
  | [], _ :: _, _, _, _, hlen, _, _, _, _
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by
    simp at hlen
  | _ :: _, _ :: _, [], _, _, _, hvs, _, _, _ => by simp at hvs

/-! ## Environments -/

/-- The environments of `c₁` and `c₂` agree on the free variables of `c₁` up to `σ`. -/
structure Heap.RenEnv (σ : Ren) (c₁ : Code .impure) (ρ₁ ρ₂ : ValEnv) (J₁ J₂ : JEnv) : Prop where
  val : ∀ y, Code.fv c₁ y → ρ₂ (σ y) = ρ₁ y
  jmp : ∀ y t vs st, Code.jfv c₁ y → J₁ y t vs st → J₂ (σ y) t vs st

theorem Heap.RenEnv.sub
    {σ : Ren} {c₁ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv}
    (h : Heap.RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → Code.jfv c₁ y)
    : Heap.RenEnv σ k₁ ρ₁ ρ₂ J₁ J₂ :=
  ⟨fun y hy => h.val y (hfv y hy), fun y t vs st hy => h.jmp y t vs st (hjfv y hy)⟩

theorem Heap.RenEnv.bindVal
    {σ : Ren} {c₁ c₂ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} {x₁ x₂ : FVarId}
    (h : Heap.RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hx₂ : x₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₁ y → y ≠ x₁ → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → y ≠ x₁ ∧ Code.jfv c₁ y)
    (r : Val)
    : Heap.RenEnv (σ.set x₁ x₂) k₁ (ρ₁.set x₁ r) (ρ₂.set x₂ r) J₁ J₂ := by
  refine ⟨fun y hy => ?_, fun y t vs st hy hJ => ?_⟩
  · by_cases he : y = x₁
    · subst he; simp
    · have hy' := hfv y hy he
      rw [Ren.set_ne _ _ he, ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ (hi.ne hx₂ (.inl hy')),
        h.val y hy']
  · obtain ⟨hne, hy'⟩ := hjfv y hy
    rw [Ren.set_ne _ _ hne]
    exact h.jmp y t vs st hy' hJ

theorem Heap.RenEnv.bindJp
    {σ : Ren} {c₁ c₂ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} {j₁ j₂ : FVarId}
    (h : Heap.RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hj₂ : j₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₁ y → y ≠ j₁ ∧ Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → y ≠ j₁ → Code.jfv c₁ y)
    (X : Impure.Trace → List Val → Heap.State → Prop)
    : Heap.RenEnv (σ.set j₁ j₂) k₁ ρ₁ ρ₂ (J₁.set j₁ X) (J₂.set j₂ X) := by
  refine ⟨fun y hy => ?_, fun y t vs st hy hJ => ?_⟩
  · obtain ⟨hne, hy'⟩ := hfv y hy
    rw [Ren.set_ne _ _ hne]
    exact h.val y hy'
  · by_cases he : y = j₁
    · simp_all [Ren.set_same, JEnv.set_same]
    · have hy' := hjfv y hy he
      rw [Ren.set_ne _ _ he, JEnv.set_ne _ _ (hi.ne hj₂ (.inr hy'))]
      rw [JEnv.set_ne _ _ he] at hJ
      exact h.jmp y t vs st hy' hJ

theorem Heap.RenEnv.params
    {σ : Ren} {c₁ c₂ b₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv}
    {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {j₁ j₂ : FVarId}
    (h : Heap.RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hlen : ps₁.length = ps₂.length)
    (hvs : vs.length = ps₂.length) (hb : (j₂ :: ps₂.map (·.fvarId)).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv b₁ y → y ∉ ps₁.map (·.fvarId) → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv b₁ y → y ≠ j₁ ∧ y ∉ ps₁.map (·.fvarId) ∧ Code.jfv c₁ y)
    (X : Impure.Trace → List Val → Heap.State → Prop)
    : Heap.RenEnv (σ.setParams ps₁ ps₂) b₁ (ρ₁.bindAll ps₁ vs) (ρ₂.bindAll ps₂ vs) (J₁.set j₁ X)
      (J₂.set j₂ X) := by
  have hn := hi.nodup.sublist hb
  rw [List.nodup_cons] at hn
  refine ⟨fun y hy => ?_, fun y t vs st hy hJ => ?_⟩
  · refine hbindAll_setParams hlen hvs hn.2 y fun hp => ⟨h.val y (hfv y hy hp), fun hm => ?_⟩
    exact hi.fresh y (.inl (hfv y hy hp)) (hb.subset (List.mem_cons_of_mem _ hm))
  · obtain ⟨hne, hp, hy'⟩ := hjfv y hy
    rw [Ren.setParams_of_not_mem σ hp,
      JEnv.set_ne _ _ (hi.ne (hb.subset List.mem_cons_self) (.inr hy'))]
    rw [JEnv.set_ne _ _ hne] at hJ
    exact h.jmp y t vs st hy' hJ

section Steps

variable {σ : Ren} {k₁ k₂ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv}

theorem Heap.RenEnv.let_
    {d₁ d₂ : LetDecl .impure}
    (hr : Heap.RenEnv σ (.let d₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.let d₁ k₁) (.let d₂ k₂))
    (r : Val)
    : Heap.RenEnv (σ.set d₁.fvarId d₂.fvarId) k₁ (ρ₁.set d₁.fvarId r) (ρ₂.set d₂.fvarId r) J₁ J₂ :=
  hr.bindVal hi List.mem_cons_self
    (fun _ hy hne => .inr ⟨hne, hy⟩)
    (fun y hy => ⟨by rintro rfl; exact hi.sep.1 hy, hy⟩)
    r

theorem Heap.RenEnv.letValues
    {ps₁ ps₂ : Array (Param .impure)} {f₁ f₂ : Name} {as₁ as₂ : Array (Arg .impure)} {p₁ p₂}
    (hr : Heap.RenEnv σ (.letValues ps₁ f₁ as₁ k₁ p₁) ρ₁ ρ₂ J₁ J₂)
    (hi : RenInv σ (.letValues ps₁ f₁ as₁ k₁ p₁) (.letValues ps₂ f₂ as₂ k₂ p₂))
    (hlen : ps₁.toList.length = ps₂.toList.length)
    {vs : List Val} (hvs : vs.length = ps₂.toList.length)
    : Heap.RenEnv (σ.setParams ps₁.toList ps₂.toList) k₁ (ρ₁.bindAll ps₁.toList vs)
      (ρ₂.bindAll ps₂.toList vs) J₁ J₂ := by
  have hn := hi.nodup
  simp only [Code.binders, List.nodup_append] at hn
  refine ⟨fun y hy => ?_, fun y t vs st hy hJ => ?_⟩
  · refine hbindAll_setParams hlen hvs hn.1 y fun hp =>
      ⟨hr.val y (.inr ⟨hp, hy⟩), fun hm =>
        hi.fresh y (.inl (.inr ⟨hp, hy⟩)) (List.mem_append_left _ hm)⟩
  · rw [Ren.setParams_of_not_mem σ (hi.sep.1 y hy)]
    exact hr.jmp y t vs st hy hJ

theorem Heap.RenEnv.jpCont
    {decl₁ decl₂ : FunDecl .impure}
    (hr : Heap.RenEnv σ (.jp decl₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    (X : Impure.Trace → List Val → Heap.State → Prop)
    : Heap.RenEnv (σ.set decl₁.fvarId decl₂.fvarId) k₁ ρ₁ ρ₂ (J₁.set decl₁.fvarId X)
      (J₂.set decl₂.fvarId X) :=
  hr.bindJp hi (by rw [Code.binders_jp]; exact List.mem_cons_self)
    (fun y hy =>
      ⟨by rintro rfl; exact ((Code.kindsSep_jp ..).1 hi.sep).2.1 hy, (Code.fv_jp ..).2 (.inr hy)⟩)
    (fun _ hy hne => (Code.jfv_jp ..).2 (.inr ⟨hne, hy⟩))
    X

theorem Heap.RenEnv.jpBody
    {decl₁ decl₂ : FunDecl .impure}
    (hr : Heap.RenEnv σ (.jp decl₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    (hlen : decl₁.params.toList.length = decl₂.params.toList.length)
    {vs : List Val} (hvs : vs.length = decl₂.params.toList.length)
    (X : Impure.Trace → List Val → Heap.State → Prop)
    : Heap.RenEnv (σ.setParams decl₁.params.toList decl₂.params.toList) decl₁.value
      (ρ₁.bindAll decl₁.params.toList vs) (ρ₂.bindAll decl₂.params.toList vs)
      (J₁.set decl₁.fvarId X) (J₂.set decl₂.fvarId X) := by
  have hs := (Code.kindsSep_jp decl₁ k₁).1 hi.sep
  refine hr.params hi hlen hvs ?_
    (fun y hy hp => (Code.fv_jp ..).2 (.inl ⟨hp, hy⟩))
    (fun y hy => ⟨(hs.1 y hy).1, (hs.1 y hy).2, (Code.jfv_jp ..).2 (.inl hy)⟩)
    X
  rw [Code.binders_jp]
  exact .cons_cons _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

theorem Heap.RenEnv.alt
    {cs₁ : Cases .impure} (hr : Heap.RenEnv σ (.cases cs₁) ρ₁ ρ₂ J₁ J₂)
    {a : Alt .impure} (ha : a ∈ cs₁.alts)
    : Heap.RenEnv σ a.getCode ρ₁ ρ₂ J₁ J₂ :=
  hr.sub
    (fun _ hy => (Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩))
    (fun _ hy => (Code.jfv_cases _ _).2 ⟨a, ha, hy⟩)

end Steps

/-! ## Soundness -/

theorem Heap.Code.Wp.of_renames
    {S : Sigs} {Δ : Env} {rl? : Option ResultLayout} {Q : Heap.Post}
    (c₁ c₂ : Code .impure) (σ : Ren)
    {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv} {t : Impure.Trace} {st : Heap.State}
    (h : Code.Renames σ c₁ c₂) (hi : RenInv σ c₁ c₂) (hr : Heap.RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂)
    (hw : Code.Wp S Δ rl? J₁ ρ₁ t Q c₁ st)
    : Code.Wp S Δ rl? J₂ ρ₂ t Q c₂ st := by
  induction h using Code.Renames.induction generalizing J₁ J₂ ρ₁ ρ₂ t st with
  | let_ σ d₁ k₁ d₂ k₂ _ _ ht hv _ ih =>
    let .let K hK hty hk := hw
    exact .let K (by rw [hv, ht, Heap.LetValue.wp_rename fun y hy => hr.val y (.inl hy)]; exact hK)
      (ht ▸ hty) fun t' r st' h => ih hi.let_ (hr.let_ hi r) (hk t' r st' h)
  | letValues σ ps₁ f as k₁ _ ps₂ k₂ _ _ hps _ ih =>
    have hlen := hps.length_eq
    let .letValues K hargs hvc hk := hw
    refine .letValues (fun t' rvs st' => rvs.length = ps₂.toList.length ∧ K t' rvs st')
      ((hevalArgs_rename fun y hy => hr.val y (.inl hy)).trans hargs) ?_
      fun t' vs st' ⟨hvs, hK⟩ =>
        ih (hi.letValues hlen) (hr.letValues hi hlen hvs) (hk t' vs st' hK)
    unfold Heap.ValuesCall at hvc ⊢
    cases hrl : S.resultLayout f with
    | none => simp [hrl] at hvc
    | some rl =>
      simp only [hrl, Option.Holds] at hvc ⊢
      refine Heap.Call.mono (.refl _) (fun t' rv st' hr' => ?_) hvc
      cases hu : rv.UnpackMulti with
      | none => simp [hu] at hr'
      | some p =>
        cases rv with
        | single _ => simp [RetVal.UnpackMulti] at hr'
        | multi rvs =>
          simp only [hu] at hr' ⊢
          exact ⟨hr'.1, by rw [hr'.2.1, hlen], Val.HasTys.of_types_eq hps.types_eq.symm hr'.2.2.1,
            by rw [hr'.2.1, hlen], hr'.2.2.2⟩
  | jp σ decl₁ k₁ decl₂ k₂ _ _ _ hps _ _ ihb ihk =>
    have hlen := hps.length_eq
    rw [Code.Wp.jp_iff'] at hw ⊢
    intro X hX
    refine ihk hi.jpCont (hr.jpCont hi X)
      (hw X fun t' vs st' hvs hty hb₁ =>
        hX t' vs st' (by rw [hvs]; simpa using hlen) (Val.HasTys.of_types_eq hps.types_eq.symm hty)
          ?_)
    exact ihb (hi.jpBody hlen) (hr.jpBody hi hlen (by rw [← hlen]; simpa using hvs) X) hb₁
  | cases σ cs₁ cs₂ _ _ _ hd halts ih =>
    rw [Code.Wp.cases_iff] at hw ⊢
    obtain ⟨dv, tag, k, hdv, htag, hsel, hk⟩ := hw
    obtain ⟨-, k₂, hsel₂, hkk⟩ := halts.selectAlt hsel
    obtain ⟨a, ha, rfl⟩ := selectAlt_mem hsel
    obtain ⟨b, hb, rfl⟩ := selectAlt_mem hsel₂
    have ha' : a ∈ cs₁.alts := by simpa using ha
    refine ⟨
      dv,
      tag,
      b.getCode,
      ?_,
      htag,
      hsel₂,
      ih a ha' _ hkk (hi.alt ha' (by simpa using hb)) (hr.alt ha') hk
    ⟩
    rw [hd, hr.val _ ((Code.fv_cases _ _).2 (.inl rfl))]
    exact hdv
  | jmp σ j as =>
    let .jmp has hj := hw
    exact .jmp ((hevalArgs_rename fun y hy => hr.val y hy).trans has) (hr.jmp j _ _ _ rfl hj)
  | ret σ x =>
    let .ret hx hq := hw; exact .ret ((hr.val x rfl).trans hx) hq
  | returnValues σ as _ _ =>
    let .returnValues hrl hargs hlen hpack hq := hw
    exact .returnValues hrl ((hevalArgs_rename fun y hy => hr.val y hy).trans hargs) hlen hpack hq
  | unreach =>
    nomatch hw
  | oset _ _ _ _ _ _ _ _ _ _ ih
  | uset _ _ _ _ _ _ _ _ _ _ ih
  | sset _ _ _ _ _ _ _ _ _ _ _ _ ih
  | setTag _ _ _ _ _ _ _ _ _ ih
  | inc _ _ _ _ _ _ _ _ _ _ _ ih
  | dec _ _ _ _ _ _ _ _ _ _ _ _ ih
  | del _ _ _ _ _ _ _ _ ih =>
    have ih' := fun {t : Impure.Trace} {st : Heap.State} =>
      ih (t := t) (st := st)
        (hi.sub (.refl _) (fun y hy => by simp [Code.fv, hy]) (fun y hy => by exact hy) hi.sep)
        (hr.sub (fun y hy => by simp [Code.fv, hy]) (fun y hy => by exact hy))
    cases hw <;> first
      | exact .delPtr ((hr.val _ (.inl rfl)).trans ‹_›) ‹_› (ih' ‹_›)
      | exact .delBox ((hr.val _ (.inl rfl)).trans ‹_›) (ih' ‹_›)
      | exact .dec _ ((hr.val _ (.inl rfl)).trans ‹_›) ‹_› fun _ h => ih' (‹∀ _, _ → _› _ h)
      | constructor <;> first
          | (rw [hr.val _ (.inl rfl)]; assumption)
          | (rw [hr.val _ (.inr (.inl rfl))]; assumption)
          | (rw [Arg.hevalArg_rename fun z hz => hr.val z (.inr (.inl hz))]; assumption)
          | assumption
          | exact ih' ‹_›

/-- A renaming of a closed declaration refines it at the Heap level. -/
theorem Heap.Decl.wp_of_renames
    {S : Sigs} {Δ : Env} {d₁ d₂ : Decl .impure} {args : List Val} {t : Impure.Trace}
    {st : Heap.State} {Q : Heap.Post}
    (h : Decl.Renames d₁ d₂) (hc : Decl.Closed d₁) (hs : Decl.KindsSep d₁)
    : Decl.wp S Δ d₁ args t st Q → Decl.wp S Δ d₂ args t st Q := by
  have hn : d₂.name = d₁.name := by have := congrArg (·.name) h.eq; simpa using this
  unfold Decl.wp
  rintro ⟨hty, hw⟩
  refine ⟨Val.HasTys.of_types_eq h.params.types_eq.symm hty, ?_⟩
  revert hw
  rcases hv₁ : d₁.value with c₁ | e
  · obtain ⟨c₂, hv₂, hr⟩ := h.code hv₁
    simp only [hv₂, hn]
    simp only [Decl.Closed, Decl.KindsSep, hv₁] at hc hs
    have hu := h.fresh
    simp only [Decl.UniqueBinders, hv₂, List.nodup_append] at hu
    have hlen' := h.params.length_eq
    intro hw
    refine Heap.Code.Wp.of_renames c₁ c₂ _ hr
      ⟨hu.2.1, fun y hy hm => ?_, fun y z hy hz he => ?_, hs⟩
      ⟨fun y hy => ?_, fun y t vs st hy => absurd hy (hc.2 y)⟩ hw
    · rcases hy with hy | hy
      · exact hu.2.2 _ (Ren.setParams_mem id hlen' (hc.1 y hy)) _ hm rfl
      · exact hc.2 y hy
    · exact Ren.setParams_inj id hlen' hu.1 (hc.1 y hy) (hc.1 z hz) he
    · exact hbindAll_setParams hlen' (by rw [← hlen']; simpa using hty.length_eq) hu.1 y fun hp =>
        absurd (hc.1 y hy) hp
  · simp only [h.extern hv₁, hn]
    exact id

end Lean.Compiler.LCNF.InternalizeSpec
