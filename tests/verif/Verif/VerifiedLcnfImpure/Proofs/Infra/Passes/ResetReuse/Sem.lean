module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic

/-!
The outputs of `insertResetReuse` (`Rel`) refine their inputs in the Impure-level semantics, if the
inputs have no tokens.

Entering the alternative for `info` of `cases x` claims that `x` has the shape of `info`, and its
tag is `info.cidx`. So a `reset` of `x` there resets a constructor object with `info.size` object
fields, and the token holds an object of the shape of `info`, which a `reuse` of a constructor with
the same layout accepts.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem
open Sem.Impure

/-! ## Values -/

def ShapeTag (v : Val) (info : CtorInfo) : Prop := v.HasShape info ∧ v.tag? = some info.cidx

theorem Impure.Val.setScalar?_shapeTag
    {v v' y : Val} {n off : Nat} {t : ScalarTy} (h : v.setScalar? n off t y = some v')
    {info : CtorInfo} (hs : ShapeTag v info)
    : ShapeTag v' info := by
  unfold Val.setScalar? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨-, hb, ht⟩ := hc
      cases h
      obtain ⟨⟨h₁, h₂, h₃, hwf⟩, htag⟩ := hs
      exact ⟨⟨h₁, h₂, h₃, hwf.write (ht ▸ hb)⟩, htag⟩
    · cases h
  · cases h

theorem Impure.Val.setUSize?_shapeTag
    {v v' y : Val} {i : Nat} (h : v.setUSize? i y = some v')
    {info : CtorInfo} (hs : ShapeTag v info)
    : ShapeTag v' info := by
  unfold Val.setUSize? at h
  split at h
  · split at h
    · cases h
      simp only [ShapeTag, Val.HasShape, Val.tag?, List.length_set] at hs ⊢
      exact hs
    · cases h
  · cases h

theorem resetClaim
    {v : Val} {info info₀ : CtorInfo}
    (h : v.HasShape info) (h₀ : v.HasShape info₀) (hr : info₀.isRef)
    : ∃ c,
      v = .ctor c ∧ ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0)
        ∧ info.size = c.objs.length := by
  simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq] at hr
  cases v <;> simp only [Val.HasShape] at h h₀
  case scalar => omega
  case ctor c =>
    refine ⟨c, rfl, fun ⟨h₁, h₂, h₃⟩ => ?_, h.1.symm⟩
    simp only [h₁, h₂, h₃, List.length_nil] at h₀
    omega

/-! ## Refinement -/

theorem rval_set
    {R : Resettable} {ρ' : ValEnv} {x : FVarId} {xv xv' : Val}
    (hR : ∀ z i, R z i → ∃ v, ρ' z = some v ∧ ShapeTag v i) (hx : ρ' x = some xv)
    (hs : ∀ i, ShapeTag xv i → ShapeTag xv' i)
    : ∀ z i, R z i → ∃ v, ρ'.set x xv' z = some v ∧ ShapeTag v i := by
  intro z i hz
  obtain ⟨v, hv, hsv⟩ := hR z i hz
  by_cases he : z = x
  · subst he
    rw [hx] at hv
    cases hv
    exact ⟨xv', ValEnv.set_same .., hs i hsv⟩
  · rw [ValEnv.set_ne _ _ he]; exact ⟨v, hv, hsv⟩

theorem wval_set
    {W : Tokens} {ρ' : ValEnv} {x : FVarId} {v : Val}
    (hW : ∀ w i, W w i → ∃ c, ρ' w = some (.token c) ∧ ShapeTag (.ctor c) i)
    (hx : ∀ w i, W w i → w ≠ x)
    : ∀ w i, W w i → ∃ c, ρ'.set x v w = some (.token c) ∧ ShapeTag (.ctor c) i := fun w i hw => by
  rw [ValEnv.set_ne _ _ (hx w i hw)]; exact hW w i hw

theorem ScalarArea.eq_empty_zero {m : ScalarArea} (hs : m.size = 0) (hwf : m.WF)
    : m = ScalarArea.empty 0 := by
  ext o
  · exact hs
  · simp only [ScalarArea.empty]
    cases he : m.entries o with
    | none => rfl
    | some sv =>
      have h1 := hwf.1 o sv he
      have h2 := sv.1.bytes_pos
      omega

theorem ValEnv.evalArgs_fvars_eq {ρ : ValEnv}
    : ∀ {acc : List FVarId} {vs : List Val},
      acc.length = vs.length →
      (∀ (j : Nat) (hj : j < acc.length), ρ acc[j] = vs[j]?) →
      ρ.evalArgs (acc.map Arg.fvar).toArray = some vs := by
  intro acc
  induction acc with
  | nil =>
    intro vs hlen _
    cases vs with
    | nil => simp [ValEnv.evalArgs]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro vs hlen hget
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have ha : ρ a = some v := by
        have h0 := hget 0 (Nat.zero_lt_succ _)
        simpa using h0
      have hrest : ρ.evalArgs (as.map Arg.fvar).toArray = some vs :=
        ih (by simpa using hlen) fun j hj => by
          have hj' := hget (j + 1) (Nat.succ_lt_succ hj)
          simpa using hj'
      simp only [List.map_cons, ValEnv.evalArgs, List.mapM_cons,
        ValEnv.evalArg, ha]
      simp only [ValEnv.evalArgs] at hrest
      simp [hrest]

theorem IsReconstructGo.wp_eval
    {sig : Sigs} {Δ : Env} {J : JEnv} {t : Impure.Trace} {Q : Impure.Post}
    {x : FVarId} {info : CtorInfo} {c : Ctor}
    (hv_len : c.objs.length = info.size) (hv_u : info.usize = 0) (hv_s : info.ssize = 0)
    (hc_tag : c.tag = info.cidx) (hc_u : c.usizes = []) (hc_s : c.scalars = .empty 0)
    : ∀ {n : Nat} {acc : List FVarId} {k : Code .impure} {ρ : ValEnv},
      acc.length + n = info.size →
      IsReconstructGo x info n acc k →
      (acc ++ Code.binders k).Nodup →
      x ∉ Code.binders k →
      ρ x = some (.ctor c) →
      (∀ (j : Nat) (hj : j < acc.length), ρ acc[j] = c.objs[j]?) →
      Code.Wp sig Δ J ρ t Q k →
      Q t (.ctor c)
  | 0, acc, .let d (.return r), ρ, hlen, ⟨hv, hr⟩, _, _, _, hget, hwp => by
    subst hr
    simp only [impureWp_unfold, hv, LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
    obtain ⟨vs, hvs, rval, hmk, _, hret⟩ := hwp
    have hev : ρ.evalArgs (acc.map Arg.fvar).toArray = some c.objs :=
      ValEnv.evalArgs_fvars_eq (by omega) hget
    rw [hev] at hvs
    cases hvs
    simp only [Val.mkCtor] at hmk
    split at hmk
    · cases hmk
      have hc_eq :
          Ctor.mk info.cidx c.objs (List.replicate info.usize none) (.empty info.ssize) = c := by
        cases c
        simp only [hv_u, hv_s, List.replicate_zero]
        simp only [Ctor.mk.injEq] at hc_tag hc_u hc_s ⊢
        exact ⟨hc_tag.symm, trivial, hc_u.symm, hc_s.symm⟩
      rw [hc_eq] at hret
      simpa [ValEnv.set_same] using hret
    · cases hmk
  | n + 1, acc, .let d next, ρ, hlen, ⟨hv, hgo⟩, hnd, hnx, hρx, hget, hwp => by
    simp only [Code.binders, List.mem_cons, not_or] at hnx
    simp only [impureWp_unfold, hv, LetValue.wp, Option.Holds_bind, Option.Holds_pure, hρx,
      Val.getObj?] at hwp
    obtain ⟨_, hxv, fv, hfv, _, hk⟩ := hwp
    cases hxv
    have hnd' : ((acc ++ [d.fvarId]) ++ Code.binders next).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, Code.binders] using hnd
    have hnotmem : d.fvarId ∉ acc := by
      have h1 := (List.nodup_append.1 hnd).2.2
      exact fun hm => h1 d.fvarId hm d.fvarId (by simp [Code.binders]) rfl
    refine IsReconstructGo.wp_eval hv_len hv_u hv_s hc_tag hc_u hc_s
      (acc := acc ++ [d.fvarId]) (by simp; omega) hgo hnd' hnx.2
      (by rw [ValEnv.set_ne _ _ hnx.1]; exact hρx) ?_ hk
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < acc.length
    · rw [List.getElem_append_left hlt]
      have hne : acc[j] ≠ d.fvarId := fun he => hnotmem (he ▸ List.getElem_mem hlt)
      rw [ValEnv.set_ne _ _ hne]
      exact hget j hlt
    · have hjeq : j = acc.length := by omega
      subst hjeq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, ValEnv.set_same]
      exact hfv.symm
  | 0, _, .let _ (.let ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.jp ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.cases ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.sset ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.uset ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.oset ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.setTag ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.inc ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.dec ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.del ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.letValues ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.returnValues ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.jmp ..), _, _, h, _, _, _, _, _
  | 0, _, .let _ (.unreach ..), _, _, h, _, _, _, _, _
  | 0, _, .letValues .., _, _, h, _, _, _, _, _ | 0, _, .returnValues .., _, _, h, _, _, _, _, _
  | 0, _, .jp .., _, _, h, _, _, _, _, _ | 0, _, .cases .., _, _, h, _, _, _, _, _
  | 0, _, .sset .., _, _, h, _, _, _, _, _ | 0, _, .uset .., _, _, h, _, _, _, _, _
  | 0, _, .oset .., _, _, h, _, _, _, _, _ | 0, _, .setTag .., _, _, h, _, _, _, _, _
  | 0, _, .inc .., _, _, h, _, _, _, _, _ | 0, _, .dec .., _, _, h, _, _, _, _, _
  | 0, _, .del .., _, _, h, _, _, _, _, _ | 0, _, .jmp .., _, _, h, _, _, _, _, _
  | 0, _, .return .., _, _, h, _, _, _, _, _ | 0, _, .unreach .., _, _, h, _, _, _, _, _
  | _ + 1, _, .letValues .., _, _, h, _, _, _, _, _ | _ + 1, _, .returnValues .., _, _, h, _, _, _, _, _
  | _ + 1, _, .jp .., _, _, h, _, _, _, _, _ | _ + 1, _, .cases .., _, _, h, _, _, _, _, _
  | _ + 1, _, .sset .., _, _, h, _, _, _, _, _ | _ + 1, _, .uset .., _, _, h, _, _, _, _, _
  | _ + 1, _, .oset .., _, _, h, _, _, _, _, _ | _ + 1, _, .setTag .., _, _, h, _, _, _, _, _
  | _ + 1, _, .inc .., _, _, h, _, _, _, _, _ | _ + 1, _, .dec .., _, _, h, _, _, _, _, _
  | _ + 1, _, .del .., _, _, h, _, _, _, _, _ | _ + 1, _, .jmp .., _, _, h, _, _, _, _, _
  | _ + 1, _, .return .., _, _, h, _, _, _, _, _ | _ + 1, _, .unreach .., _, _, h, _, _, _, _, _ =>
    h.elim

/-- The invariant relating the environments of `c₁` and of its transformation `c₂`. -/
structure RRInv (R : Resettable) (W : Tokens) (c₁ c₂ : Code .impure) (ρ ρ' : ValEnv) : Prop where
  rval : ∀ x i, R x i → ∃ v, ρ' x = some v ∧ ShapeTag v i
  wval : ∀ w i, W w i → ∃ c, ρ' w = some (.token c) ∧ ShapeTag (.ctor c) i
  agree : ∀ y, Code.fv c₁ y → ρ' y = ρ y
  inv : RefineInv c₁ c₂
  inv₁ : RefineInv c₁ c₁
  rfresh : ∀ x i, R x i → x ∉ Code.binders c₂
  rfresh₁ : ∀ x i, R x i → x ∉ Code.binders c₁
  wfresh : ∀ w i, W w i → w ∉ Code.binders c₂
  pre : Code.LetValuesNoMemory c₁

/-- `c₂` refines `c₁` in related environments. -/
def RefinesRR
    (sig : Sigs) (Δ : Env) (Q : Impure.Post) (R : Resettable) (W : Tokens) (c₁ c₂ : Code .impure)
    : Prop :=
  ∀ (J J' : JEnv) (ρ ρ' : ValEnv) (t : Impure.Trace),
    J.Le J' → RRInv R W c₁ c₂ ρ ρ' → Code.Wp sig Δ J ρ t Q c₁ → Code.Wp sig Δ J' ρ' t Q c₂

mutual

theorem Code.RRCore.refines {sig Δ Q} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    : Code.RR R W c₁ c₂ → RefinesRR sig Δ Q R W c₁ c₂
  | @Code.RRCore.reset _ _ _ _ c₂ w n x info hx hr₀ h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hn := hi.inv.1
    have hi2 := hi.inv.2
    simp only [Code.binders, List.nodup_cons, List.mem_cons, not_or] at hn hi2
    have hrf : ∀ y i, R y i → y ≠ w ∧ y ∉ Code.binders c₂ := fun y i hy => by
      simpa [Code.binders] using hi.rfresh y i hy
    have hwf : ∀ y i, W y i → y ≠ w ∧ y ∉ Code.binders c₂ := fun y i hy => by
      simpa [Code.binders] using hi.wfresh y i hy
    obtain ⟨v, hv, hsv⟩ := hi.rval x info hx
    obtain ⟨c, rfl, hne, hsz⟩ := resetClaim hsv.1 hsv.1 hr₀
    simp only [impureWp_unfold, LetValue.wp_reset, hv]
    refine ⟨c, rfl, ⟨hne, hsz⟩, trivial, ?_⟩
    refine h.refines J J' ρ _ _ hJ
      ⟨
        fun y i hy => ?_,
        ?_,
        fun y hy => ?_,
        ⟨hn.2, fun y hy => (hi2 y hy).2⟩,
        hi.inv₁,
        fun y i hy => (hrf y i hy).2,
        hi.rfresh₁,
        ?_,
        hi.pre
      ⟩
      hwp
    · rw [ValEnv.set_ne _ _ (hrf y i hy).1]; exact hi.rval y i hy
    · rintro y i (⟨rfl, rfl⟩ | hy)
      · exact ⟨c, ValEnv.set_same .., hsv⟩
      · exact wval_set hi.wval (fun y i hy => (hwf y i hy).1) y i hy
    · rw [ValEnv.set_ne _ _ (hi2 y hy).1]; exact hi.agree y hy
    · rintro y i (⟨rfl, -⟩ | hy)
      · exact hn.1
      · exact (hwf y i hy).2
  | .let decl h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ y, LetValue.fv decl.value y ∨ (y ≠ decl.fvarId ∧ Code.fv _ y) → ρ' y = ρ y :=
      hi.agree
    have hpre : LetValue.NoMemory decl.value ∧ Code.LetValuesNoMemory _ := hi.pre
    have hn := hi.inv.1
    have hn₁ := hi.inv₁.1
    simp only [Code.binders, List.nodup_cons] at hn hn₁
    have hrf : ∀ y i, R y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.rfresh y i hy
    have hrf₁ : ∀ y i, R y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.rfresh₁ y i hy
    have hwf : ∀ y i, W y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.wfresh y i hy
    simp only [impureWp_unfold] at hwp ⊢
    rw [LetValue.wp_congr_env fun y hy => hfv y (.inl hy)]
    refine LetValue.wp_mono (.refl _) (fun _ r ⟨hty, hr⟩ => ⟨hty, ?_⟩) hwp
    refine h.refines J J' _ _ _ hJ
      ⟨
        fun y i hy => ?_,
        wval_set hi.wval fun y i hy => (hwf y i hy).1,
        ValEnv.agree_set r fun y hne hy => hfv y (.inr ⟨hne, hy⟩),
        ?_,
        ?_,
        fun y i hy => (hrf y i hy).2,
        fun y i hy => (hrf₁ y i hy).2,
        fun y i hy => (hwf y i hy).2,
        hpre.2
      ⟩
      hr
    · rw [ValEnv.set_ne _ _ (hrf y i hy).1]; exact hi.rval y i hy
    · refine hi.inv.sub (List.sublist_cons_self _ _) fun y hy => ?_
      by_cases he : y = decl.fvarId
      · exact .inr (he ▸ hn.1)
      · exact .inl (.inr ⟨he, hy⟩)
    · refine hi.inv₁.sub (List.sublist_cons_self _ _) fun y hy => ?_
      by_cases he : y = decl.fvarId
      · exact .inr (he ▸ hn₁.1)
      · exact .inl (.inr ⟨he, hy⟩)
  | .reuse decl w info i ys hw hv hl h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ y, LetValue.fv decl.value y ∨ (y ≠ decl.fvarId ∧ Code.fv _ y) → ρ' y = ρ y :=
      hi.agree
    have hpre : LetValue.NoMemory decl.value ∧ Code.LetValuesNoMemory _ := hi.pre
    have hn := hi.inv.1
    have hn₁ := hi.inv₁.1
    simp only [Code.binders, List.nodup_cons] at hn hn₁
    have hrf : ∀ y i, R y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.rfresh y i hy
    have hrf₁ : ∀ y i, R y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.rfresh₁ y i hy
    have hwf : ∀ y i, W y i → y ≠ decl.fvarId ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders] using hi.wfresh y i hy
    obtain ⟨tc, htc, hst⟩ := hi.wval w info hw
    have hargs : ρ'.evalArgs ys = ρ.evalArgs ys :=
      ValEnv.evalArgs_congr fun y hy => hfv y (.inl (by rw [hv]; exact hy))
    simp only [impureWp_unfold, hv, LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
    simp only [impureWp_unfold, LetValue.wp_reuse]
    obtain ⟨vs, hvs, r, hr, hty, hk⟩ := hwp
    refine ⟨tc, vs, r, htc, hargs ▸ hvs, hr, ⟨?_, fun hu' => ?_⟩, hty, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hl
      have hs1 := hst.1
      simp only [Val.HasShape] at hs1 ⊢
      exact ⟨by omega, by omega, by omega, hs1.2.2.2⟩
    · have h₂ := hst.2
      simp only [Val.tag?, Option.some.injEq] at h₂
      simp only [bne_eq_false_iff_eq] at hu'
      rw [h₂, hu']
    refine h.refines J J' _ _ _ hJ
      ⟨
        fun y i hy => ?_,
        wval_set hi.wval fun y i hy => (hwf y i hy).1,
        ValEnv.agree_set r fun y hne hy => hfv y (.inr ⟨hne, hy⟩),
        ?_,
        ?_,
        fun y i hy => (hrf y i hy).2,
        fun y i hy => (hrf₁ y i hy).2,
        fun y i hy => (hwf y i hy).2,
        hpre.2
      ⟩
      hk
    · rw [ValEnv.set_ne _ _ (hrf y i hy).1]; exact hi.rval y i hy
    · refine hi.inv.sub (List.sublist_cons_self _ _) fun y hy => ?_
      by_cases he : y = decl.fvarId
      · exact .inr (he ▸ hn.1)
      · exact .inl (.inr ⟨he, hy⟩)
    · refine hi.inv₁.sub (List.sublist_cons_self _ _) fun y hy => ?_
      by_cases he : y = decl.fvarId
      · exact .inr (he ▸ hn₁.1)
      · exact .inl (.inr ⟨he, hy⟩)
  | .reconstruct x info _ hx hr => by
    intro J J' ρ ρ' t _ hi hwp
    obtain ⟨v, hv, hsv⟩ := hi.rval x info hx
    obtain ⟨c, rfl, -, hsz⟩ := resetClaim hsv.1 hsv.1 hr.isRef
    obtain ⟨⟨hlen, hu, hs, hwf⟩, htag⟩ := hsv
    simp only [Val.tag?, Option.some.injEq] at htag
    have hρx : ρ x = some (.ctor c) := (hi.agree x hr.fv_discr).symm.trans hv
    have hu0 : c.usizes = [] := List.eq_nil_of_length_eq_zero (hu.trans hr.2.1)
    have hs0 : c.scalars = .empty 0 := ScalarArea.eq_empty_zero (hs.trans hr.2.2.1) hwf
    have hq : Q t (.ctor c) :=
      IsReconstructGo.wp_eval hlen hr.2.1 hr.2.2.1 htag hu0 hs0
        (by simp) hr.2.2.2 (by simpa using hi.inv₁.1) (hi.rfresh₁ x info hx) hρx (by simp) hwp
    exact .ret hv hq
  | .jp j n ps₁ ps₂ ty hps hb hk => by
    intro J J' ρ ρ' t hJ hi hwp
    rw [Code.Wp.jp_iff_entry] at hwp ⊢
    have hids := hps.fvarIds
    have hn := hi.inv.1
    have hn₁ := hi.inv₁.1
    simp only [Code.binders, List.nodup_cons, List.nodup_append, hids] at hn hn₁
    have hfv : ∀ y, (y ∉ ps₁.toList.map (·.fvarId) ∧ Code.fv _ y) ∨ Code.fv _ y → ρ' y = ρ y :=
      hi.agree
    have hpre : Code.LetValuesNoMemory _ ∧ Code.LetValuesNoMemory _ := hi.pre.2
    have hrf
        : ∀ y i,
          R y i
            → y ≠ j ∧ y ∉ ps₁.toList.map (·.fvarId) ∧ y ∉ Code.binders _
              ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, hids, not_or] using hi.rfresh y i hy
    have hrf₁
        : ∀ y i,
          R y i
            → y ≠ j ∧ y ∉ ps₁.toList.map (·.fvarId) ∧ y ∉ Code.binders _
              ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, not_or] using hi.rfresh₁ y i hy
    have hwf
        : ∀ y i,
          W y i
            → y ≠ j ∧ y ∉ ps₁.toList.map (·.fvarId) ∧ y ∉ Code.binders _
              ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, hids, not_or] using hi.wfresh y i hy
    refine hk.refines _ _ ρ ρ' _ (hJ.set j ?_)
      ⟨
        hi.rval,
        hi.wval,
        fun y hy => hfv y (.inr hy),
        ?_,
        ?_,
        fun y i hy => (hrf y i hy).2.2.2,
        fun y i hy => (hrf₁ y i hy).2.2.2,
        fun y i hy => (hwf y i hy).2.2.2,
        hpre.2
      ⟩
      hwp
    · intro _ vs hL
      refine Code.WpJp.lfp
        (fun _ ws hlen hty hws =>
          .intro _
            (fun _ _ => id)
            (Params.BorrowEq.size_eq hps ▸ hlen) (Params.BorrowEq.hasTys hps hty) ?_)
        hL
      rw [Params.BorrowEq.bindAll hps]
      refine hb.refines _ _ _ _ _ (hJ.set j fun _ _ => id)
        ⟨
          fun y i hy => ?_,
          fun y i hy => ?_,
          fun y hy => ValEnv.bindAll_agree (by simpa using hlen) fun hm => hfv y (.inl ⟨hm, hy⟩),
          ?_,
          ?_,
          fun y i hy => (hrf y i hy).2.2.1,
          fun y i hy => (hrf₁ y i hy).2.2.1,
          fun y i hy => (hwf y i hy).2.2.1,
          hpre.1
        ⟩
        hws
      · rw [ValEnv.bindAll_apply_of_not_mem (hrf y i hy).2.1]; exact hi.rval y i hy
      · rw [ValEnv.bindAll_apply_of_not_mem (hwf y i hy).2.1]; exact hi.wval y i hy
      · refine hi.inv.sub
          (by
            simp only [Code.binders]
            exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
          fun y hy => ?_
        by_cases hm : y ∈ ps₁.toList.map (·.fvarId)
        · exact .inr fun hb' => hn.1.2.2 y (List.mem_cons_of_mem _ hm) y hb' rfl
        · exact .inl (.inl ⟨hm, hy⟩)
      · refine hi.inv₁.sub
          (by
            simp only [Code.binders]
            exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
          fun y hy => ?_
        by_cases hm : y ∈ ps₁.toList.map (·.fvarId)
        · exact .inr fun hb' => hn₁.1.2.2 y (List.mem_cons_of_mem _ hm) y hb' rfl
        · exact .inl (.inl ⟨hm, hy⟩)
    · exact hi.inv.sub (by simp only [Code.binders]; exact List.sublist_append_right _ _)
        fun y hy => .inl (.inr hy)
    · exact hi.inv₁.sub (by simp only [Code.binders]; exact List.sublist_append_right _ _)
        fun y hy => .inl (.inr hy)
  | @Code.RRCore.cases _ _ _ tn rt discr alts₁ alts₂ halts => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ y, y = discr ∨ Alts.fv _ y → ρ' y = ρ y := hi.agree
    refine Code.Wp.cases_of_altsRel_shape (c := ⟨tn, rt, discr, ⟨alts₁⟩⟩)
      (c' := ⟨tn, rt, discr, ⟨alts₂⟩⟩) rfl (hfv discr (.inl rfl))
      (halts.refines (sig := sig) (Δ := Δ) (Q := Q))
      (fun o a ha b hb hab hsh hk => ?_)
      hwp
    have hsub := Code.binders_sublist_of_mem (c := ⟨tn, rt, discr, ⟨alts₂⟩⟩) (by simpa using hb)
    have hsub₁ := Code.binders_sublist_of_mem (c := ⟨tn, rt, discr, ⟨alts₁⟩⟩) (by simpa using ha)
    have hfa : ∀ y, Code.fv a.getCode y → Code.fv (.cases ⟨tn, rt, discr, ⟨alts₁⟩⟩) y := fun y hy =>
      (Code.fv_cases _ _).2 (.inr ⟨a, by simpa using ha, hy⟩)
    refine hab J J' ρ ρ' t hJ
      ⟨
        ?_,
        hi.wval,
        fun y hy => hi.agree y (hfa y hy),
        hi.inv.sub hsub fun y hy => .inl (hfa y hy),
        hi.inv₁.sub hsub₁ fun y hy => .inl (hfa y hy),
        fun x i hx hm => ?_,
        fun x i hx hm => ?_,
        fun w i hw hm => hi.wfresh w i hw (hsub.subset hm),
        Alts.letValuesNoMemory_of_mem hi.pre.2 ha
      ⟩
      hk
    · rcases o with _ | info
      · exact hi.rval
      · rintro x i (⟨rfl, rfl⟩ | hx)
        · obtain ⟨dv, hdv, hs, ht⟩ := hsh _ rfl
          exact ⟨dv, (hfv x (.inl rfl)).trans hdv, hs, ht⟩
        · exact hi.rval x i hx
    · rcases o with _ | info
      · exact hi.rfresh x i hx (hsub.subset hm)
      · rcases hx with ⟨rfl, -⟩ | hx
        · exact hi.inv.2 x ((Code.fv_cases _ _).2 (.inl rfl)) (hsub.subset hm)
        · exact hi.rfresh x i hx (hsub.subset hm)
    · rcases o with _ | info
      · exact hi.rfresh₁ x i hx (hsub₁.subset hm)
      · rcases hx with ⟨rfl, -⟩ | hx
        · exact hi.inv₁.2 x ((Code.fv_cases _ _).2 (.inl rfl)) (hsub₁.subset hm)
        · exact hi.rfresh₁ x i hx (hsub₁.subset hm)
  | .sset x i off y ty h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ z, z = x ∨ z = y ∨ Code.fv _ z → ρ' z = ρ z := hi.agree
    cases hwp with
    | sset hx hy ht hs hk =>
      have hx' := (hfv x (.inl rfl)).trans hx
      refine .sset hx' ((hfv y (.inr (.inl rfl))).trans hy) ht hs
        (h.refines J J' _ _ _ hJ
          ⟨
            rval_set hi.rval hx' fun _ => Impure.Val.setScalar?_shapeTag hs,
            wval_set hi.wval fun z i hz he => by
              obtain ⟨c, hc, -⟩ := hi.wval z i hz
              rw [he, hx'] at hc
              cases hc
              simp [Val.setScalar?] at hs,
            ValEnv.agree_set _ fun z _ hz => hfv z (.inr (.inr hz)),
            hi.inv.sub (List.Sublist.refl _) fun z hz => .inl (.inr (.inr hz)),
            hi.inv₁.sub (List.Sublist.refl _) fun z hz => .inl (.inr (.inr hz)),
            hi.rfresh,
            hi.rfresh₁,
            hi.wfresh,
            hi.pre.2
          ⟩
          hk)
  | .uset x i y h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ z, z = x ∨ z = y ∨ Code.fv _ z → ρ' z = ρ z := hi.agree
    cases hwp with
    | uset hx hy hs hk =>
      have hx' := (hfv x (.inl rfl)).trans hx
      refine .uset hx' ((hfv y (.inr (.inl rfl))).trans hy) hs
        (h.refines J J' _ _ _ hJ
          ⟨
            rval_set hi.rval hx' fun _ => Impure.Val.setUSize?_shapeTag hs,
            wval_set hi.wval fun z i hz he => by
              obtain ⟨c, hc, -⟩ := hi.wval z i hz
              rw [he, hx'] at hc
              cases hc
              simp [Val.setUSize?] at hs,
            ValEnv.agree_set _ fun z _ hz => hfv z (.inr (.inr hz)),
            hi.inv.sub (List.Sublist.refl _) fun z hz => .inl (.inr (.inr hz)),
            hi.inv₁.sub (List.Sublist.refl _) fun z hz => .inl (.inr (.inr hz)),
            hi.rfresh,
            hi.rfresh₁,
            hi.wfresh,
            hi.pre.2
          ⟩
          hk)
  | .letValues ps f args h => by
    intro J J' ρ ρ' t hJ hi hwp
    have hfv : ∀ y, .fvar y ∈ args ∨ (y ∉ ps.toList.map (·.fvarId) ∧ Code.fv _ y) → ρ' y = ρ y :=
      hi.agree
    have hn := hi.inv.1
    have hn₁ := hi.inv₁.1
    simp only [Code.binders, List.nodup_append] at hn hn₁
    have hrf : ∀ y i, R y i → y ∉ ps.toList.map (·.fvarId) ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, not_or] using hi.rfresh y i hy
    have hrf₁ : ∀ y i, R y i → y ∉ ps.toList.map (·.fvarId) ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, not_or] using hi.rfresh₁ y i hy
    have hwf : ∀ y i, W y i → y ∉ ps.toList.map (·.fvarId) ∧ y ∉ Code.binders _ := fun y i hy => by
      simpa [Code.binders, not_or] using hi.wfresh y i hy
    cases hwp with
    | letValues K has hcall hk =>
      refine .letValues _ ((ValEnv.evalArgs_congr fun z hz => hfv z (.inl hz)).trans has)
        (ValuesCall.strengthen hcall) fun t' rvs ⟨hlen, _, hr⟩ => ?_
      refine h.refines J J' _ _ _ hJ
        ⟨
          fun y i hy => ?_,
          fun y i hy => ?_,
          fun y hy => ValEnv.bindAll_agree hlen fun hnm => hfv y (.inr ⟨hnm, hy⟩),
          ?_,
          ?_,
          fun y i hy => (hrf y i hy).2,
          fun y i hy => (hrf₁ y i hy).2,
          fun y i hy => (hwf y i hy).2,
          hi.pre.2
        ⟩
        (hk t' rvs hr)
      · rw [ValEnv.bindAll_apply_of_not_mem (hrf y i hy).1]; exact hi.rval y i hy
      · rw [ValEnv.bindAll_apply_of_not_mem (hwf y i hy).1]; exact hi.wval y i hy
      · refine hi.inv.sub (by simp only [Code.binders]; exact List.sublist_append_right _ _) fun y hy => ?_
        by_cases hm : y ∈ ps.toList.map (·.fvarId)
        · exact .inr fun hb' => hn.2.2 y hm y hb' rfl
        · exact .inl (.inr ⟨hm, hy⟩)
      · refine hi.inv₁.sub (by simp only [Code.binders]; exact List.sublist_append_right _ _) fun y hy => ?_
        by_cases hm : y ∈ ps.toList.map (·.fvarId)
        · exact .inr fun hb' => hn₁.2.2 y hm y hb' rfl
        · exact .inl (.inr ⟨hm, hy⟩)
  | .return x => fun _ _ _ _ _ _ hi h =>
    match h with
    | .ret hx hq => .ret ((hi.agree x rfl).trans hx) hq
  | .returnValues args => fun _ _ _ _ _ _ hi h =>
    match h with
    | .returnValues has hmk hq => .returnValues ((ValEnv.evalArgs_congr hi.agree).trans has) hmk hq
  | .jmp j as => fun _ _ _ _ _ hJ hi h =>
    match h with
    | .jmp has h => .jmp ((ValEnv.evalArgs_congr hi.agree).trans has) (hJ _ _ _ h)
  | .unreach _ => fun _ _ _ _ _ _ _ h => nomatch h

theorem Alts.RRCore.refines
    {sig Δ Q} {R : Resettable} {W : Tokens} {discr : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    : Alts.RR R W discr alts₁ alts₂
      → AltsRel (fun o => RefinesRR sig Δ Q (o.elim R (R.add discr)) W) alts₁ alts₂
  | .nil => trivial
  | .ctorAlt _ hk ha => ⟨⟨rfl, hk.refines⟩, ha.refines⟩
  | .default hk ha => ⟨hk.refines, ha.refines⟩

end

/-! ## Declarations and modules -/

theorem Decl.resetReuse_refines
    {sig : Sigs} {Δ : Env} {d₁ d₂ : Decl .impure} {args : List Val} {t : Impure.Trace}
    {Q : Impure.Post} (hr : Rel d₁ d₂) (hwf : Decl.WF d₁) (hpre : Decl.PreRC d₁)
    : Decl.wp sig Δ d₁ args t Q → Decl.wp sig Δ d₂ args t Q := by
  have hu := hr.fresh
  have hu₁ := hwf.uniqueBinders
  have hcl := hwf.closed
  have hv := hr.value
  have ht : d₂.type = d₁.type := congrArg (·.type) hr.eq
  have hids : Decl.paramIds d₂ = Decl.paramIds d₁ := hr.params.fvarIds
  unfold Decl.UniqueBinders at hu hu₁
  unfold Decl.Closed at hcl
  rw [Decl.preRC_iff] at hpre
  unfold Decl.wp
  rw [hr.name_eq, ht]
  refine fun ⟨hty, h⟩ => ⟨Params.BorrowEq.hasTys hr.params hty, ?_⟩
  revert h
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hu hu₁ hcl hpre ⊢
  · rw [Params.BorrowEq.bindAll hr.params, hids, List.nodup_append] at *
    exact hv.refines _ _ _ _ _ (.refl _) ⟨
      fun _ _ h => h.elim,
      fun _ _ h => h.elim,
      fun _ _ => rfl,
      ⟨hu.2.1, fun y hy hm => hu.2.2 y (hcl.1 y hy) y hm rfl⟩,
      ⟨hu₁.2.1, fun y hy hm => hu₁.2.2 y (hcl.1 y hy) y hm rfl⟩,
      fun _ _ h => h.elim,
      fun _ _ h => h.elim,
      fun _ _ h => h.elim,
      hpre.2
    ⟩
  all_goals first | exact hv.elim | exact id

theorem impureModuleOk_resetReuse
    {sig : Sigs} {Δ : Env} {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList) (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ decls' :=
  h.of_listRel hrel
    (fun d hd _ hr =>
      ⟨hr.name_eq, fun _ _ _ => Decl.resetReuse_refines hr (hwf.decls d hd) (hpre d hd)⟩)
    fun _ _ _ hr _ => hr.impureSigAgrees

end Lean.Compiler.LCNF.ResetReuseSpec
