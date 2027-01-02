module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.HeapDead
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic

/-! The simulation of the instructions on reused tokens. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

/-- A token without a flag is a pointer. -/
theorem SimInvTokG.ptrTok
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {t : FVarId} {ti : TokInfo} (hti : X.toks t = some ti) (hfl : ti.flag = none)
    : ∃ a, ρh t = some (.ptr a) ∧ PtrTokOk σ₀ R E σ (Γ.withGhosts gs.ids) gs ρp ρpg ρhg t ti a := by
  rcases hX.toks t ti hti with ⟨a, hta, -, hp⟩ | ⟨f, hf, -⟩
  · exact ⟨a, hta, hp⟩
  · rw [hfl] at hf; cases hf

/-- A token is kept by a step that keeps its object and what reaches it. -/
theorem TokInfoOk.transport
    {σ' : Heap.State} {Γg : RcCtx} {ρp' ρpg' : Impure.ValEnv} {t : FVarId} {ti : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti) (hpt : ρp' t = ρp t)
    (hf : ∀ f, ti.flag = some f → ρp' f = ρp f) (hg : ∀ g k, (g, t, k) ∈ gs → ρpg' g = ρpg g)
    (hheap : ∀ b, ρh t = some (.ptr b) → σ'.heap b = σ.heap b)
    (hreach : ∀ b,
      ρh t = some (.ptr b) → ∀ r, HeldBy Γg ρhg E r → σ'.Reaches (.ptr r) b → σ.Reaches (.ptr r) b)
    : TokInfoOk σ₀ R E σ' Γg gs ρp' ρpg' ρh ρhg t ti := by
  rcases h with
    ⟨b, htb, hflag, c, pc, hpv, hne, hty, hpr, hb, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩
      | ⟨f, hfl, hte, hpe, hfv⟩
  · refine .inl ⟨
      b,
      htb,
      fun f hfl => ?_,
      c,
      pc,
      by rw [hpt]; exact hpv,
      hne,
      hty,
      hpr,
      by rw [hheap b htb]; exact hb,
      htag,
      hlen,
      hus,
      hsc,
      hfa,
      fun r hr hrb => hnl r hr (hreach b htb r hr hrb),
      hnv,
      fun k hk hkg => ?_
    ⟩
    · obtain ⟨h1, h2⟩ := hflag f hfl; exact ⟨by rw [hf f hfl]; exact h1, h2⟩
    · obtain ⟨g, hm, h1, h2⟩ := hgh k hk hkg
      exact ⟨g, hm, by rw [hg g k hm]; exact h1, h2⟩
  · exact .inr ⟨f, hfl, hte, by rw [hpt]; exact hpe, by rw [hf f hfl]; exact hfv.1, hfv.2⟩

/-- Setting the tag of the object of the token `x`. -/
theorem SimInvTokG.setTag
    {x : FVarId} {ti : TokInfo}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) (hti : X.toks x = some ti)
    (hfl : ti.flag = none)
    {a : Addr}
    (hxa : ρh x = some (.ptr a)) (hp : PtrTokOk σ₀ R E σ (Γ.withGhosts gs.ids) gs ρp ρpg ρhg x ti a)
    {cidx : Nat} {c : Heap.Ctor} (ha : σ.heap a = some ⟨1, .ctor c⟩)
    {pc : Impure.Ctor} (hpx : ρp x = some (.ctor pc))
    : SimInvTokG S consts G Init σ₀ R E V gs (ρpg.set x (.ctor { pc with tag := cidx })) ρhg
      (σ.set a ⟨1, .ctor { c with tag := cidx }⟩) Γ (X.setFld x none)
      (ρp.set x (.ctor { pc with tag := cidx })) ρh := by
  have hxV := (hX.tokV x (by simp [hti])).1
  have hxΓ := (hX.tokV x (by simp [hti])).2
  have hxg := hX.not_ghost hxV
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  obtain ⟨c₀, pc₀, hpv, hne, hty, hpr, ha₀, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩ := hp
  rw [hpx] at hpv
  cases hpv
  rw [ha] at ha₀
  cases ha₀
  have hnlive : ¬ σ.LiveFrom (E ++ frameHandles (Γ.withGhosts gs.ids) ρhg xs) a := by
    rintro ⟨r, hr, hra⟩; exact hnl r (HeldBy.of_mem_frameHandles hr) hra
  obtain ⟨hF, hpres⟩ :=
    hX.inv.frame.set_dead hc ha (by simp) hnlive hnv (d := .ctor { c with tag := cidx }) trivial
  have hxΓg : (Γ.withGhosts gs.ids) x = none := by rw [RcCtx.withGhosts_of_not_mem hxg]; exact hxΓ
  have hF' :=
    hF.congr_env (ρp' := ρpg.set x (.ctor { pc with tag := cidx })) (ρh' := ρhg) fun y hy => ⟨
      by
        have hyx : y ≠ x := by rintro rfl; rw [hxΓg] at hy; cases hy
        rw [Impure.ValEnv.set_ne _ _ hyx],
      rfl
    ⟩
  have hok₀ := hX.inv.frame.heap_of_covers hc
  have hunr
      : ∀ {v : Heap.Val},
        ¬ σ.Reaches v a
          → ∀ {b}, (σ.set a ⟨1, .ctor { c with tag := cidx }⟩).Reaches v b → σ.Reaches v b :=
    fun {_} hna {_} h => Heap.State.Reaches.of_set_unreached (by simp [ha]) h hna
  have hbx : ∀ y b, FlagVal ρp ρh y b → y ≠ x := fun y b hf h => by
    subst h; have h1 := hf.1; rw [hpx] at h1; simp [Impure.Val.bool] at h1
  have htokne
      : ∀ t ti',
        X.toks t = some ti' → t ≠ x
          → ∀ b, ρh t = some (.ptr b) → b ≠ a := fun t ti' ht htx b htb hba => by
    subst hba; exact hX.dist t x b htx (by simp [ht]) (by simp [hti]) htb hxa
  refine ⟨
    hX.gnd,
    hX.gnd₂,
    hX.gV,
    fun y hy => ?_,
    ⟨
      hF',
      hX.inv.foot.of_set hfa fun b hb => ?_,
      hX.inv.glob.preserve hok₀.of_append hpres,
      hX.inv.pres.trans hpres
    ⟩,
    hX.domV,
    hX.tokV,
    fun t ti' hti'₀ => ?_,
    hX.gh,
    fun t t' b htt' ht ht' htb => hX.dist t t' b htt' ht ht' htb,
    fun y q k hf => ?_,
    fun y b hyb => ?_,
    hX.ptrs,
    hX.backV
  ⟩
  · by_cases hyx : y = x
    · subst hyx; simp [(hX.ag y hy).2]
    · rw [Impure.ValEnv.set_ne _ _ hyx, Impure.ValEnv.set_ne _ _ hyx]; exact hX.ag y hy
  · exact hX.inv.foot.closed a _ b hfa ha (by simpa [Heap.ObjData.children] using hb)
  · have hti' : X.toks t = some ti' := hti'₀
    by_cases htx : t = x
    · subst htx
      rw [hti] at hti'
      cases hti'
      refine .inl ⟨
        a,
        hxa,
        (fun f hf => by rw [hfl] at hf; cases hf),
        { c with tag := cidx },
        { pc with tag := cidx },
        by simp,
        hne,
        hty.ctor_congr hne hne,
        hpr,
        by simp,
        rfl,
        hlen,
        hus,
        hsc,
        hfa,
        fun r hr hra => hnl r hr (hunr (hnl r hr) hra),
        hnv,
        fun k hk hkg => ?_
      ⟩
      obtain ⟨g, hm, h1, h2⟩ := hgh k hk hkg
      have hgx : g ≠ t := fun h => hxg (h ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
      exact ⟨g, hm, by rw [Impure.ValEnv.set_ne _ _ hgx]; exact h1, h2⟩
    · have htk := hX.toks t ti' hti'
      refine htk.transport (Impure.ValEnv.set_ne _ _ htx)
        (fun f hf => ?_)
        (fun g k hm => ?_)
        (fun b htb => ?_)
        (fun b htb r hr hrb => hunr (hnl r hr) hrb)
      · obtain ⟨b, hfb⟩ := htk.flagVal hf
        exact Impure.ValEnv.set_ne _ _ (hbx f b hfb)
      · have hgx : g ≠ x := fun h => hxg (h ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
        exact Impure.ValEnv.set_ne _ _ hgx
      · have hba := htokne t ti' hti' htx b htb
        simp [hba]
  · have hyx : y ≠ x := by rintro rfl; simp [TokCtx.setFld] at hf
    have hf' : X.flds y = some (q, k) := by simpa [TokCtx.setFld, hyx] using hf
    obtain ⟨hpy, hpq, hptr, himp⟩ := hX.flds y q k hf'
    refine ⟨by rw [Impure.ValEnv.set_ne _ _ hyx]; exact hpy, ?_, hptr, fun hcond b hqb => ?_⟩
    · by_cases hqx : q = x
      · subst hqx; simp
      · rw [Impure.ValEnv.set_ne _ _ hqx]; exact hpq
    · rw [Impure.ValEnv.set_ne _ _ hyx]
      by_cases hqx : q = x
      · subst hqx
        rw [hxa] at hqb
        cases hqb
        obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp (.inr (by simp [hti])) a hxa
        rw [ha] at hbc
        cases hbc
        refine ⟨1, { c with tag := cidx }, by simp, hci, ?_⟩
        rw [hpx] at hpi
        simpa [Impure.Val.getObj?] using hpi
      · rw [Impure.ValEnv.set_ne _ _ hqx]
        have hcond' : (∃ i, Γ q = some i ∧ i.IsRef) ∨ (X.toks q).isSome := by grind [TokCtx.setFld]
        obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp hcond' b hqb
        have hba : b ≠ a := by
          rintro rfl
          rcases hcond' with ⟨i, hi, -⟩ | ht
          · rw [← (hX.ag q (hX.ctx_not_ghost hi)).2] at hqb
            exact hnv q i (hX.ctx_g hi) hqb
          · obtain ⟨ti', hti'⟩ := Option.isSome_iff_exists.1 ht
            exact htokne q ti' hti' hqx b hqb rfl
        exact ⟨rc, c₁, by simp [hba, hbc], hci, hpi⟩
  · have hf := hX.bools y b hyb
    exact ⟨by rw [Impure.ValEnv.set_ne _ _ (hbx y b hf)]; exact hf.1, hf.2⟩

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_setTagTok
    {Γ : RcCtx} {X : TokCtx} {x : FVarId} {cidx : Nat} {k : Code .impure} {h} {ti : TokInfo}
    (hti : X.toks x = some ti) (hfl : ti.flag = none) (hcidx : cidx ≤ maxCtorTag)
    (hJ : ∀ j' ji, J j' = some ji → ji.ctx x = none ∧ ji.toks x = none)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ (X.setFld x none) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.setTag x cidx k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  let .setTag hx hs hwp := hwp
  obtain ⟨a, hxa, hp⟩ := hX.ptrTok hti hfl
  have hp₀ := hp
  obtain ⟨c, pc, hpx, -, -, -, ha, -⟩ := hp₀
  cases hpx.symm.trans hx
  cases hs
  simp only [heapWp_unfold, hxa, Option.bind_eq_bind, Option.bind_some, Heap.State.modifyCtor?, ha,
    Heap.Ctor.setTag?, hcidx, ↓ reduceIte, Option.map_some]
  refine ih ⟨gs, _, _, hX.setTag hti hfl hxa hp ha hpx⟩
    (fun z hz => ?_)
    hnd hn
    (fun z hz => hfv z (.inr hz))
    hbV (hj.update hJ) hr hwp
  have hzx : z ≠ x := by rintro rfl; rw [hb z hz] at hpx; cases hpx
  rw [Impure.ValEnv.set_ne _ _ hzx]
  exact hb z hz

end

end Lean.Compiler.LCNF.Sem
