module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimTok
import all Lean.Compiler.LCNF.Basic

/-! The simulation of `del` and of `cases` on the flag of a token. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem HeldBy.mono_ctx
    {Γ Γ' : RcCtx} {ρh ρh' : Heap.ValEnv} {E : List Addr}
    (h : ∀ y i, Γ' y = some i → Γ y = some i ∧ ρh' y = ρh y)
    {r : Addr} (hr : HeldBy Γ' ρh' E r)
    : HeldBy Γ ρh E r := by
  rcases hr with hr | ⟨y, hy⟩
  · exact .inl hr
  · cases hy' : Γ' y with
    | none => rw [varHandles_of_none hy'] at hy; cases hy
    | some i =>
      obtain ⟨h1, h2⟩ := h y i hy'
      refine .inr ⟨y, ?_⟩
      have he : varHandles Γ' ρh' y = varHandles Γ ρh y := by simp only [varHandles, hy', h1, h2]
      rwa [← he]

/-- Freeing an object that no held reference reaches and no variable points to keeps the frame. -/
theorem FrameOk.free_dead
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs)
    {a : Addr} {o : Heap.Obj}
    (ha : σ.heap a = some o) (hrc : 0 < o.rc) (hnl : ¬ σ.LiveFrom (E ++ frameHandles Γ ρh xs) a)
    (hnv : ∀ y j, Γ y = some j → ρh y ≠ some (.ptr a))
    : FrameOk S (σ.free a) Fp Γ ρp ρh E ∧ Preserve σ (σ.free a) E := by
  have hok := hF.heap_of_covers hc
  have hnp : ¬ σ.Prot (E ++ frameHandles Γ ρh xs) a := by
    rintro (⟨d, hd⟩ | hl)
    · rw [ha] at hd; cases hd; simp at hrc
    · exact hnl hl
  have hpres := Preserve.free (E := E ++ frameHandles Γ ρh xs) ha hrc hnp
  refine ⟨
    hF.step hc (hok.free_zombie ha hrc hnl) hpres fun x i b d hx _ hxb hbd => ?_,
    hpres.mono fun _ h => List.mem_append_left _ h
  ⟩
  have hba : b ≠ a := by rintro rfl; exact hnv x i hx hxb
  simp [hba, hbd]

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

theorem SimInvTokG.keep_sub
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    (X' : TokCtx)
    {y : FVarId} {i : VarInfo} (hy : (Γ.withGhosts (Ghosts.keep X' gs).ids) y = some i)
    : Γ.withGhosts gs.ids y = some i ∧ ghostEnv (Ghosts.keep X' gs).ids ρhg ρh y = ρhg y := by
  by_cases hyg : y ∈ (Ghosts.keep X' gs).ids
  · rw [RcCtx.withGhosts_of_mem hyg] at hy
    exact ⟨by rw [RcCtx.withGhosts_of_mem (Ghosts.keep_ids_sub hyg)]; exact hy, ghostEnv_of_mem hyg⟩
  · rw [RcCtx.withGhosts_of_not_mem hyg] at hy
    exact
      ⟨hX.ctx_g hy, by rw [ghostEnv_of_not_mem hyg]; exact (hX.ag y (hX.ctx_not_ghost hy)).2.symm⟩

theorem TokCtx.dropsTo_setTok_none (X : TokCtx) (t : FVarId) : X.DropsTo (X.setTok t none) := ⟨
  fun t' ti' h => by
    by_cases htx : t' = t
    · subst htx; simp [TokCtx.setTok] at h
    · simp only [TokCtx.setTok, htx, ite_false] at h; exact ⟨ti', h, rfl, rfl, fun _ h => h⟩,
  fun _ _ h => h,
  fun _ _ h => h,
  fun _ h => h
⟩

theorem SimInvTokG.setTok_none
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) (t : FVarId)
    : SimInvTokG S consts G Init σ₀ R E V (Ghosts.keep (X.setTok t none) gs)
      (ghostEnv (Ghosts.keep (X.setTok t none) gs).ids ρpg ρp)
      (ghostEnv (Ghosts.keep (X.setTok t none) gs).ids ρhg ρh) σ Γ (X.setTok t none) ρp ρh :=
  hX.weakenP (Weak.refl Γ) hX.ptrWF hX.backV (X.dropsTo_setTok_none t)

/-- Freeing the object of the token `x`, which leaks the references of its fields. -/
theorem SimInvTokG.delTok
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x : FVarId} {ti : TokInfo} (hti : X.toks x = some ti)
    {a : Addr}
    (hxa : ρh x = some (.ptr a)) (hp : PtrTokOk σ₀ R E σ (Γ.withGhosts gs.ids) gs ρp ρpg ρhg x ti a)
    : SimInvTokG S consts G Init σ₀ R E V (Ghosts.keep (X.setTok x none) gs)
      (ghostEnv (Ghosts.keep (X.setTok x none) gs).ids ρpg ρp)
      (ghostEnv (Ghosts.keep (X.setTok x none) gs).ids ρhg ρh) (σ.free a) Γ (X.setTok x none) ρp
      ρh := by
  have hsub'
      : ∀ y i,
        (Γ.withGhosts (Ghosts.keep (X.setTok x none) gs).ids) y = some i
          → Γ.withGhosts gs.ids y = some i
            ∧ ghostEnv (Ghosts.keep (X.setTok x none) gs).ids ρhg ρh y = ρhg y := fun y i hy =>
    hX.keep_sub _ hy
  have hY := hX.setTok_none x
  generalize Ghosts.keep (X.setTok x none) gs = gs' at hY hsub' ⊢
  generalize ghostEnv gs'.ids ρpg ρp = ρpg' at hY ⊢
  generalize ghostEnv gs'.ids ρhg ρh = ρhg' at hY hsub' ⊢
  obtain ⟨c, pc, -, -, -, -, ha, -, -, -, -, hfa, hnl, hnv, -⟩ := hp
  obtain ⟨xs, hc, hxs⟩ := hY.inv.frame.covers
  have hnlive : ¬ σ.LiveFrom (E ++ frameHandles (Γ.withGhosts gs'.ids) ρhg' xs) a := by
    rintro ⟨r, hr, hra⟩
    exact hnl r (HeldBy.mono_ctx hsub' (HeldBy.of_mem_frameHandles hr)) hra
  have hnv' : ∀ y j, (Γ.withGhosts gs'.ids) y = some j → ρhg' y ≠ some (.ptr a) := fun y j hy => by
    obtain ⟨h1, h2⟩ := hsub' y j hy; rw [h2]; exact hnv y j h1
  obtain ⟨hF, hpres⟩ := hY.inv.frame.free_dead hc ha (by simp) hnlive hnv'
  have hok₀ := hY.inv.frame.heap_of_covers hc
  have htokne
      : ∀ t ti',
        (X.setTok x none).toks t = some ti'
          → ∀ b, ρh t = some (.ptr b) → b ≠ a := fun t ti' ht b htb hba => by
    have htx : t ≠ x := by rintro rfl; simp [TokCtx.setTok] at ht
    have ht₀ : X.toks t = some ti' := by simpa [TokCtx.setTok, htx] using ht
    subst hba
    exact hX.dist t x b htx (by simp [ht₀]) (by simp [hti]) htb hxa
  refine ⟨
    hY.gnd,
    hY.gnd₂,
    hY.gV,
    hY.ag,
    ⟨hF, hY.inv.foot.free hfa, hY.inv.glob.preserve hok₀.of_append hpres, hY.inv.pres.trans hpres⟩,
    hY.domV,
    hY.tokV,
    fun t ti' ht => ?_,
    hY.gh,
    hY.dist,
    fun y q k hf => ?_,
    hY.bools,
    hY.ptrs,
    hY.backV
  ⟩
  · exact (hY.toks t ti' ht).transport rfl
      (fun _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun b htb => by simp [htokne t ti' ht b htb])
      (fun b _ r _ hrb => hrb.of_free)
  · obtain ⟨hpy, hpq, hptr, himp⟩ := hY.flds y q k hf
    refine ⟨hpy, hpq, hptr, fun hcond b hqb => ?_⟩
    obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp hcond b hqb
    have hba : b ≠ a := by
      rcases hcond with ⟨i, hi, -⟩ | ht
      · rintro rfl
        exact hnv' q i (hY.ctx_g hi) (by rw [(hY.ag q (hY.ctx_not_ghost hi)).2]; exact hqb)
      · obtain ⟨ti', hti'⟩ := Option.isSome_iff_exists.1 ht; exact htokne q ti' hti' b hqb
    exact ⟨rc, c₁, by simp [hba, hbc], hci, hpi⟩

/-- Recording the known value of a `uint8` variable. -/
theorem SimInvTokG.setBool
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {f : FVarId} {b : Bool} (hf : FlagVal ρp ρh f b)
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ (X.setBool f (some b)) ρp ρh := {
  hX with
  bools := fun y b' hy => by
    by_cases hyf : y = f
    · subst hyf
      simp only [TokCtx.setBool, ↓ reduceIte, Option.some.injEq] at hy
      subst hy
      exact hf
    · exact hX.bools y b' (by simpa [TokCtx.setBool, hyf] using hy)
}

/-- A token whose flag is `false` is a pointer, and its flag can be forgotten. -/
theorem SimInvTokG.unflag
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {t : FVarId} {ti : TokInfo} (hti : X.toks t = some ti)
    (hnf : ¬ ∃ f, FlagVal ρp ρh f true ∧ ti.flag = some f ∧ ρh t = some .erased)
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ
      (X.setTok t (some { ti with flag := none })) ρp ρh := by
  have hiff
      : ∀ q,
        ((X.setTok t (some { ti with flag := none })).toks q).isSome
          = (X.toks q).isSome := fun q => by
    by_cases hq : q = t
    · subst hq; simp [TokCtx.setTok, hti]
    · simp [TokCtx.setTok, hq]
  refine ⟨
    hX.gnd,
    hX.gnd₂,
    hX.gV,
    hX.ag,
    hX.inv,
    hX.domV,
    fun t' ht => hX.tokV t' (by rw [← hiff]; exact ht),
    fun t' ti' ht => ?_,
    fun g t' k hm => ?_,
    fun t₁ t₂ a h12 h1 h2 =>
      hX.dist t₁ t₂ a h12 (by rw [← hiff]; exact h1) (by rw [← hiff]; exact h2),
    fun y q k hf =>
      hX.fld_weak (Weak.refl Γ) (fun q hq => by rw [← hiff]; exact hq) (hX.flds y q k hf),
    hX.bools,
    hX.ptrs,
    hX.backV
  ⟩
  · by_cases htt : t' = t
    · subst htt
      simp only [TokCtx.setTok, ↓ reduceIte, Option.some.injEq] at ht
      subst ht
      rcases hX.toks t' ti hti with ⟨a, hta, -, hp⟩ | ⟨f, hf, hte, -, hfv⟩
      · exact .inl ⟨a, hta, (fun _ h => by cases h), hp⟩
      · exact absurd ⟨f, hfv, hf, hte⟩ hnf
    · exact hX.toks t' ti' (by simpa [TokCtx.setTok, htt] using ht)
  · obtain ⟨ti', a, hti', hk, hta⟩ := hX.gh g t' k hm
    by_cases htt : t' = t
    · grind [TokCtx.setTok]
    · exact ⟨ti', a, by simp [TokCtx.setTok, htt, hti'], hk, hta⟩

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_delTok
    {Γ : RcCtx} {X : TokCtx} {x : FVarId} {k : Code .impure} {h} {ti : TokInfo}
    (hti : X.toks x = some ti) (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ (X.setTok x none) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.del x k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  let .del hwp := hwp
  rcases hX.toks x ti hti with ⟨a, hxa, -, hp⟩ | ⟨f, -, hxe, -, -⟩
  · obtain ⟨c, pc, -, -, -, -, ha, -⟩ := id hp
    exact .delPtr hxa ha
      (ih ⟨_, _, _, hX.delTok hti hxa hp⟩ hb hnd hn (fun z hz => hfv z (.inr hz)) hbV hj hr hwp)
  · exact .delBox hxe
      (ih ⟨_, _, _, hX.setTok_none x⟩ hb hnd hn (fun z hz => hfv z (.inr hz)) hbV hj hr hwp)

theorem FlagVal.unique
    {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {f : FVarId} {b b' : Bool}
    (h : FlagVal ρp ρh f b) (h' : FlagVal ρp ρh f b')
    : b = b' := by
  have := h.1.symm.trans h'.1
  cases b <;> cases b' <;> simp_all [Impure.Val.bool, ScalarVal.ofNat]
    <;> exact absurd this (by decide)

theorem sim_flagCasesTok
    {Γ : RcCtx} {X : TokCtx} {c : Cases .impure} {t f : FVarId} {ti : TokInfo}
    (hd : c.discr = f) (hti : X.toks t = some ti) (hfl : ti.flag = some f)
    (ih₀ : ∀ info k h,
      Alt.ctorAlt info k h ∈ c.alts.toList → info.cidx = 0
        → SimGoalTok S consts G Init Δp retTy rl? V J Γ
          ((X.setTok t (some { ti with flag := none })).setBool f (some false)) k)
    (ih₁ : ∀ info k h,
      Alt.ctorAlt info k h ∈ c.alts.toList → info.cidx ≠ 0
        → SimGoalTok S consts G Init Δp retTy rl? V J Γ ((X.setTok t none).setBool f (some true)) k)
    (ihd : ∀ k, Alt.default k ∈ c.alts.toList → SimGoalTok S consts G Init Δp retTy rl? V J Γ X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.cases c) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
  change discr = f at hd
  subst hd
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  obtain ⟨b, hfb⟩ := (hX.toks t ti hti).flagVal hfl
  let .cases (k := k) hfd hscr hsh hsel hw := hwp
  cases hfb.1.symm.trans hfd
  have htag : (Impure.Val.bool b).tag? = some (if b then 1 else 0) := by cases b <;> rfl
  have hhtag : σ.tag? (Heap.Val.bool b) = some (if b then 1 else 0) := by cases b <;> rfl
  cases htag.symm.trans hscr.tag
  refine .cases hfb.2 hhtag hsel ?_
  have hsub := alt_simGoalTok_hyps hb hnd hn (fun z hz => hfv z (.inr hz)) hbV
  rcases hsh.select hsel with ⟨info, h, hm, hci, -⟩ | hm
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inl ⟨info, h, hm⟩)
    cases b with
    | false =>
      have hX' :=
        (hX.unflag hti fun ⟨f', hf', hf'', _⟩ => by
          rw [hfl] at hf''; cases hf''; cases hfb.unique hf').setBool hfb
      exact ih₀ info k h hm hci ⟨gs, ρpg, ρhg, hX'⟩ h1 h2 h3 h4 h5 hj hr hw
    | true =>
      have hX' := (hX.setTok_none t).setBool hfb
      exact ih₁ info k h hm (by simp at hci; omega) ⟨_, _, _, hX'⟩ h1 h2 h3 h4 h5 hj hr hw
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inr hm)
    exact ihd k hm ⟨gs, ρpg, ρhg, hX⟩ h1 h2 h3 h4 h5 hj hr hw

end

end Lean.Compiler.LCNF.Sem
