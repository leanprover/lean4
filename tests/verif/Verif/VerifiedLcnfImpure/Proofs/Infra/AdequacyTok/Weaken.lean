module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimCode
import all Lean.Compiler.LCNF.Basic
public import Lean.Compiler.LCNF.Types

/-!
Weakening the invariant of `RcTypedTok` code: variables and tokens may be dropped and tokens may
forget fields, which drops the ghosts of the fields that are no longer held.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem HeldBy.weak
    {Γ Γ' : RcCtx} {ρh ρh' : Heap.ValEnv} {E : List Addr}
    (hW : Weak Γ Γ') (hag : ∀ y, (Γ' y).isSome → ρh' y = ρh y)
    (hnp : ∀ y i,
      Γ y = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh y ≠ some (.ptr a))
    {r : Addr} (h : HeldBy Γ' ρh' E r)
    : HeldBy Γ ρh E r := by
  rcases h with h | ⟨y, hy⟩
  · exact .inl h
  · cases hy' : Γ' y with
    | none => rw [varHandles_of_none hy'] at hy; cases hy
    | some i' =>
      obtain ⟨i, hi, hle⟩ := hW y i' hy'
      have he : varHandles Γ' ρh' y = varHandles Γ' ρh y := by
        simp only [varHandles, hag y (by simp [hy'])]
      rw [he] at hy
      obtain ⟨d, hp⟩ := varHandles_infoLe hi hy' hle (hnp y i hi)
      exact .inr ⟨y, hp.mem_iff.2 (List.mem_append_left _ hy)⟩

/-- The ghosts of the fields that the tokens of `X` hold. -/
def Ghosts.keep (X : TokCtx) (gs : Ghosts) : Ghosts :=
  gs.filter fun e =>
    match X.toks e.2.1 with
    | some ti => !(ti.garbage.contains e.2.2)
    | none => false

theorem Ghosts.mem_keep {X : TokCtx} {gs : Ghosts} {e : FVarId × FVarId × Nat}
    : e ∈ Ghosts.keep X gs ↔ e ∈ gs ∧ ∃ ti, X.toks e.2.1 = some ti ∧ e.2.2 ∉ ti.garbage := by
  grind [Ghosts.keep]

theorem Ghosts.keep_ids_sub {X : TokCtx} {gs : Ghosts} {g : FVarId} (h : g ∈ (Ghosts.keep X gs).ids)
    : g ∈ gs.ids := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨e, (Ghosts.mem_keep.1 he).1, rfl⟩

/-- Ghost environments with the ghosts `gs'` and the values of `ρ` elsewhere. -/
def ghostEnv {α : Type} (gs' : List FVarId) (ρg ρ : FVarId → Option α) : FVarId → Option α :=
  fun y => if y ∈ gs' then ρg y else ρ y

/--
Environments agree with `ghostEnv gs' ρpg' ρp'` and `ghostEnv gs' ρhg' ρh'` on the domain of
`Γ.withGhosts gs'` whenever they agree on the ghosts `gs'` and on the non-ghost variables in `Γ`.
-/
theorem ghostEnv_agree
    {Γ : RcCtx} {gs' : List FVarId}
    {ρpg ρpg' ρp' : Impure.ValEnv} {ρhg ρhg' ρh' : Heap.ValEnv}
    (hg : ∀ y ∈ gs', ρpg y = ρpg' y ∧ ρhg y = ρhg' y)
    (hc : ∀ y, (Γ y).isSome → y ∉ gs' → ρpg y = ρp' y ∧ ρhg y = ρh' y)
    : ∀ y, ((Γ.withGhosts gs') y).isSome
      → ρpg y = ghostEnv gs' ρpg' ρp' y ∧ ρhg y = ghostEnv gs' ρhg' ρh' y := fun y hy => by
  by_cases hyg : y ∈ gs'
  · simp [ghostEnv, hyg, hg y hyg]
  · rw [RcCtx.withGhosts_of_not_mem hyg] at hy
    simp [ghostEnv, hyg, hc y hy hyg]

/--
Transfers `FrameOk` on `Γ.withGhosts gs'` to `ghostEnv gs'` environments that agree on the ghosts
and on the non-ghost variables in `Γ`.
-/
theorem FrameOk.congr_ghostEnv
    {S : Sigs} {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {gs' : List FVarId}
    {ρpg ρpg' ρp' : Impure.ValEnv} {ρhg ρhg' ρh' : Heap.ValEnv} {E : List Addr}
    (hF : FrameOk S σ Fp (Γ.withGhosts gs') ρpg ρhg E)
    (hg : ∀ y ∈ gs', ρpg y = ρpg' y ∧ ρhg y = ρhg' y)
    (hc : ∀ y, (Γ y).isSome → y ∉ gs' → ρpg y = ρp' y ∧ ρhg y = ρh' y)
    : FrameOk S σ Fp (Γ.withGhosts gs') (ghostEnv gs' ρpg' ρp') (ghostEnv gs' ρhg' ρh') E :=
  hF.congr_env (ghostEnv_agree hg hc)

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ Γ' : RcCtx} {X X' : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

theorem SimInvTokG.fld_weak
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) (hW : Weak Γ Γ')
    (htq : ∀ q, (X'.toks q).isSome → (X.toks q).isSome)
    {y q : FVarId} {k : Nat} (hf : FldOk σ Γ X ρp ρh y q k)
    : FldOk σ Γ' X' ρp ρh y q k := by
  obtain ⟨h1, h2, hptr, himp⟩ := hf
  refine ⟨h1, h2, fun ⟨i', hi'⟩ => let ⟨i, hi, _⟩ := hW q i' hi'; hptr ⟨i, hi⟩, fun hcond b hqb => ?_⟩
  rcases hcond with ⟨i', hi', hir'⟩ | ht
  · obtain ⟨i, hi, hle⟩ := hW q i' hi'
    rcases hle.isRef_or_nonref hir' with hir | hn
    · exact himp (.inl ⟨i, hi, hir⟩) b hqb
    · have hnr := hX.inv.frame.nonref_noptr (y := q) (hX.ctx_g hi) hn b
      rw [(hX.ag q (hX.ctx_not_ghost hi)).2] at hnr
      exact absurd hqb hnr
  · exact himp (.inr (htq q ht)) b hqb

theorem RcCtx.PtrWF.withGhosts
    {Γ : RcCtx} {gs : List FVarId} {ρh ρhg : Heap.ValEnv}
    (h : Γ.PtrWF ρh) (hng : ∀ y i, Γ y = some i → y ∉ gs) (hag : ∀ y i, Γ y = some i → ρhg y = ρh y)
    : (Γ.withGhosts gs).PtrWF ρhg := by
  intro x i n e ps a hx hm ha p hp
  by_cases hxg : x ∈ gs
  · rw [RcCtx.withGhosts_of_mem hxg] at hx; cases hx; cases hm
  rw [RcCtx.withGhosts_of_not_mem hxg] at hx
  rw [hag x i hx] at ha
  obtain ⟨j, hj, hl, hig⟩ := h x i n e ps a hx hm ha p hp
  exact ⟨j, by rw [RcCtx.withGhosts_of_not_mem (hng p j hj)]; exact hj, hl, hig⟩

/-- Weakening the context and the tokens, dropping the ghosts of the fields no longer held. -/
theorem SimInvTokG.weakenP
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) (hW : Weak Γ Γ')
    (hpwf : Γ'.PtrWF ρh)
    (hback : ∀ y i n e ps, Γ' y = some i → i.mode = .obj n e (some ps) → ∀ p ∈ ps, p ∈ V)
    (hXd : X.DropsTo X')
    : SimInvTokG S consts G Init σ₀ R E V (Ghosts.keep X' gs)
      (ghostEnv (Ghosts.keep X' gs).ids ρpg ρp) (ghostEnv (Ghosts.keep X' gs).ids ρhg ρh) σ Γ' X' ρp
      ρh := by
  obtain ⟨hXt, hXf, hXb, hXp⟩ := hXd
  have hsub : (Ghosts.keep X' gs).Sublist gs := List.filter_sublist
  have hng : ∀ y i, Γ' y = some i → y ∉ gs.ids := fun y i hy =>
    hX.not_ghost (hX.domV y (hW.isSome (by simp [hy])))
  have hWg : Weak (Γ.withGhosts gs.ids) (Γ'.withGhosts (Ghosts.keep X' gs).ids) := by
    intro y i' hy
    by_cases hyg : y ∈ (Ghosts.keep X' gs).ids
    · rw [RcCtx.withGhosts_of_mem hyg] at hy
      cases hy
      exact ⟨ghostInfo, RcCtx.withGhosts_of_mem (Ghosts.keep_ids_sub hyg), InfoLe.refl _⟩
    · rw [RcCtx.withGhosts_of_not_mem hyg] at hy
      obtain ⟨i, hi, hle⟩ := hW y i' hy
      exact ⟨i, by rw [RcCtx.withGhosts_of_not_mem (hng y i' hy)]; exact hi, hle⟩
  have hagE := ghostEnv_agree (Γ := Γ') (gs' := (Ghosts.keep X' gs).ids)
    (ρpg := ρpg) (ρpg' := ρpg) (ρp' := ρp) (ρhg := ρhg) (ρhg' := ρhg) (ρh' := ρh)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun y hy _ => let ⟨i', hi'⟩ := Option.isSome_iff_exists.1 hy; hX.ag y (hng y i' hi'))
  have hnp
      : ∀ y i,
        Γ.withGhosts gs.ids y = some i → i.mode = .nonref → i.ty.isPossibleRef = true
          → ∀ a, ρhg y ≠ some (.ptr a) := fun y i hy hn _ a =>
    hX.inv.frame.nonref_noptr hy hn a
  have hheld
      : ∀ r,
        HeldBy (Γ'.withGhosts (Ghosts.keep X' gs).ids) (ghostEnv (Ghosts.keep X' gs).ids ρhg ρh) E r
          → HeldBy (Γ.withGhosts gs.ids) ρhg E r := fun r h =>
    HeldBy.weak hWg (fun y hy => ((hagE y hy).2).symm) hnp h
  have htq : ∀ q, (X'.toks q).isSome → (X.toks q).isSome := fun q hq => by
    obtain ⟨ti', hti'⟩ := Option.isSome_iff_exists.1 hq
    obtain ⟨ti, hti, -⟩ := hXt q ti' hti'
    simp [hti]
  refine ⟨
    hX.gnd.sublist (hsub.map _),
    hX.gnd₂.sublist (hsub.map _),
    fun g hg => hX.gV g (Ghosts.keep_ids_sub hg),
    fun y hy => by simp [ghostEnv, hy],
    ⟨
      (hX.inv.frame.weakP hWg
        (hpwf.withGhosts
          (fun y i hy hg => hng y i hy (Ghosts.keep_ids_sub hg))
          fun y i hy => (hX.ag y (hng y i hy)).2)).congr_env hagE,
      hX.inv.foot,
      hX.inv.glob,
      hX.inv.pres
    ⟩,
    fun y hy => hX.domV y (hW.isSome hy),
    fun t ht => ?_,
    fun t ti' hti' => ?_,
    fun g t k hm => ?_,
    fun t t' a htt' ht ht' hta => hX.dist t t' a htt' (htq t ht) (htq t' ht') hta,
    fun y q k hf => hX.fld_weak hW htq (hX.flds y q k (hXf y _ hf)),
    fun y b hyb => hX.bools y b (hXb y b hyb),
    fun y hyp => hX.ptrs y (hXp y hyp),
    fun y i n e ps hy hm p hp => ?_
  ⟩
  · obtain ⟨htV, htΓ⟩ := hX.tokV t (htq t ht)
    refine ⟨htV, ?_⟩
    cases h : Γ' t with
    | none => rfl
    | some _ => have := hW.isSome (x := t) (by simp [h]); rw [htΓ] at this; cases this
  · obtain ⟨ti, hti, hty, hfl, hgar⟩ := hXt t ti' hti'
    rcases hX.toks t ti hti with
      ⟨a, hta, hflag, c, pc, hpv, hne, htyv, hpr, ha, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩
        | ⟨f, hf, hte, hpe, hfv⟩
    · refine .inl ⟨
        a,
        hta,
        fun f hf => hflag f (hfl ▸ hf),
        c,
        pc,
        hpv,
        hne,
        hty ▸ htyv,
        hty ▸ hpr,
        ha,
        htag,
        hlen,
        hus,
        hsc,
        hfa,
        fun r hr => hnl r (hheld r hr),
        fun y j hy hya => ?_,
        fun k hk hkg => ?_
      ⟩
      · obtain ⟨j₀, hj₀, -⟩ := hWg y j hy
        rw [← (hagE y (by simp [hy])).2] at hya
        exact hnv y j₀ hj₀ hya
      · obtain ⟨g, hmem, h1, h2⟩ := hgh k hk (fun h => hkg (hgar k h))
        have hm' : (g, t, k) ∈ (Ghosts.keep X' gs) := Ghosts.mem_keep.2 ⟨hmem, ti', hti', hkg⟩
        have hgk : g ∈ (Ghosts.keep X' gs).ids := List.mem_map.2 ⟨_, hm', rfl⟩
        exact ⟨g, hm', by simp [ghostEnv, hgk, h1], by simp [ghostEnv, hgk, h2]⟩
    · exact .inr ⟨f, hfl ▸ hf, hte, hpe, hfv⟩
  · obtain ⟨hm₀, ti', hti', hk⟩ := Ghosts.mem_keep.1 hm
    obtain ⟨-, a, -, -, hta⟩ := hX.gh g t k hm₀
    exact ⟨ti', a, hti', hk, hta⟩
  · exact hback y i n e ps hy hm p hp

theorem SimInvTokG.weaken
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) (hW : Weak Γ Γ') (hwf : Γ'.WF)
    (hXd : X.DropsTo X')
    : SimInvTokG S consts G Init σ₀ R E V (Ghosts.keep X' gs)
      (ghostEnv (Ghosts.keep X' gs).ids ρpg ρp) (ghostEnv (Ghosts.keep X' gs).ids ρhg ρh) σ Γ' X' ρp
      ρh :=
  hX.weakenP hW (hwf.ptrWF ρh)
    (fun y i n e ps hy hm p hp => by
      obtain ⟨jp, hjp, -⟩ := hwf y i n e ps hy hm p hp
      exact hX.domV p (hW.isSome (by simp [hjp])))
    hXd

theorem SimInvTokG.ptrWF (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    : Γ.PtrWF ρh := by
  intro x i n e ps a hx hm ha p hp
  rw [← (hX.ag x (hX.ctx_not_ghost hx)).2] at ha
  obtain ⟨j, hj, hl, hig⟩ := hX.inv.frame.wf x i n e ps a (hX.ctx_g hx) hm ha p hp
  rw [RcCtx.withGhosts_of_not_mem (hX.not_ghost (hX.backV x i n e ps hx hm p hp))] at hj
  exact ⟨j, hj, hl, hig⟩

theorem Ghosts.keep_empty (gs : Ghosts) : Ghosts.keep {} gs = [] := by
  grind [Ghosts.keep, List.filter_eq_nil_iff]

/-- Dropping all tokens and ghosts gives the invariant of `RcTyped` code. -/
theorem SimInvTokG.toSimInv (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    : SimInv S consts G Init σ₀ R E σ Γ ρp ρh := by
  have h :=
    (hX.weakenP (Weak.refl Γ) hX.ptrWF hX.backV (X' := {})
      ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ h => (by cases h)⟩).inv
  rw [Ghosts.keep_empty] at h
  have e1 : Γ.withGhosts (Ghosts.ids []) = Γ := by funext y; simp [RcCtx.withGhosts, Ghosts.ids]
  have e2 : ∀ {α : Type} (ρg ρ : FVarId → Option α), ghostEnv (Ghosts.ids []) ρg ρ = ρ := by
    intro α ρg ρ; funext y; simp [ghostEnv, Ghosts.ids]
  rwa [e1, e2, e2] at h

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_weakenTok
    {Γ Γ' : RcCtx} {X X' : TokCtx} {c : Code .impure} (hd : Γ.DropsTo Γ') (hwf : Γ'.WF)
    (hXd : X.DropsTo X') (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ' X' c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  exact ih ⟨_, _, _, hX.weaken hd.weak hwf hXd⟩ hb hnd hn hfv hbV hj hr hwp

theorem sim_leakTok
    {Γ Γ₁ : RcCtx} {X : TokCtx} {y : FVarId} {c : Code .impure}
    (hcons : Γ.consumeArg (.fvar y) = some Γ₁) (hwf : Γ₁.WF)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ₁ X c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  exact ih ⟨_, _, _, hX.weaken (consumeN_weak hcons) hwf (.refl X)⟩ hb hnd hn hfv hbV hj hr hwp

theorem sim_retTok
    {Γ Γ₁ : RcCtx} {X : TokCtx} {x : FVarId} {i : VarInfo} (hx : Γ x = some i)
    (hk : IsObjTy i.ty ↔ IsObjTy retTy) (hcons : Γ.consume x = some Γ₁) (hno : Γ₁.NoOwned)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.return x) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX _ _ _ _ _ _ hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  exact ret_step hx hk hcons hno hX.toSimInv hr hwp

theorem sim_returnValuesTok
    {Γ Γ₁ : RcCtx} {X : TokCtx} {as : Array (Arg .impure)} {h} {rl : ResultLayout}
    {objs : List (Arg .impure)} {tvar : FVarId} {it : VarInfo}
    (hrl : rl? = some rl) (hpos : 0 < rl.numObjs)
    (has : as.toList = objs ++ [.fvar tvar]) (hlen : objs.length = rl.numObjs)
    (hobjs : ∀ a ∈ objs, Γ.ArgObj a) (ht : Γ tvar = some it) (hlt : it.IsLive)
    (hty : ScalarTy.ofExpr? it.ty = some .uint8)
    (hcons : Γ.consumeArgs objs = some Γ₁) (hno : Γ₁.NoOwned)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.returnValues as h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX _ _ _ _ _ _ hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  exact returnValues_step hrl hpos has hlen hobjs ht hlt hty hcons hno hX.toSimInv hr hwp

end

end Lean.Compiler.LCNF.Sem
