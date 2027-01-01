module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Lift
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Let
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HeapLemmas
import all Lean.Compiler.LCNF.Basic

/-! The simulation of `let` instructions typed by `LetTyped`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

theorem sim_letTok
    (hG : Δp.AdmitsConsts consts G) (hcs : ∀ c, consts c → S.params c = some #[])
    (hSrl : S.ResultLayoutsOk)
    {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}
    {Γ Γ' Γ'' : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {k : Code .impure}
    (hxΓ : Γ decl.fvarId = none) (hxT : X.toks decl.fvarId = none)
    (hlet : LetTyped S Γ decl.fvarId decl.type decl.value Γ') (hd : Γ'.DropsTo Γ'') (hwf : Γ''.WF)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ'' (X.bindLet decl.fvarId decl.value) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.let decl k) := by
  obtain ⟨x, n, ty, v⟩ := decl
  dsimp only at hxΓ hxT hlet ih ⊢
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_cons, List.nodup_cons, forall_eq_or_imp] at hb hnd hbV
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  have hxV : x ∈ V := hbV.1
  have hxg : x ∉ gs.ids := hX.not_ghost hxV
  have hgΓ : ∀ g ∈ gs.ids, Γ g = none := fun g hg => hX.ghost_none hg
  have hxΓg : Γ.withGhosts gs.ids x = none := by rw [RcCtx.withGhosts_of_not_mem hxg]; exact hxΓ
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hfvv : ∀ y, LetValue.fv v y → ρpg y = ρp y ∧ ρhg y = ρh y := fun y hy =>
    hX.val_g (hfv y (.inl hy))
  have hW : Weak Γ (Γ''.set x none) := Weak.of_drops hlet.weak hd
  have hdom'' : ∀ y, y ≠ x → (Γ'' y).isSome → ∃ j, Γ y = some j := fun y hyx hy => by
    obtain ⟨j'', hj''⟩ := Option.isSome_iff_exists.1 hy
    obtain ⟨j, hj, -⟩ := hW y j'' (by rw [RcCtx.set_ne _ _ hyx]; exact hj'')
    exact ⟨j, hj⟩
  have htokx : ∀ t, (X.toks t).isSome → t ≠ x := fun t ht h => by subst h; simp [hxT] at ht
  have hvalx : ∀ y, (ρp y).isSome → y ≠ x := fun y hy h => by subst h; simp [hb.1] at hy
  let Kold : Impure.Trace → Heap.Val → Heap.State → Prop := fun tr' r σ' =>
    (∀ i q h', v = .oproj i q h' → (ρh q >>= σ.ctorOf? >>= (·.objs[i]?)) = some r)
      → r.HasTy ty ∧ Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh (ρh.set x r) tr' Qh k σ'
  have hwpv := Impure.LetValue.wp_oproj_fact hwp
  rw [Impure.LetValue.wp_congr_env (ρ₂ := ρpg) (fun y hy => (hfvv y hy).1.symm)] at hwpv
  have hstep :=
    sim_letValue (Δp := Δp) (K := Kold) hG hcs hSrl (hlet.withGhosts hgΓ hxg) hd.withGhosts
      hwf.withGhosts (hX.inv.rebase hxs) hxΓg
      (fun f as h hv hs => hn.1 _ _ _ hv hs)
      hwpv
      (fun _ r h => h.2.1)
      ?_
  · rw [Heap.LetValue.wp_congr_env (ρ₂ := ρh) (fun y hy => (hfvv y hy).2)] at hstep
    exact Heap.LetValue.wp_oproj_fact hstep
  intro tr' pr r σ' ⟨hfp, hty', hk⟩ hrty hkept hinv' hfh
  refine ⟨hrty, ?_⟩
  have hkeep
      : ∀ q b,
        q ≠ x → q ∉ gs.ids → (∃ i, Γ'' q = some i ∧ i.IsRef) → ρh q = some (.ptr b)
          → ∀ rc c,
            σ.heap b = some ⟨rc, .ctor c⟩
              → ∃ rc' c', σ'.heap b = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs := by
    intro q b hqx hqg ⟨i, hi, hir⟩ hqb rc c hbc
    have hm : i.mode ≠ .nonref ∧ i.mode ≠ .token := by
      unfold VarInfo.IsRef at hir; split at hir <;> simp_all
    refine hkept q i b rc c ?_ hm.1 hm.2 (by rw [(hX.ag q hqg).2]; exact hqb) hbc
    rw [RcCtx.set_ne _ _ hqx, RcCtx.withGhosts_of_not_mem hqg]
    exact hi
  refine ih
    ⟨gs, ρpg.set x pr, ρhg.set x r,
      hX.lift (ρp' := ρp.set x pr) (ρh' := ρh.set x r) hc hxs hinv'
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [Impure.ValEnv.set_ne _ _ hyx, Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx,
              Heap.ValEnv.set_ne _ _ hyx]
            exact hX.ag y hy)
        (fun g hg => by
          have hgx : g ≠ x := fun h => hxg (h ▸ hg)
          exact ⟨Impure.ValEnv.set_ne _ _ hgx, Heap.ValEnv.set_ne _ _ hgx⟩)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; exact hxV
          · obtain ⟨j, hj⟩ := hdom'' y hyx hy; exact hX.domV y (by simp [hj]))
        (fun y i n e ps hy hm p hp => by
          obtain ⟨jp, hjp, -⟩ := hwf y i n e ps hy hm p hp
          by_cases hpx : p = x
          · subst hpx; exact hxV
          · obtain ⟨j, hj⟩ := hdom'' p hpx (by simp [hjp]); exact hX.domV p (by simp [hj]))
        (by simp)
        (fun t ht => by
          cases h : Γ'' t with
          | none => rfl
          | some _ =>
            obtain ⟨j, hj⟩ := hdom'' t (htokx t ht) (by simp [h])
            rw [(hX.tokV t ht).2] at hj
            cases hj)
        (fun t ti hti =>
          have htx := htokx t (by simp [hti])
          ⟨Impure.ValEnv.set_ne _ _ htx, Heap.ValEnv.set_ne _ _ htx⟩)
        (fun t ti f hti hf =>
          let ⟨_, hfb⟩ := (hX.toks t ti hti).flagVal hf
          have hfx := hvalx f (by simp [hfb.1])
          ⟨Impure.ValEnv.set_ne _ _ hfx, Heap.ValEnv.set_ne _ _ hfx⟩)
        (fun y q k' hf => ?_)
        (fun y b hyb => by
          have hyx : y ≠ x := by rintro rfl; simp at hyb
          rw [TokCtx.bindLet_bools_ne _ _ hyx] at hyb
          obtain ⟨h1, h2⟩ := hX.bools y b hyb
          exact ⟨by rw [Impure.ValEnv.set_ne _ _ hyx]; exact h1,
            by rw [Heap.ValEnv.set_ne _ _ hyx]; exact h2⟩)
        (fun y hyp => by
          have hyx : y ≠ x := by rintro rfl; simp at hyp
          rw [TokCtx.bindLet_ptrs_ne _ _ hyx] at hyp
          obtain ⟨a, ha⟩ := hX.ptrs y hyp
          exact ⟨a, by rw [Heap.ValEnv.set_ne _ _ hyx]; exact ha⟩)⟩
    (fun z hz => by
      have hzx : z ≠ x := fun h => hnd.1 (h ▸ hz)
      rw [Impure.ValEnv.set_ne _ _ hzx]; exact hb.2 z hz)
    hnd.2 hn.2
    (fun z hz => if hzx : z = x then hzx ▸ hxV else hfv z (.inr ⟨hzx, hz⟩))
    hbV.2 (hj.set hb.1) hr hk
  · by_cases hyx : y = x
    · subst hyx
      rw [TokCtx.bindLet_flds_self] at hf
      cases v <;> simp only [Option.some.injEq, reduceCtorEq] at hf
      rename_i i q h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
      have hpq := hfp i q h' rfl
      have hqx : q ≠ y := hvalx q (by cases hq : ρp q <;> simp [hq] at hpq ⊢)
      obtain ⟨jq, hjq, -⟩ := LetTyped.oproj_inv hlet
      have hfq0 := hfh i q h' rfl
      have hqptr : ∃ b, ρh q = some (.ptr b) := by
        cases hq : ρh q with
        | none => rw [hq] at hfq0; cases hfq0
        | some v =>
          cases v with
          | ptr b => exact ⟨b, rfl⟩
          | box _ | scalar _ => rw [hq] at hfq0; simp [Heap.State.ctorOf?] at hfq0
      refine ⟨
        by simp,
        by rw [Impure.ValEnv.set_ne _ _ hqx]; cases hq : ρp q <;> simp [hq] at hpq ⊢,
        fun _ => by rw [Heap.ValEnv.set_ne _ _ hqx]; exact hqptr,
        fun hcond b hqb => ?_
      ⟩
      rw [Heap.ValEnv.set_ne _ _ hqx] at hqb
      have hfq := hfh i q h' rfl
      rw [hqb] at hfq
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hfq
      obtain ⟨c, hcb, hci⟩ := hfq
      obtain ⟨rc, hbc⟩ : ∃ rc, σ.heap b = some ⟨rc, .ctor c⟩ := by
        simp only [Heap.State.ctorOf?] at hcb
        split at hcb
        · rename_i rc c' hh; cases hcb; exact ⟨rc, hh⟩
        · cases hcb
      have hcond' : ∃ i, Γ'' q = some i ∧ i.IsRef := by
        rcases hcond with h | h
        · exact h
        · simp only [TokCtx.bindLet_toks] at h
          rw [(hX.tokV q h).2] at hjq
          cases hjq
      obtain ⟨rc', c', hbc', hobjs⟩ :=
        hkeep q b hqx (hX.not_ghost (hfv q (.inl rfl))) hcond' hqb rc c hbc
      refine ⟨rc', c', hbc', by rw [hobjs, hci]; simp, ?_⟩
      rw [Impure.ValEnv.set_ne _ _ hqx]
      simpa using hpq
    · rw [TokCtx.bindLet_flds_ne _ _ hyx] at hf
      have hfo := hX.flds y q k' hf
      have hqx := hvalx q hfo.2.1
      refine hX.carry hc hxs hinv' hfo
        ⟨Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx⟩
        (by rw [Impure.ValEnv.set_ne _ _ hqx]; exact id)
        (by rw [Impure.ValEnv.set_ne _ _ hqx])
        (Heap.ValEnv.set_ne _ _ hqx)
        (fun i'' hi'' => let ⟨i, hi, _⟩ := hW q i'' (by rw [RcCtx.set_ne _ _ hqx]; exact hi''); ⟨i, hi⟩)
        (fun i'' hi'' hir'' => by
          obtain ⟨i, hi, hle⟩ := hW q i'' (by rw [RcCtx.set_ne _ _ hqx]; exact hi'')
          exact ⟨i, hi, hle.isRef_or_nonref hir''⟩)
        (by simp)
        fun i'' b rc c hi'' hir'' hqb hbc =>
          have hqg : q ∉ gs.ids :=
            let ⟨_, hi, _⟩ := hW q i'' (by rw [RcCtx.set_ne _ _ hqx]; exact hi'')
            hX.ctx_not_ghost hi
          hkeep q b hqx hqg ⟨i'', hi'', hir''⟩ hqb rc c hbc

private theorem RcCtx.bindParams_withGhosts {backs : FVarId → List FVarId} {gs : List FVarId}
    : ∀ {ps : List (Param .impure)} {Γ : RcCtx},
      (∀ p ∈ ps, p.fvarId ∉ gs)
        → (Γ.withGhosts gs).bindParams backs ps = (Γ.bindParams backs ps).withGhosts gs
  | [], _, _ => rfl
  | p :: ps, Γ, h => by
    simp only [RcCtx.bindParams, RcCtx.bind_withGhosts (h p (by simp))]
    exact RcCtx.bindParams_withGhosts fun q hq => h q (by simp [hq])

theorem sim_letValuesTok
    (hcs : ∀ c, consts c → S.params c = some #[])
    {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}
    {Γ Γ₁ Γ₂ : RcCtx} {X : TokCtx} {ps : Array (Param .impure)} {f : Name}
    {as : Array (Arg .impure)} {k : Code .impure} {h} {rl : ResultLayout}
    {fps : Array (Param .impure)}
    (hps : ∀ p ∈ ps.toList, Γ p.fvarId = none ∧ X.toks p.fvarId = none ∧ p.borrow = false)
    (hnd_ps : (ps.toList.map (·.fvarId)).Nodup)
    (hrl : S.resultLayout f = some rl) (hpos : 0 < rl.numObjs)
    (hty : ps.toList.map (·.type) = rl.types.toList)
    (hne : as ≠ #[]) (hder : borrowedDerived f = none) (hfps : S.params f = some fps)
    (hsz : fps.size = as.size) (hfit : ArgsFit Γ fps.toList as.toList)
    (hcons : Γ.consumeArgsWith fps.toList as.toList = some Γ₁)
    (hwf₁ : Γ₁.WF) (hbl : BorrowArgsLive Γ₁ fps.toList as.toList)
    (hd : (Γ₁.unexcl.bindParams (fun _ => []) ps.toList).DropsTo Γ₂) (hwf₂ : Γ₂.WF)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ₂ (X.bindParams ps.toList) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.letValues ps f as k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_append] at hb hnd hbV
  rw [List.nodup_append] at hnd
  let .letValues (vs := pvs) Kpv hpeval hcall hk := hwp
  have hpsV : ∀ p ∈ ps.toList, p.fvarId ∈ V := fun p hp =>
    hbV p.fvarId (.inl (List.mem_map_of_mem hp))
  have hps_ng : ∀ p ∈ ps.toList, p.fvarId ∉ gs.ids := fun p hp => hX.not_ghost (hpsV p hp)
  have hps_fresh : ∀ p ∈ ps.toList, ρp p.fvarId = none := fun p hp =>
    hb p.fvarId (.inl (List.mem_map_of_mem hp))
  have hgΓ : ∀ g ∈ gs.ids, Γ g = none := fun g hg => hX.ghost_none hg
  have hag_as : ∀ y, Arg.fvar y ∈ as.toList → y ∉ gs.ids := fun y hy =>
    hX.not_ghost (hfv y (.inl (Array.mem_toList_iff.1 hy)))
  have hpeval_g : ρpg.evalArgs as = some pvs := by
    rw [Impure.ValEnv.evalArgs_congr fun y hy => (hX.val_g (hfv y (.inl hy))).1]
    exact hpeval
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hcons_g : (Γ.withGhosts gs.ids).consumeArgsWith fps.toList as.toList = some (Γ₁.withGhosts gs.ids) := by
    rw [RcCtx.consumeArgsWith_withGhosts hag_as, hcons]; rfl
  have hd_g : ((Γ₁.withGhosts gs.ids).unexcl.bindParams (fun _ => []) ps.toList).DropsTo
      (Γ₂.withGhosts gs.ids) := by
    rw [RcCtx.unexcl_withGhosts, RcCtx.bindParams_withGhosts hps_ng]
    exact hd.withGhosts
  have hps_g : ∀ p ∈ ps.toList, (Γ.withGhosts gs.ids) p.fvarId = none ∧ p.borrow = false :=
    fun p hp => ⟨by rw [RcCtx.withGhosts_of_not_mem (hps_ng p hp)]; exact (hps p hp).1, (hps p hp).2.2⟩
  obtain ⟨vs, hheval_g, hvcall⟩ :=
    letValues_step hcs (hX.inv.rebase hxs) hps_g hnd_ps hrl hpos hty hne hder hfps hsz
      (hfit.withGhosts hgΓ) hcons_g hwf₁.withGhosts hbl.withGhosts hd_g hwf₂.withGhosts
      hpeval_g hcall (Khv := fun t' rvs σ' => Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh
        (ρh.bindAll ps.toList rvs) t' Qh k σ')
      (fun tr' prvs rvs σ' hKpv hplen hrlen hkept hinv' => by
    have hW₁ : Weak Γ Γ₁ := consumeArgsWith_weak hcons
    have hWu : Weak Γ Γ₁.unexcl := hW₁.trans Γ₁.weak_unexcl
    have hW2 : ∀ y j, y ∉ ps.toList.map (·.fvarId) → Γ₂ y = some j →
        ∃ i, Γ₁.unexcl y = some i ∧ InfoLe i j := by
      intro y j hyn hy
      obtain ⟨i, hi, hle⟩ := hd.weak y j hy
      rw [RcCtx.bindParams_not_mem hyn] at hi
      exact ⟨i, hi, hle⟩
    have hdom2 : ∀ y, y ∉ ps.toList.map (·.fvarId) → (Γ₂ y).isSome → ∃ i, Γ y = some i := by
      intro y hyn hy
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨i₁, hi₁, -⟩ := hW2 y j hyn hj
      obtain ⟨i, hi, -⟩ := hWu y i₁ hi₁
      exact ⟨i, hi⟩
    have htok_not_ps : ∀ t, (X.toks t).isSome → t ∉ ps.toList.map (·.fvarId) := fun t ht hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      rw [(hps p hp).2.1] at ht; simp at ht
    have hval_not_ps : ∀ y, (ρp y).isSome → y ∉ ps.toList.map (·.fvarId) := fun y hy hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      rw [hps_fresh p hp] at hy; simp at hy
    have hkeep : ∀ q b, q ∉ ps.toList.map (·.fvarId) → q ∉ gs.ids →
        (∃ i, Γ₂ q = some i ∧ i.IsRef) → ρh q = some (.ptr b) →
        ∀ rc c, σ.heap b = some ⟨rc, .ctor c⟩ →
          ∃ rc' c', σ'.heap b = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs := by
      intro q b hqn hqg ⟨i', hi', hir'⟩ hqb rc c hbc
      obtain ⟨i₁, hi₁, hle⟩ := hW2 q i' hqn hi'
      rcases hle.isRef_or_nonref hir' with hir₁ | hn₁
      · have hm : i₁.mode ≠ .nonref ∧ i₁.mode ≠ .token := by
          unfold VarInfo.IsRef at hir₁; split at hir₁ <;> simp_all
        refine hkept q i₁ b rc c ?_ hm.1 hm.2 (by rw [(hX.ag q hqg).2]; exact hqb) hbc
        rw [RcCtx.unexcl_withGhosts, RcCtx.withGhosts_of_not_mem hqg]; exact hi₁
      · obtain ⟨i₀, hi₀, hle₀⟩ := hWu q i₁ hi₁
        have hn₀ : i₀.mode = .nonref := by
          rcases i₀ with ⟨m₀, _, _⟩; rcases i₁ with ⟨m₁, _, _⟩
          simp only at hn₁; subst hn₁; cases m₀ <;> simp_all [InfoLe]
        have hnr := hX.inv.frame.nonref_noptr (hX.ctx_g hi₀) hn₀ b
        rw [(hX.ag q hqg).2] at hnr
        exact absurd hqb hnr
    refine ih
      ⟨gs, ρpg.bindAll ps.toList prvs, ρhg.bindAll ps.toList rvs,
        hX.lift (ρp' := ρp.bindAll ps.toList prvs) (ρh' := ρh.bindAll ps.toList rvs) hc hxs hinv'
          (fun y hy => ⟨
            Impure.ValEnv.bindAll_agree (by simpa using hplen) (fun _ => (hX.ag y hy).1),
            Heap.ValEnv.bindAll_agree (by simpa using hrlen) (fun _ => (hX.ag y hy).2)
          ⟩)
          (fun g hg => by
            have hgn : g ∉ ps.toList.map (·.fvarId) := fun hm => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hps_ng p hp hg
            exact ⟨Impure.ValEnv.bindAll_apply_of_not_mem hgn prvs, Heap.ValEnv.bindAll_apply_of_not_mem hgn rvs⟩)
          (fun y hy => by
            by_cases hyn : y ∈ ps.toList.map (·.fvarId)
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hyn; exact hpsV p hp
            · obtain ⟨i, hi⟩ := hdom2 y hyn hy; exact hX.domV y (by simp [hi]))
          (fun y i n e qs hy hm p hp => by
            obtain ⟨jp, hjp, -⟩ := hwf₂ y i n e qs hy hm p hp
            by_cases hpn : p ∈ ps.toList.map (·.fvarId)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpn; exact hpsV q hq
            · obtain ⟨i₀, hi₀⟩ := hdom2 p hpn (by simp [hjp]); exact hX.domV p (by simp [hi₀]))
          (TokCtx.bindParams_toks_eq X ps.toList)
          (fun t ht => by
            cases hΓt : Γ₂ t with
            | none => rfl
            | some _ =>
              obtain ⟨i, hi⟩ := hdom2 t (htok_not_ps t ht) (by simp [hΓt])
              rw [(hX.tokV t ht).2] at hi; cases hi)
          (fun t ti hti =>
            have htn := htok_not_ps t (by simp [hti])
            ⟨Impure.ValEnv.bindAll_apply_of_not_mem htn prvs, Heap.ValEnv.bindAll_apply_of_not_mem htn rvs⟩)
          (fun t ti fl hti hfl =>
            let ⟨_, hfb⟩ := (hX.toks t ti hti).flagVal hfl
            have hfn := hval_not_ps fl (by simp [hfb.1])
            ⟨Impure.ValEnv.bindAll_apply_of_not_mem hfn prvs, Heap.ValEnv.bindAll_apply_of_not_mem hfn rvs⟩)
          (fun y q idx hf => by
            rw [TokCtx.bindParams_flds] at hf
            split at hf
            · cases hf
            · rename_i hyn
              have hfo := hX.flds y q idx hf
              have hqn := hval_not_ps q hfo.2.1
              refine hX.carry hc hxs hinv' hfo
                ⟨Impure.ValEnv.bindAll_apply_of_not_mem hyn prvs, Heap.ValEnv.bindAll_apply_of_not_mem hyn rvs⟩
                (by rw [Impure.ValEnv.bindAll_apply_of_not_mem hqn]; exact id)
                (by rw [Impure.ValEnv.bindAll_apply_of_not_mem hqn])
                (Heap.ValEnv.bindAll_apply_of_not_mem hqn rvs)
                (fun i'' hi'' => let ⟨i, hi⟩ := hdom2 q hqn (by simp [hi'']); ⟨i, hi⟩)
                (fun i'' hi'' hir'' => by
                  obtain ⟨i₁, hi₁, hle₁⟩ := hW2 q i'' hqn hi''
                  obtain ⟨i₀, hi₀, hle₀⟩ := hWu q i₁ hi₁
                  exact ⟨i₀, hi₀, (hle₀.trans hle₁).isRef_or_nonref hir''⟩)
                (by rw [TokCtx.bindParams_toks_eq]; exact id)
                fun i'' b rc c hi'' hir'' hqb hbc =>
                  have hqg : q ∉ gs.ids :=
                    let ⟨_, hi⟩ := hdom2 q hqn (by simp [hi'']); hX.ctx_not_ghost hi
                  hkeep q b hqn hqg ⟨i'', hi'', hir''⟩ hqb rc c hbc)
          (fun y b hyb => by
            rw [TokCtx.bindParams_bools] at hyb
            split at hyb
            · cases hyb
            · rename_i hyn
              obtain ⟨h1, h2⟩ := hX.bools y b hyb
              exact ⟨by rw [Impure.ValEnv.bindAll_apply_of_not_mem hyn]; exact h1,
                by rw [Heap.ValEnv.bindAll_apply_of_not_mem hyn]; exact h2⟩)
          (fun y hyp => by
            rw [TokCtx.bindParams_ptrs] at hyp
            split at hyp
            · cases hyp
            · rename_i hyn
              obtain ⟨a, ha⟩ := hX.ptrs y hyp
              exact ⟨a, by rw [Heap.ValEnv.bindAll_apply_of_not_mem hyn]; exact ha⟩)⟩
      (fun z hz => by
        have hzn : z ∉ ps.toList.map (·.fvarId) := fun hm => hnd.2.2 z hm z hz rfl
        rw [Impure.ValEnv.bindAll_apply_of_not_mem hzn]
        exact hb z (.inr hz))
      hnd.2.1 hn.2
      (fun z hz => by
        by_cases hzn : z ∈ ps.toList.map (·.fvarId)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hzn; exact hpsV p hp
        · exact hfv z (.inr ⟨hzn, hz⟩))
      (fun z hz => hbV z (.inr hz))
      (hj.bindAll hps_fresh hnd_ps (by simpa using hplen) (by simpa using hrlen))
      hr (hk tr' prvs hKpv))
  have hheval : ρh.evalArgs as = some vs := by
    rw [← Heap.ValEnv.evalArgs_congr fun y hy => (hX.val_g (hfv y (.inl hy))).2]
    exact hheval_g
  exact .letValues _ hheval hvcall fun _ _ _ hw => hw

end

end Lean.Compiler.LCNF.Sem
