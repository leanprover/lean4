module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimShared
import all Lean.Compiler.LCNF.Basic

/-! The simulation of join point declarations and of jumps to ordinary join points. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Impure.ValEnv.bindAll_congr_at {ρ₁ ρ₂ : Impure.ValEnv} {y : FVarId} (h : ρ₁ y = ρ₂ y)
    : ∀ (ps : List (Param .impure)) (vs : List Impure.Val), ρ₁.bindAll ps vs y = ρ₂.bindAll ps vs y
  | [], _ => h
  | _ :: _, [] => h
  | p :: ps, v :: vs => by
    simp only [Impure.ValEnv.bindAll]
    refine @Impure.ValEnv.bindAll_congr_at (ρ₁.set p.fvarId v) (ρ₂.set p.fvarId v) y ?_ ps vs
    by_cases hyp : y = p.fvarId
    · subst hyp; simp
    · rw [Impure.ValEnv.set_ne _ _ hyp, Impure.ValEnv.set_ne _ _ hyp]; exact h

theorem Heap.ValEnv.bindAll_congr_at {ρ₁ ρ₂ : Heap.ValEnv} {y : FVarId} (h : ρ₁ y = ρ₂ y)
    : ∀ (ps : List (Param .impure)) (vs : List Heap.Val), ρ₁.bindAll ps vs y = ρ₂.bindAll ps vs y
  | [], _ => h
  | _ :: _, [] => h
  | p :: ps, v :: vs => by
    simp only [Heap.ValEnv.bindAll]
    refine @Heap.ValEnv.bindAll_congr_at (ρ₁.set p.fvarId v) (ρ₂.set p.fvarId v) y ?_ ps vs
    by_cases hyp : y = p.fvarId
    · subst hyp; simp
    · rw [Heap.ValEnv.set_ne _ _ hyp, Heap.ValEnv.set_ne _ _ hyp]; exact h

theorem RcCtx.bindParams_withGhosts {gs : List FVarId} {backs : FVarId → List FVarId}
    : ∀ {Γ : RcCtx} {ps : List (Param .impure)},
      (∀ p ∈ ps, p.fvarId ∉ gs)
        → (Γ.withGhosts gs).bindParams backs ps = (Γ.bindParams backs ps).withGhosts gs
  | _, [], _ => rfl
  | Γ, p :: ps, h => by
    simp_all [RcCtx.bindParams, RcCtx.bind_withGhosts, RcCtx.bindParams_withGhosts]

theorem RcCtx.BackedBy.withGhosts
    {Γ : RcCtx} {gs : List FVarId} {ps : List FVarId} {x : FVarId}
    (hng : ∀ y i, Γ y = some i → y ∉ gs) (h : Γ.BackedBy ps x)
    : (Γ.withGhosts gs).BackedBy ps x := by
  induction h with
  | mem hm => exact .mem hm
  | nonref hx hm => exact .nonref (by rw [RcCtx.withGhosts_of_not_mem (hng _ _ hx)]; exact hx) hm
  | persistent hx hm =>
    exact .persistent (by rw [RcCtx.withGhosts_of_not_mem (hng _ _ hx)]; exact hx) hm
  | obj hx hm _ ih => exact .obj (by rw [RcCtx.withGhosts_of_not_mem (hng _ _ hx)]; exact hx) hm ih

theorem BorrowArgsBacked.withGhosts
    {Γ : RcCtx} {gs : List FVarId} {backs : FVarId → List FVarId}
    (hng : ∀ y i, Γ y = some i → y ∉ gs)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsBacked Γ backs ps as → BorrowArgsBacked (Γ.withGhosts gs) backs ps as
  | p :: ps, a :: as, ⟨h₁, h₂⟩ => by
    refine ⟨fun hb => ?_, BorrowArgsBacked.withGhosts hng h₂⟩
    cases a with
    | fvar x => exact (h₁ hb).withGhosts hng
    | _ => trivial
  | [], _, _
  | _ :: _, [], _ =>
    trivial

theorem ghostEnv_of_mem
    {α : Type} {gs : List FVarId} {ρg ρ : FVarId → Option α} {y : FVarId} (h : y ∈ gs)
    : ghostEnv gs ρg ρ y = ρg y := by
  simp [ghostEnv, h]

theorem ghostEnv_of_not_mem
    {α : Type} {gs : List FVarId} {ρg ρ : FVarId → Option α} {y : FVarId} (h : y ∉ gs)
    : ghostEnv gs ρg ρ y = ρ y := by
  simp [ghostEnv, h]

/-- The value of a variable after binding parameters: unchanged, or that of its last parameter. -/
theorem RcCtx.bindParams_apply {backs : FVarId → List FVarId}
    : ∀ {Γ : RcCtx} {ps : List (Param .impure)} (y : FVarId),
      Γ.bindParams backs ps y = Γ y
        ∨ ∃ p ∈ ps, y = p.fvarId ∧ Γ.bindParams backs ps y = some (RcCtx.paramInfo backs p)
  | _, [], _ => .inl rfl
  | Γ, p :: ps, y => by
    simp only [RcCtx.bindParams]
    rcases RcCtx.bindParams_apply
        (Γ :=
          Γ.bind p.fvarId p.type
            (if p.borrow then .obj 0 false (some (backs p.fvarId)) else .obj 1 false none))
        (ps := ps) y
      with h | ⟨q, hq, hyq, h⟩
    · rw [h]
      by_cases hyp : y = p.fvarId
      · simp_all [RcCtx.bind, RcCtx.paramInfo, RcCtx.paramMode]
      · exact .inl (by rw [RcCtx.bind, RcCtx.set_ne _ _ hyp])
    · exact .inr ⟨q, by simp [hq], hyq, h⟩

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {V : List FVarId} {J : RcJCtxTok}

theorem TokInfoOk.valSome
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg : RcCtx} {gs : Ghosts}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv} {t : FVarId} {ti : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti)
    : (ρp t).isSome := by
  rcases h with ⟨-, -, -, c, pc, hpv, -⟩ | ⟨-, -, -, hpe, -⟩
  · simp [hpv]
  · simp [hpe]

theorem SimInvTokG.valSome
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {gs : Ghosts} {Γ : RcCtx} {X : TokCtx}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x : FVarId} (hx : (Γ x).isSome ∨ (X.toks x).isSome)
    : (ρp x).isSome := by
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hx
    rw [← (hX.ag x (hX.ctx_not_ghost hi)).1]
    by_cases ht : i.mode = .token
    · obtain ⟨_, _, h, -⟩ := (VarOk_token ht).1 (hX.inv.frame.vars x i (hX.ctx_g hi)); simp [h]
    · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hX.inv.frame.vars x i (hX.ctx_g hi)); simp [hf.hp]
  · obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 hx
    exact (hX.toks x ti hti).valSome

theorem sim_jpTok
    {rl? : Option ResultLayout}
    {Γ : RcCtx} {X : TokCtx} {decl : FunDecl .impure} {k : Code .impure}
    (ji : JInfoTok)
    (hJ : J decl.fvarId = none) (hps : ji.params = decl.params)
    (hsub : ∀ y, (ji.ctx y).isSome → (Γ y).isSome)
    (hsubT : ∀ t, (ji.toks t).isSome → (X.toks t).isSome) (hwf : ji.WF)
    (ihb : SimGoalTok S consts G Init Δp retTy rl? V J ji.bodyCtx ji.bodyTokCtx decl.value)
    (ihk : SimGoalTok S consts G Init Δp retTy rl? V
      (fun i => if i = decl.fvarId then some ji else J i)
      Γ X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.jp decl k) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  rcases decl with ⟨j, bn, ps, ty, body⟩
  simp only [FunDecl.fvarId, FunDecl.params, FunDecl.value] at hJ hps ihb ihk
  simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append, List.nodup_cons,
      List.nodup_append]
    at hb hnd hbV
  replace hn := hn.2
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  intro JjH hJjH
  have hpsnd : (ps.toList.map (·.fvarId)).Nodup := hnd.2.1.1
  have hρps : ∀ p ∈ ps.toList, ρp p.fvarId = none := fun p hp =>
    hb p.fvarId (.inr (.inl (.inl (List.mem_map_of_mem hp))))
  have hnotp : ∀ x, (ρp x).isSome → x ∉ ps.toList.map (·.fvarId) := fun x hx hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rw [hρps p hp] at hx
    cases hx
  let JjP : Impure.Trace → List Impure.Val → Prop := fun tr' pvs =>
    ∀ vs σ',
      pvs.length = ps.size → vs.length = ps.size
        → (Impure.Val.HasTys ps.toList pvs
          → Heap.Val.HasTys ps.toList vs
            ∧ SimInvTok S consts G Init σ₀ R E V σ' ji.bodyCtx ji.bodyTokCtx
              (ρp.bindAll ps.toList pvs) (ρh.bindAll ps.toList vs))
        → JjH tr' vs σ'
  have hJjP
      : ∀ tr' vs,
        vs.length = ps.size → Impure.Val.HasTys ps.toList vs
          → Impure.Code.Wp S Δp (Jp.set j JjP) (ρp.bindAll ps.toList vs) tr' Qp body
          → JjP tr' vs := by
    intro tr' pvs hlen htys hwb vs σ' _ hlenv hframe
    obtain ⟨hhtys, hinv'⟩ := hframe htys
    refine hJjH tr' vs σ' hlenv hhtys
      (ihb hinv'
        (fun z hz => ?_)
        hnd.2.1.2.1 hn.1
        (fun z hz => ?_)
        (fun z hz => hbV z (.inr (.inl (.inr hz))))
        (fun i jiI hI => ?_)
        hr hwb)
    · have hzp : z ∉ ps.toList.map (·.fvarId) := fun hm => hnd.2.1.2.2 z hm z hz rfl
      rw [Impure.ValEnv.bindAll_apply_of_not_mem hzp]
      exact hb z (.inr (.inl (.inr hz)))
    · by_cases hzp : z ∈ ps.toList.map (·.fvarId)
      · exact hbV z (.inr (.inl (.inl hzp)))
      · exact hfv z (.inl ⟨hzp, hz⟩)
    · have hij : i ≠ j := by rintro rfl; rw [hJ] at hI; cases hI
      obtain ⟨hwfI, hndI, hpVI, ρp', ρh', hag, hJI⟩ := hj i jiI hI
      refine ⟨hwfI, hndI, hpVI, ρp', ρh', fun x hx => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hag x hx
        have hxp := hnotp x h1
        rw [Impure.ValEnv.bindAll_apply_of_not_mem hxp, Heap.ValEnv.bindAll_apply_of_not_mem hxp]
        exact ⟨h1, h2, h3⟩
      · simpa [Impure.JEnv.set_ne _ _ hij, Heap.JEnv.set_ne _ _ hij] using hJI
  obtain ⟨gs, ρpg, ρhg, hX'⟩ := hX
  refine ihk ⟨gs, ρpg, ρhg, hX'⟩
    (fun z hz => hb z (.inr (.inr hz)))
    hnd.2.2.1 hn.2
    (fun z hz => hfv z (.inr hz))
    (fun z hz => hbV z (.inr (.inr hz)))
    (fun i jiI hI => ?_)
    hr (hwp JjP hJjP)
  by_cases hij : i = j
  · subst hij
    simp only [↓ reduceIte, Option.some.injEq] at hI
    subst hI
    refine ⟨
      hwf,
      hps ▸ hpsnd,
      fun p hp => hbV p.fvarId (.inr (.inl (.inl (List.mem_map_of_mem (hps ▸ hp))))),
      ρp,
      ρh,
      fun x hx => ⟨?_, rfl, rfl⟩,
      ?_
    ⟩
    · rcases hx with hx | hx
      · exact hX'.valSome (.inl (hsub x hx))
      · exact hX'.valSome (.inr (hsubT x hx))
    · intro tr' pvs vs σ' hlp hlv hJp hframe
      simp only [Impure.JEnv.set_same, Heap.JEnv.set_same] at hJp ⊢
      rw [hps] at hlp hlv hframe
      exact hJp vs σ' hlp hlv hframe
  · simp only [hij, ↓ reduceIte] at hI
    obtain ⟨hwfI, hndI, hpVI, ρp', ρh', hag, hJI⟩ := hj i jiI hI
    exact ⟨
      hwfI,
      hndI,
      hpVI,
      ρp',
      ρh',
      hag,
      by simpa [Impure.JEnv.set_ne _ _ hij, Heap.JEnv.set_ne _ _ hij] using hJI
    ⟩

theorem sim_jpDeadTok
    {rl? : Option ResultLayout}
    {Γ : RcCtx} {X : TokCtx} {decl : FunDecl .impure} {k : Code .impure}
    (hJ : J decl.fvarId = none) (ihk : SimGoalTok S consts G Init Δp retTy rl? V J Γ X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.jp decl k) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  rcases decl with ⟨j, bn, ps, ty, body⟩
  simp only [FunDecl.fvarId] at hJ
  simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append, List.nodup_cons,
      List.nodup_append]
    at hb hnd hbV
  replace hn := hn.2
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  intro JjH _
  refine ihk hX
    (fun z hz => hb z (.inr (.inr hz)))
    hnd.2.2.1 hn.2
    (fun z hz => hfv z (.inr hz))
    (fun z hz => hbV z (.inr (.inr hz)))
    (fun i jiI hI => ?_)
    hr (hwp (fun _ _ => True) (fun _ _ _ _ _ => trivial))
  have hij : i ≠ j := by rintro rfl; rw [hJ] at hI; cases hI
  obtain ⟨hwfI, hndI, hpVI, ρp', ρh', hag, hJI⟩ := hj i jiI hI
  exact ⟨
    hwfI,
    hndI,
    hpVI,
    ρp',
    ρh',
    hag,
    by simpa [Impure.JEnv.set_ne _ _ hij, Heap.JEnv.set_ne _ _ hij] using hJI
  ⟩

theorem sim_jmpTok
    {rl? : Option ResultLayout}
    {Γ Γ₁ : RcCtx} {X : TokCtx} {j : FVarId} {as : Array (Arg .impure)} {ji : JInfoTok}
    (hji : J j = some ji) (hkind : ji.kind = .normal) (hlen : ji.params.size = as.size)
    (hfit : ArgsFit Γ ji.params.toList as.toList)
    (hcons : Γ.consumeArgsWith ji.params.toList as.toList = some Γ₁)
    (hbb : BorrowArgsBacked Γ₁ ji.backs ji.params.toList as.toList) (hd : Γ₁.DropsTo ji.ctx)
    (hJT : X.JumpsTo ji)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.jmp j as) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs₀, ρpg₀, ρhg₀, hX₀⟩ := hX
  obtain ⟨hwfji, hndps, hpV, ρp', ρh', hag, hJX⟩ := hj j ji hji
  obtain ⟨hwfc, hpfresh, hbk, -, htokw, hfldw, hfldp⟩ := hwfji
  have hpsl : ji.params.toList.length = as.toList.length := by simpa using hlen
  let PS := ji.params.toList.map (·.fvarId)
  let X₁ : TokCtx := {
    toks := ji.toks
    flds := fun y =>
      match ji.flds y with
      | some (q, k) => if q ∈ PS then none else some (q, k)
      | none => none
  }
  have hXd : X.DropsTo X₁ := by
    refine ⟨hJT.1, fun y f hf => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    obtain ⟨q, k⟩ := f
    cases hjf : ji.flds y with
    | none => simp [X₁, hjf] at hf
    | some qk =>
      obtain ⟨q', k'⟩ := qk
      simp only [X₁, hjf] at hf
      split at hf
      · cases hf
      · rename_i hqp
        cases hf
        exact hJT.2 y q k hjf hqp
  have hX := hX₀.weakenP (Weak.refl Γ) hX₀.ptrWF hX₀.backV hXd
  generalize Ghosts.keep X₁ gs₀ = gs at hX
  generalize ghostEnv gs.ids ρpg₀ ρp = ρpg at hX
  generalize ghostEnv gs.ids ρhg₀ ρh = ρhg at hX
  have hW₁ : Weak Γ Γ₁ := consumeArgsWith_weak hcons
  have hWj : Weak Γ ji.ctx := hW₁.trans hd.weak
  have hngj : ∀ y i, ji.ctx y = some i → y ∉ gs.ids := fun y i hy =>
    hX.not_ghost (hX.domV y (hWj.isSome (by simp [hy])))
  have hng₁ : ∀ y i, Γ₁ y = some i → y ∉ gs.ids := fun y i hy =>
    hX.not_ghost (hX.domV y (hW₁.isSome (by simp [hy])))
  have hpng : ∀ p ∈ ji.params.toList, p.fvarId ∉ gs.ids := fun p hp => hX.not_ghost (hpV p hp)
  have hargV : ∀ y, Arg.fvar y ∈ as → y ∈ V := fun y hy => hfv y hy
  have hgΓ : ∀ g ∈ gs.ids, Γ g = none := fun g hg => hX.ghost_none hg
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hinvR := hX.inv.rebase hxs
  let ρpJ : Impure.ValEnv := ghostEnv gs.ids ρpg ρp'
  let ρhJ : Heap.ValEnv := ghostEnv gs.ids ρhg ρh'
  have hevp : Impure.ValEnv.evalArgs ρpg as = ρp.evalArgs as :=
    Impure.ValEnv.evalArgs_congr fun y hy => (hX.ag y (hX.not_ghost (hargV y hy))).1
  have hevh : Heap.ValEnv.evalArgs ρhg as = ρh.evalArgs as :=
    Heap.ValEnv.evalArgs_congr fun y hy => (hX.ag y (hX.not_ghost (hargV y hy))).2
  let .jmp (vs := pvs) hpv hJp := hwp
  obtain ⟨vs, hvs, hlp, hlv, hframe⟩ :=
    jmp_step (ρp' := ρpJ) (ρh' := ρhJ) hinvR.frame hlen (hfit.withGhosts hgΓ)
      (by rw [RcCtx.consumeArgsWith_withGhosts (ArgsFit.not_ghost hgΓ hfit hpsl), hcons]; rfl)
      (BorrowArgsBacked.withGhosts hng₁ hbb) hd.withGhosts hwfc.withGhosts hndps
      (fun p hp => by
        show (ji.ctx.withGhosts gs.ids) p.fvarId = none
        rw [RcCtx.withGhosts_of_not_mem (hpng p hp)]
        exact (hpfresh p hp).1)
      (fun p hp hbp q hq => by
        obtain ⟨jq, hjq, h1, h2⟩ := hbk p hp hbp q hq
        exact ⟨
          jq,
          by
            show (ji.ctx.withGhosts gs.ids) q = _
            rw [RcCtx.withGhosts_of_not_mem (hngj q jq hjq)]
            exact hjq,
          h1,
          h2
        ⟩)
      (fun x hx => by
        change ((ji.ctx.withGhosts gs.ids) x).isSome at hx
        by_cases hxg : x ∈ gs.ids
        · exact ⟨(ghostEnv_of_mem hxg).symm, (ghostEnv_of_mem hxg).symm⟩
        · rw [RcCtx.withGhosts_of_not_mem hxg] at hx
          obtain ⟨-, h2, h4⟩ := hag x (.inl hx)
          obtain ⟨e1, e2⟩ := hX.ag x hxg
          exact ⟨
            by show ρpg x = ghostEnv gs.ids ρpg ρp' x; rw [e1, h2, ghostEnv_of_not_mem hxg],
            by show ρhg x = ghostEnv gs.ids ρhg ρh' x; rw [e2, h4, ghostEnv_of_not_mem hxg]
          ⟩)
      (by rwa [hevp])
  simp only [heapWp_unfold, ← hevh, hvs]
  have hbody : ji.bodyCtx = ji.ctx.bindParams ji.backs ji.params.toList := by
    simp only [JInfoTok.bodyCtx, hkind]
  have hbodyTok : ji.bodyTokCtx = { toks := ji.toks, flds := ji.flds } := by
    simp only [JInfoTok.bodyTokCtx, hkind]
  refine hJX tr pvs vs σ hlp hlv hJp fun htys => ?_
  obtain ⟨hhtys, hF⟩ := hframe htys
  change FrameOk S σ _ ((ji.ctx.withGhosts gs.ids).bindParams ji.backs ji.params.toList) _ _ _
    at hF
  refine ⟨hhtys, gs, ρpJ.bindAll ji.params.toList pvs, ρhJ.bindAll ji.params.toList vs, ?_⟩
  rw [RcCtx.bindParams_withGhosts hpng] at hF
  have hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ
      ((ji.ctx.bindParams ji.backs ji.params.toList).withGhosts gs.ids)
      (ρpJ.bindAll ji.params.toList pvs) (ρhJ.bindAll ji.params.toList vs) :=
    ⟨hF, hinvR.foot, hinvR.glob, hinvR.pres⟩
  rw [hbody, hbodyTok]
  have hnotPS : ∀ y, (ji.ctx y).isSome ∨ (ji.toks y).isSome → y ∉ PS := fun y hy hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rcases hy with hy | hy
    · rw [(hpfresh p hp).1] at hy; cases hy
    · rw [(hpfresh p hp).2] at hy; cases hy
  have hagr
      : ∀ y,
        (ji.ctx y).isSome ∨ (ji.toks y).isSome
          → ρp'.bindAll ji.params.toList pvs y = ρp y
            ∧ ρh'.bindAll ji.params.toList vs y = ρh y := fun y hy => by
    rw [Impure.ValEnv.bindAll_apply_of_not_mem (hnotPS y hy),
      Heap.ValEnv.bindAll_apply_of_not_mem (hnotPS y hy)]
    obtain ⟨-, h2, h4⟩ := hag y hy
    exact ⟨h2.symm, h4.symm⟩
  refine hX.lift hc hxs hinv'
    (fun y hy => ⟨
      Impure.ValEnv.bindAll_congr_at (ghostEnv_of_not_mem hy) _ _,
      Heap.ValEnv.bindAll_congr_at (ghostEnv_of_not_mem hy) _ _
    ⟩)
    (fun g hg => ?_)
    (fun y hy => ?_)
    (fun y i n e ps hy hm p hp => ?_)
    rfl
    (fun t ht => ?_)
    (fun t ti hti => hagr t (.inr (Option.isSome_iff_exists.2 ⟨ti, hti⟩)))
    (fun t ti f hti hf => hagr f (.inl ((htokw t ti hti).2 f hf)))
    (fun y q k hf => ?_)
    (fun _ _ h => by cases h)
    (fun _ h => by cases h)
  · have hgp : g ∉ PS := fun hm => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hpng p hp hg
    rw [Impure.ValEnv.bindAll_apply_of_not_mem hgp, Heap.ValEnv.bindAll_apply_of_not_mem hgp]
    exact ⟨ghostEnv_of_mem hg, ghostEnv_of_mem hg⟩
  · rcases RcCtx.bindParams_apply (backs := ji.backs) (Γ := ji.ctx) (ps := ji.params.toList) y
      with h | ⟨p, hp, rfl, -⟩
    · rw [h] at hy; exact hX.domV y (hWj.isSome hy)
    · exact hpV p hp
  · rcases RcCtx.bindParams_apply (backs := ji.backs) (Γ := ji.ctx) (ps := ji.params.toList) y
      with h | ⟨p', hp', rfl, h⟩
    · rw [h] at hy
      obtain ⟨jp, hjp, -⟩ := hwfc y i n e ps hy hm p hp
      exact hX.domV p (hWj.isSome (by simp [hjp]))
    · rw [h] at hy
      cases hy
      simp only [RcCtx.paramInfo, RcCtx.paramMode] at hm
      split at hm
      · split at hm
        · rename_i _ hbp
          cases hm
          obtain ⟨jq, hjq, -⟩ := hbk p' hp' hbp p hp
          exact hX.domV p (hWj.isSome (by simp [hjq]))
        · cases hm
      · cases hm
  · show ji.ctx.bindParams ji.backs ji.params.toList t = none
    have ht' : (ji.toks t).isSome := ht
    rw [RcCtx.bindParams_not_mem (hnotPS t (.inr ht'))]
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 ht'
    exact (htokw t ti hti).1
  · have hf' : ji.flds y = some (q, k) := hf
    obtain ⟨hyc, hqc⟩ := hfldw y q k hf'
    have hqp : q ∉ PS := fun hm => by
      obtain ⟨G, t, f, hk, -⟩ := hfldp y q k hf' hm; rw [hkind] at hk; cases hk
    have hqc' : (ji.ctx q).isSome ∨ (ji.toks q).isSome := by
      rcases hqc with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h hqp
    have hX₁f : X₁.flds y = some (q, k) := by
      show (match ji.flds y with
          | some (q, k) => if q ∈ PS then none else some (q, k)
          | none => none)
        = some (q, k)
      rw [hf']
      simp [hqp]
    obtain ⟨hy1, hy2⟩ := hagr y (.inl hyc)
    obtain ⟨hq1, hq2⟩ := hagr q hqc'
    refine hX.carry hc hxs hinv' (hX.flds y q k hX₁f) ⟨hy1, hy2⟩ (by rw [hq1]; exact id)
      (by rw [hq1]) hq2
      (fun i' hq => by
        rw [RcCtx.bindParams_not_mem hqp] at hq
        obtain ⟨i, hi, -⟩ := hWj q i' hq
        exact ⟨i, hi⟩)
      (fun i' hq hr => ?_)
      id
      fun _ b rc c _ _ _ hbc => ⟨rc, c, hbc, rfl⟩
    rw [RcCtx.bindParams_not_mem hqp] at hq
    obtain ⟨i, hi, hle⟩ := hWj q i' hq
    exact ⟨i, hi, hle.isRef_or_nonref hr⟩

end

end Lean.Compiler.LCNF.Sem
