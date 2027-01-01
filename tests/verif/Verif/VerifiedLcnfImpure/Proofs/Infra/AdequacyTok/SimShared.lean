module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Weaken
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic

/-! The simulation of `isShared`, which binds a flag without changing the heap. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/-- Binding a fresh variable to a scalar, which never holds a pointer. -/
theorem FrameOk.bind_scalar
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} (hxΓ : Γ x = none)
    {ty : Expr} {sv : ScalarVal} (hty : (Impure.Val.scalar sv).HasTy ty) (hno : ¬ IsObjTy ty)
    : FrameOk S σ Fp (Γ.bind x ty .nonref) (ρp.set x (.scalar sv)) (ρh.set x (.scalar sv)) E := by
  obtain ⟨xs, hc, hxs⟩ := hF.covers
  have hxn : x ∉ xs := fun h => by have := (hxs x).2 h; simp [hxΓ] at this
  exact hF.bind_unbacked hc hxn (.inl rfl)
    (by simpa [Heap.Val.addrs] using hF.heap_of_covers hc)
    (.inl ⟨sv, rfl, rfl⟩) hty
    (Heap.Val.hasTy_of_valRep (σ := σ) hty (KindOk.of_scalar hno) (.inl ⟨sv, rfl, rfl⟩))
    (fun _ a h => by cases h)
    (fun a h => by cases h)
    (fun h => by cases h)
    (fun h => by cases h)
    (fun _ a h => by cases h)

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

/-- Binding a fresh variable `d` to a scalar, with the flag value `bo` if any. -/
theorem SimInvTokG.bindScalar
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {d : FVarId} (hdΓ : Γ d = none) (hdT : X.toks d = none) (hdp : ρp d = none) (hdV : d ∈ V)
    {ty : Expr} {sv : ScalarVal} (hty : (Impure.Val.scalar sv).HasTy ty) (hno : ¬ IsObjTy ty)
    (v : LetValue .impure) (hv : ∀ i q h, v ≠ .oproj i q h)
    {bo : Option Bool} (hbo : ∀ b, bo = some b → Impure.Val.scalar sv = Impure.Val.bool b)
    : SimInvTokG S consts G Init σ₀ R E V gs (ρpg.set d (.scalar sv)) (ρhg.set d (.scalar sv)) σ
      (Γ.bind d ty .nonref) ((X.bindLet d v).setBool d bo) (ρp.set d (.scalar sv))
      (ρh.set d (.scalar sv)) := by
  have hdg := hX.not_ghost hdV
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hinvR := hX.inv.rebase hxs
  have hF := hinvR.frame.bind_scalar (by rw [RcCtx.withGhosts_of_not_mem hdg]; exact hdΓ) hty hno
  rw [RcCtx.bind_withGhosts hdg] at hF
  have hvald : ∀ y, (ρp y).isSome → y ≠ d := fun y hy h => by subst h; simp [hdp] at hy
  have htd : ∀ t, (X.toks t).isSome → t ≠ d := fun t ht h => by subst h; simp [hdT] at ht
  refine hX.lift hc hxs ⟨hF, hinvR.foot, hinvR.glob, hinvR.pres⟩
    (fun y hy => ?_)
    (fun g hg => ?_)
    (fun y hy => ?_)
    (fun y i n e ps hy hm p hp => ?_)
    rfl
    (fun t ht => ?_)
    (fun t ti hti => ?_)
    (fun t ti f hti hf => ?_)
    (fun y q k hf => ?_)
    (fun y b hyb => ?_)
    (fun y hyp => ?_)
  · by_cases hyd : y = d
    · subst hyd; simp
    · rw [Impure.ValEnv.set_ne _ _ hyd, Impure.ValEnv.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd,
        Heap.ValEnv.set_ne _ _ hyd]
      exact hX.ag y hy
  · have hgd : g ≠ d := fun h => hdg (h ▸ hg)
    exact ⟨Impure.ValEnv.set_ne _ _ hgd, Heap.ValEnv.set_ne _ _ hgd⟩
  · by_cases hyd : y = d
    · subst hyd; exact hdV
    · rw [RcCtx.bind, RcCtx.set_ne _ _ hyd] at hy; exact hX.domV y hy
  · by_cases hyd : y = d
    · subst hyd
      simp only [RcCtx.bind, RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      simp only at hm
      split at hm <;> cases hm
    · rw [RcCtx.bind, RcCtx.set_ne _ _ hyd] at hy; exact hX.backV y i n e ps hy hm p hp
  · rw [RcCtx.bind, RcCtx.set_ne _ _ (htd t ht)]; exact (hX.tokV t ht).2
  · have h := htd t (by simp [hti])
    exact ⟨Impure.ValEnv.set_ne _ _ h, Heap.ValEnv.set_ne _ _ h⟩
  · obtain ⟨b, hfb⟩ := (hX.toks t ti hti).flagVal hf
    have h := hvald f (by simp [hfb.1])
    exact ⟨Impure.ValEnv.set_ne _ _ h, Heap.ValEnv.set_ne _ _ h⟩
  · have hyd : y ≠ d := by
      rintro rfl
      simp only [TokCtx.setBool] at hf
      rw [TokCtx.bindLet_flds_self] at hf
      cases v <;> simp at hf
      exact hv _ _ _ rfl
    have hf' : X.flds y = some (q, k) := by
      simpa [TokCtx.setBool, TokCtx.bindLet_flds_ne _ _ hyd] using hf
    have hfo := hX.flds y q k hf'
    have hqd := hvald q hfo.2.1
    refine hX.carry hc hxs ⟨hF, hinvR.foot, hinvR.glob, hinvR.pres⟩ hfo
      ⟨Impure.ValEnv.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd⟩
      (by rw [Impure.ValEnv.set_ne _ _ hqd]; exact id) (by rw [Impure.ValEnv.set_ne _ _ hqd])
      (Heap.ValEnv.set_ne _ _ hqd)
      (fun i' hq => ⟨i', by rw [RcCtx.bind, RcCtx.set_ne _ _ hqd] at hq; exact hq⟩)
      (fun i' hq hr => ⟨i', by rw [RcCtx.bind, RcCtx.set_ne _ _ hqd] at hq; exact hq, .inl hr⟩)
      id
      fun i' b rc c _ _ _ hbc => ⟨rc, c, hbc, rfl⟩
  · by_cases hyd : y = d
    · subst hyd
      simp only [TokCtx.setBool, ↓ reduceIte] at hyb
      have hsv : sv = .ofNat .uint8 (if b then 1 else 0) := by
        have := hbo b hyb; simpa [Impure.Val.bool] using this
      exact ⟨by simp [hsv, Impure.Val.bool], by simp [hsv, Heap.Val.bool]⟩
    · have hyb' : X.bools y = some b := by
        simpa [TokCtx.setBool, hyd, TokCtx.bindLet_bools_ne _ _ hyd] using hyb
      obtain ⟨h1, h2⟩ := hX.bools y b hyb'
      exact
        ⟨by rw [Impure.ValEnv.set_ne _ _ hyd]; exact h1, by rw [Heap.ValEnv.set_ne _ _ hyd]; exact h2⟩
  · have hyd : y ≠ d := by rintro rfl; simp [TokCtx.setBool] at hyp
    have hyp' : X.ptrs y = true := by
      simpa [TokCtx.setBool, TokCtx.bindLet_ptrs_ne _ _ hyd] using hyp
    obtain ⟨a, ha⟩ := hX.ptrs y hyp'
    exact ⟨a, by rw [Heap.ValEnv.set_ne _ _ hyd]; exact ha⟩

/-- Recording that a variable holds a heap pointer. -/
theorem SimInvTokG.setPtr
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x : FVarId} {a : Addr} (hx : ρh x = some (.ptr a))
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ (X.setPtr x true) ρp ρh := {
  hX with
  ptrs := fun y hy => by
    by_cases hyx : y = x
    · subst hyx; exact ⟨a, hx⟩
    · exact hX.ptrs y (by simpa [TokCtx.setPtr, hyx] using hy)
}

end

theorem TokCtx.setBool_bindLet_none (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).setBool x none = X.bindLet x v := by
  simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
  congr 1
  funext z
  split <;> simp_all

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

/-- The object of a reference that the Impure level knows to be a constructor with fields. -/
theorem SimInvTokG.ctor_obj
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {gs : Ghosts} {Γ : RcCtx} {X : TokCtx}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x : FVarId} {i : VarInfo} (hx : Γ x = some i) (hl : i.IsLive)
    {pc : Impure.Ctor}
    (hpx : ρp x = some (.ctor pc)) (hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0))
    : ∃ a rc c,
      ρh x = some (.ptr a) ∧ σ.heap a = some ⟨rc, .ctor c⟩ ∧ c.tag = pc.tag
        ∧ ObjsRep σ pc.objs c.objs ∧ USizesRefine pc.usizes c.usizes
        ∧ ScalarsRefine pc.scalars c.scalars
        ∧ VarFacts σ (Footprint σ₀ R) ρpg ρhg E x i (.ctor pc) (.ptr a) := by
  have hxV := hX.domV x (by simp [hx])
  obtain ⟨pv, hv, hf⟩ := hX.inv.frame.facts (hX.ctx_g hx) hl
  have hpv := hf.hp
  rw [(hX.val_g hxV).1, hpx] at hpv
  cases hpv
  have hobj : ObjRep σ (.ctor pc) hv := by
    rcases hf.rep with ⟨sv, h, -⟩ | h
    · cases h
    · exact h
  obtain ⟨a, rc, c, rfl, ha, h1, h2, h3, h4⟩ := hobj.ctor_ptr hne
  have hhv := hf.hh
  rw [(hX.val_g hxV).2] at hhv
  exact ⟨a, rc, c, hhv, ha, h1, h2, h3, h4, hf⟩

theorem sim_isSharedTok
    {Γ : RcCtx} {X : TokCtx} {decl : LetDecl .impure} {k : Code .impure} {x : FVarId} {h}
    {i : VarInfo}
    (hv : decl.value = .isShared x h) (hdx : Γ decl.fvarId = none) (hdt : X.toks decl.fvarId = none)
    (hty : ScalarTy.ofExpr? decl.type = some .uint8) (hx : Γ x = some i) (hir : i.IsRef)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J (Γ.bind decl.fvarId decl.type .nonref)
      (X.bindLet decl.fvarId decl.value) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.let decl k) := by
  obtain ⟨d, n, ty, v⟩ := decl
  simp only at hv hdx hdt hty ih ⊢
  subst hv
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_cons, List.nodup_cons, forall_eq_or_imp] at hb hnd hbV
  simp only [impureWp_unfold, Impure.LetValue.wp_isShared] at hwp
  obtain ⟨pc, hpx, hne, hK⟩ := hwp
  obtain ⟨a, rc, c, hhx, ha, -⟩ := hX.ctor_obj hx (VarInfo.IsRef.isLive hir) hpx hne
  simp only [heapWp_unfold, Heap.LetValue.wp, hhx, ha, Option.Holds_bind, Option.Holds_some,
    Option.some.injEq, exists_eq_left']
  obtain ⟨hty', hk⟩ := hK (rc != 1)
  have hno : ¬ IsObjTy ty := not_isObjTy_of_scalar hty
  have hX' :=
    hX.bindScalar hdx hdt hb.1 hbV.1 hty' hno (.isShared x h)
      (fun _ _ _ h => by cases h)
      (bo := none)
      (fun _ h => by cases h)
  rw [TokCtx.setBool_bindLet_none] at hX'
  refine ⟨Heap.Val.hasTy_scalar hty,
    ih ⟨gs, _, _, hX'⟩ (fun z hz => ?_) hnd.2 hn.2 (fun z hz => ?_) hbV.2 (hj.set hb.1) hr hk⟩
  · grind [Impure.ValEnv.set_ne]
  · by_cases hzd : z = d
    · subst hzd; exact hbV.1
    · exact hfv z (.inr ⟨hzd, hz⟩)

end

end Lean.Compiler.LCNF.Sem
