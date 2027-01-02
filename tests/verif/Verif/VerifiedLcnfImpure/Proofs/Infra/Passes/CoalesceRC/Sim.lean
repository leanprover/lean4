module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Typed
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic

/-!
Simulation proof for RC coalescing (`coal_sim`): whenever a block `c` is well-typed under
`RcTypedTok` in `(Γ, X)` and `SimInv Γ X c I D` holds, the coalesced block `Code.coal I D c` is
well-typed in every output context `Γo` extending `Γ` with the deferred counts `Code.extra I D c`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem

@[local simp]
private theorem bindLet_toks (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).toks = X.toks :=
  rfl

theorem transfer_dom
    {Γ : RcCtx} {x y : FVarId} {ts : List (FVarId × Nat)} (h : (RcCtx.transfer Γ x ts y).isSome)
    : y ≠ x ∧ (Γ y).isSome := by
  grind [RcCtx.transfer]

theorem disj_bind
    {Γ : RcCtx} {X : TokCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hd : ∀ y, (Γ y).isSome → X.toks y = none) (hx : X.toks x = none)
    : ∀ y, (Γ.bind x ty m c y).isSome → X.toks y = none := fun y hy => by
  by_cases e : y = x
  · subst e; exact hx
  · exact hd y (by simpa [RcCtx.bind, RcCtx.set, e] using hy)

theorem consumeN_at_x
    {Γ Γ₁ : RcCtx} {x : FVarId} {k : Nat} (h : Γ.consumeN x k = some Γ₁)
    {i : VarInfo} (hx : Γ x = some i) (hi : i.mode ≠ .nonref)
    : ∀ i₁, Γ₁ x = some i₁ → ¬i₁.IsExcl ∧ i₁.mode ≠ .token := by
  intro i₁ h1
  unfold RcCtx.consumeN at h
  rw [hx] at h
  rcases i with ⟨m, ty, c⟩
  cases m with
  | nonref => exact absurd rfl hi
  | persistent => cases h; rw [hx] at h1; cases h1; simp [VarInfo.IsExcl]
  | token => cases h
  | obj n e b =>
    simp only at h
    split at h
    · cases h
      simp only [RcCtx.set, ↓ reduceIte, Option.map_eq_some_iff, obj?_eq] at h1
      obtain ⟨m, hm, rfl⟩ := h1
      split at hm
      · cases hm
      · cases hm; simp [VarInfo.IsExcl]
    · cases h

theorem addI_obj_shape (k n e b ty c)
    : ∃ N e', addI k ⟨.obj n e b, ty, c⟩ = ⟨.obj N e' b, ty, c⟩ := by
  unfold addI
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Step `SimInv` across an instruction that binds no variables and passes control to `k`. -/
theorem SimInv.cont
    {Γ Γ₁ : RcCtx} {X X₁ : TokCtx} {c k : Code .impure} {I D : FVarId → Nat}
    (hI : SimInv Γ X c I D)
    (hb : Code.binders k = Code.binders c)
    (hfv : ∀ x, Code.fv k x → Code.fv c x) (hjfv : ∀ x, Code.jfv k x → Code.jfv c x)
    (hd : ∀ x, (Γ₁ x).isSome → X₁.toks x = none)
    (ht : ∀ x, X.toks x = none → X₁.toks x = none)
    (hk : Keeps Γ Γ₁ (fun y => y ∈ Code.binders c ∨ ¬ Touched I D y))
    : SimInv Γ₁ X₁ k I D :=
  hI.step (hI.hyg.cont hb hfv hjfv) (fun _ h => hb ▸ h) hd ht hk

/-- Step `SimInv` across a binder-free instruction that preserves `Γ`. -/
theorem SimInv.cont_same
    {Γ : RcCtx} {X X₁ : TokCtx} {c k : Code .impure} {I D : FVarId → Nat}
    (hI : SimInv Γ X c I D)
    (hb : Code.binders k = Code.binders c)
    (hfv : ∀ x, Code.fv k x → Code.fv c x) (hjfv : ∀ x, Code.jfv k x → Code.jfv c x)
    (ht : ∀ x, X.toks x = none → X₁.toks x = none)
    : SimInv Γ X₁ k I D :=
  hI.cont hb hfv hjfv (fun x hx => ht x (hI.disj x hx)) ht (keeps_refl _ _)

/-- Coalesce a sub-block (join-point body or `cases` alternative) from empty accumulators. -/
theorem coal_alt_step
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {k : Code .impure}
    (hdisj : ∀ y, (Γ y).isSome → X.toks y = none) (hhyg : Code.Hygienic k)
    (ih : ∀ {I D Γo}, SimInv Γ X k I D → OutCtx (Code.extra I D k) Γ Γo →
      RcTypedTok S rt rl? J Γo X (Code.coal I D k))
    : RcTypedTok S rt rl? J Γ X (Code.coal (fun _ => 0) (fun _ => 0) k) := by
  simpa only [extra_zero_zero, addE_zero] using ih (SimInv.fresh hdisj hhyg) (outCtx_addE _ _)

/-- Coalesce a constructor alternative of `coalAlts cs.alts` using the inductive hypothesis. -/
theorem coal_ctor_step
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {cs : Cases .impure} {info : CtorInfo} {k : Code .impure} {h'}
    (hhyg : Code.Hygienic (.cases cs)) (hk' : Alt.ctorAlt info k h' ∈ (coalAlts cs.alts).toList)
    (hdisj : ∀ y, (Γ y).isSome → X.toks y = none)
    (ih : ∀ k₀, Alt.ctorAlt info k₀ h' ∈ cs.alts.toList →
      ∀ {I D Γo}, SimInv Γ X k₀ I D → OutCtx (Code.extra I D k₀) Γ Γo →
        RcTypedTok S rt rl? J Γo X (Code.coal I D k₀))
    : RcTypedTok S rt rl? J Γ X k := by
  obtain ⟨k₀, hk₀, rfl⟩ := mem_coalAlts_ctor hk'
  exact coal_alt_step hdisj (hyg_alt hhyg hk₀) (ih k₀ hk₀)

/-- Coalesce a default alternative of `coalAlts cs.alts` using the inductive hypothesis. -/
theorem coal_default_step
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {cs : Cases .impure} {k : Code .impure}
    (hhyg : Code.Hygienic (.cases cs)) (hk' : Alt.default k ∈ (coalAlts cs.alts).toList)
    (hdisj : ∀ y, (Γ y).isSome → X.toks y = none)
    (ih : ∀ k₀, Alt.default k₀ ∈ cs.alts.toList →
      ∀ {I D Γo}, SimInv Γ X k₀ I D → OutCtx (Code.extra I D k₀) Γ Γo →
        RcTypedTok S rt rl? J Γo X (Code.coal I D k₀))
    : RcTypedTok S rt rl? J Γ X k := by
  obtain ⟨k₀, hk₀, rfl⟩ := mem_coalAlts_default hk'
  exact coal_alt_step hdisj (hyg_alt hhyg hk₀) (ih k₀ hk₀)

/--
Main coalescing simulation theorem: if `c` is typed in `(Γ, X)` under `RcTypedTok`, then under
`SimInv Γ X c I D` and `OutCtx (Code.extra I D c) Γ Γo`, the coalesced code `Code.coal I D c` is
typed in `(Γo, X)`.
-/
theorem coal_sim
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {c : Code .impure} (h : RcTypedTok S rt rl? J Γ X c)
    : ∀ {I D : FVarId → Nat} {Γo : RcCtx},
      SimInv Γ X c I D → OutCtx (Code.extra I D c) Γ Γo
        → RcTypedTok S rt rl? J Γo X (Code.coal I D c) := by
  induction h with
  | weaken hd hwf hX hk ih =>
    intro I D Γo hI hO
    obtain ⟨Γo', hd', hO'⟩ := hO.dropsTo hd
    exact .weaken hd' (hO'.wf hwf) hX (ih
      (hI.step hI.hyg (fun _ h => h)
        (disj_of_sub hI.disj (fun _ hx => hd.weak.dom hx) (fun _ hx => TokCtx.DropsTo.toks_none hX hx))
        (fun _ hx => TokCtx.DropsTo.toks_none hX hx) (keeps_dropsTo hd _))
      hO')
  | weakenJ hJ _ ih =>
    exact fun hI hO => .weakenJ hJ (ih hI hO)
  | cover hto hfl hfld hobj hc hwf hk ih =>
    intro I D Γo hI hO
    obtain ⟨Γo₁, hc', hO₁⟩ := hO.consumeArg hc
    exact .cover hto hfl hfld (hO.argObj hobj) hc' (hO₁.wf hwf)
      (ih (hI.step hI.hyg (fun _ h => h)
        (disj_of_sub hI.disj (fun _ hx => (consumeArg_weak hc).dom hx)
          (fun _ hx => by simp [ne_of_tok hto hx, hx]))
        (fun _ hx => by simp [ne_of_tok hto hx, hx]) (keeps_consumeArg hc _)) hO₁)
  | @convert J Γ X t ti c hto hfl hg hΓt hpr hk ih =>
    intro I D Γo hI hO
    have hnt : ¬ Touched I D t := fun hx => by rw [(hI.touched t hx).1] at hto; cases hto
    have ht0 : Code.extra I D c t = 0 := extra_fresh hnt
    exact .convert hto hfl hg (hO.none_of_zero hΓt ht0) hpr
      (ih
        (hI.step hI.hyg (fun _ h => h)
          (fun x hx => by
            by_cases e : x = t
            · simp [e]
            · simp only [RcCtx.set, e, ↓ reduceIte] at hx; simp [e, hI.disj x hx])
          (fun x hx => by by_cases e : x = t <;> simp [e, hx])
          (keeps_set (.inr hnt)))
        (hO.set (fun _ _ => rfl) (by simp [OutPt, ht0])))
  | leak hc hwf hk ih =>
    intro I D Γo hI hO
    obtain ⟨Γo₁, hc', hO₁⟩ := hO.consumeArg hc
    exact .leak hc' (hO₁.wf hwf)
      (ih (hI.step hI.hyg (fun _ h => h)
        (disj_of_sub hI.disj (fun _ hx => (consumeArg_weak hc).dom hx) (fun _ h => h))
        (fun _ h => h) (keeps_consumeArg hc _)) hO₁)
  | @reback J Γ X z p j i n e b ip np ep c hf hzp hz hm hp hpm hig hk ih =>
    intro I D Γo hI hO
    rcases i with ⟨mi, ty, ic⟩
    rcases ip with ⟨mip, pty, pic⟩
    simp only at hm hpm hig
    subst hm hpm
    obtain ⟨Nz, ez, hNz⟩ := addI_obj_shape (Code.extra I D c z) n e b ty ic
    obtain ⟨Np, ep', hNp⟩ := addI_obj_shape (Code.extra I D c p) np ep none pty pic
    refine .reback hf hzp (by rw [hO.get hz, hNz]) rfl (by rw [hO.get hp, hNp]) rfl hig ?_
    have hO' : OutCtx (Code.extra I D c) (Γ.set z (some ⟨.obj n false (some [p]), ty, ic⟩))
        (Γo.set z (some ⟨.obj Nz false (some [p]), ty, ic⟩)) := by
      refine hO.set (fun _ _ => rfl) ?_
      simp only [OutPt]
      unfold addI at hNz ⊢
      split at hNz <;> cases hNz <;> simp [addInfo, *]
    exact ih (hI.step hI.hyg (fun _ h => h)
      (fun x hx => by
        by_cases ex : x = z
        · subst ex; exact hI.disj x (by simp [hz])
        · simp only [RcCtx.set, ex, ↓ reduceIte] at hx; exact hI.disj x hx)
      (fun _ h => h)
      (fun x i₁ _ h1 => by
        by_cases ex : x = z
        · subst ex
          simp only [RcCtx.set, ↓ reduceIte, Option.some.injEq] at h1
          subst h1
          exact ⟨_, hz, (fun _ ⟨_, _, h⟩ => by cases h), (fun _ => by simp)⟩
        · simp only [RcCtx.set, ex, ↓ reduceIte] at h1
          exact ⟨i₁, h1, id, id⟩)) hO'
  | deadEnd hde =>
    intro I D Γo _ hO
    rw [Code.coal]
    exact .deadEnd (hO.deadEnd hde)
  | @let_ J Γ X decl k Γ' Γ'' hΓ hXt hlet hd hwf hk ih =>
    intro I D Γo hI hO
    have hdb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
    have hnt : ¬ Touched I D decl.fvarId := fun hx => (hI.touched _ hx).2.1 hdb
    simp only [extra_let, Code.coal] at hO ⊢
    obtain ⟨Γo', hlet', hO'⟩ := hO.letTyped hlet (extra_fresh hnt)
    obtain ⟨Γo'', hd', hO''⟩ := hO'.dropsTo hd
    exact .let_ (hO.none_of_zero hΓ (extra_fresh hnt)) hXt hlet' hd' (hO''.wf hwf)
      (ih (hI.step hI.hyg.let_cont (fun _ h => by simp [Code.binders, h])
        (fun x hx => by
          simp only [TokCtx.bindLet, TokCtx.setPtr_toks, TokCtx.setBool_toks, TokCtx.setFld_toks]
          by_cases e : x = decl.fvarId
          · subst e; exact hXt
          · cases h0 : Γ x with
            | none => rw [hd.weak.dom (hlet.none_of_none h0 e)] at hx; cases hx
            | some _ => exact hI.disj x (by simp [h0]))
        (fun _ hx => by simpa using hx)
        (keeps_trans (keeps_letTyped hlet (.inl hdb)) (keeps_dropsTo hd _))) hO'')
  | @letValues J Γ X ps f as k hh rl fps Γ₁ Γ₂ hps hnd hrl hpos hty hne hbd hfps hsz hfit hcons hwf₁ hbl hd hwf₂ hk ih =>
    intro I D Γo hI hO
    have hpb : ∀ p ∈ ps.toList, p.fvarId ∈ Code.binders (.letValues ps f as k hh) := fun p hp => by
      simp only [Code.binders, List.mem_append, List.mem_map]
      exact .inl ⟨p, hp, rfl⟩
    have hnt : ∀ p ∈ ps.toList, ¬ Touched I D p.fvarId := fun p hp hx =>
      (hI.touched _ hx).2.1 (hpb p hp)
    simp only [extra_letValues, Code.coal] at hO ⊢
    obtain ⟨Γo₁, hcons', hO₁⟩ := hO.consumeArgsWith hcons
    have hO_bp : OutCtx (Code.extra I D k) (Γ₁.unexcl.bindParams (fun _ => []) ps.toList)
        (Γo₁.unexcl.bindParams (fun _ => []) ps.toList) :=
      hO₁.unexcl.bindParams fun p hp => extra_fresh (hnt p hp)
    obtain ⟨Γo₂, hd', hO₂⟩ := hO_bp.dropsTo hd
    refine .letValues (fun p hp => ⟨hO.none_of_zero (hps p hp).1 (extra_fresh (hnt p hp)),
        (hps p hp).2.1, (hps p hp).2.2⟩)
      hnd hrl hpos hty hne hbd hfps hsz (hO.argsFit hfit) hcons' (hO₁.wf hwf₁)
      (hO₁.borrowArgsLive hbl) hd' (hO₂.wf hwf₂)
      (ih (hI.step hI.hyg.letValues_cont
        (fun _ h => by simp [Code.binders, h])
        (fun x hx => by
          rw [TokCtx.bindParams_toks]
          by_cases hm : x ∈ ps.toList.map (·.fvarId)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
            exact (hps p hp).2.1
          · cases h0 : Γ x with
            | none =>
              have h1 : Γ₁ x = none := (consumeArgs_weak (RcCtx.consumeArgsWith_eq _ _ _ ▸ hcons)).dom h0
              have h2 : Γ₁.unexcl x = none := by simp [RcCtx.unexcl, h1]
              have h3 : (Γ₁.unexcl.bindParams (fun _ => []) ps.toList) x = none := by
                rw [RcCtx.bindParams_not_mem hm]; exact h2
              rw [hd.weak.dom h3] at hx; cases hx
            | some _ => exact hI.disj x (by simp [h0]))
        (fun _ hx => by rw [TokCtx.bindParams_toks]; exact hx)
        (keeps_trans (keeps_consumeArgsWith hcons)
          (keeps_trans (keeps_unexcl _ _)
            (keeps_trans (keeps_bindParams fun p hp => .inl (hpb p hp))
              (keeps_dropsTo hd _))))) hO₂)
  | deadEndLetValues hfps hi hty ha hnp =>
    intro I D Γo _ hO
    rw [Code.coal]
    exact .deadEndLetValues hfps hi hty ha (hO.argNonPtr hnp)
  | @isShared J Γ X decl k x hh i hv hΓ hXt hty hx hr hig hk ih =>
    intro I D Γo hI hO
    have hdb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
    have hnt : ¬ Touched I D decl.fvarId := fun hx => (hI.touched _ hx).2.1 hdb
    simp only [extra_let, Code.coal] at hO ⊢
    exact .isShared hv (hO.none_of_zero hΓ (extra_fresh hnt)) hXt hty (hO.get hx)
      (by simpa using hr) (by simpa using hig)
      (ih (hI.step hI.hyg.let_cont (fun _ h => by simp [Code.binders, h])
        (by simpa using disj_bind hI.disj hXt) (fun _ hx => by simpa using hx)
        (keeps_bind (.inl hdb))) (hO.bind (extra_fresh hnt)))
  | @isSharedCases J Γ X decl cs x hh i n e b ts hv hdi hΓ hXt hty hx hm hn hig hpr hts h0 h1 hdf
      ih0 ih1 ihd =>
    intro I D Γo hI hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    simp only [Code.coal, coal_cases]
    have hyg := hI.hyg.let_cont
    have hxd : x ≠ decl.fvarId := fun e => by rw [e, hΓ] at hx; cases hx
    refine .isSharedCases ts hv hdi hΓ hXt hty hx hm hn hig hpr hts
      (fun info k h' hk' h0' h1' h2' => coal_ctor_step hyg hk' (fun y hy => by
        simp only [TokCtx.setBool_toks, TokCtx.setTok_toks, TokCtx.bindLet, TokCtx.setPtr_toks,
          TokCtx.setFld_toks]
        by_cases ey : y = decl.fvarId
        · subst ey; simp [Ne.symm hxd, hXt]
        · have := transfer_dom (by simpa [RcCtx.bind, RcCtx.set, ey] using hy)
          simp [this.1, hI.disj y this.2])
        fun k₀ hk₀ => ih0 info k₀ h' hk₀ h0' h1' h2')
      (fun info k h' hk' h0' =>
        coal_ctor_step hyg hk' (by simpa using disj_bind hI.disj hXt)
          fun k₀ hk₀ => ih1 info k₀ h' hk₀ h0')
      (fun k hk' => coal_default_step hyg hk' (by simpa using disj_bind hI.disj hXt) ihd)
  | @tokOproj J Γ X decl k t ti j hh hv hΓ hXt hto hfl hj hty hk ih =>
    intro I D Γo hI hO
    have hdb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
    have hnt : ¬ Touched I D decl.fvarId := fun hx => (hI.touched _ hx).2.1 hdb
    have hdt := ne_of_tok hto hXt
    simp only [extra_let, Code.coal] at hO ⊢
    exact .tokOproj hv (hO.none_of_zero hΓ (extra_fresh hnt)) hXt hto hfl hj hty
      (ih (hI.step hI.hyg.let_cont (fun _ h => by simp [Code.binders, h])
        (fun y hy => by
          by_cases e : y = decl.fvarId
          · subst e; simp [hdt, hXt]
          · have hy' := hI.disj y (by simpa [RcCtx.bind, RcCtx.set, e] using hy)
            simp [ne_of_tok hto hy', hy'])
        (fun _ hy => by simp [ne_of_tok hto hy, hy]) (keeps_bind (.inl hdb)))
        (hO.bind (extra_fresh hnt)))
  | @oset J Γ X x j y k hh ti Γ₁ hto hfl hobj hc hwf hJ hk ih =>
    intro I D Γo hI hO
    simp only [extra_oset, Code.coal] at hO ⊢
    have ht
        : ∀ z, X.toks z = none
            → (((X.clearFld x j).setFld x none).setTok x
                (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks z = none :=
      fun z hz => by simp [ne_of_tok hto hz, hz]
    obtain ⟨Γo₁, hc', hO₁⟩ := hO.consumeArg hc
    exact .oset hto hfl (hO.argObj hobj) hc' (hO₁.wf hwf) hJ
      (ih (hI.cont (by simp [Code.binders]) (fun _ hx => by simp [Code.fv, hx])
        (fun _ hx => by simp [Code.jfv, hx])
        (disj_of_sub hI.disj (fun _ hx => (consumeArg_weak hc).dom hx) ht) ht
        (keeps_consumeArg hc _)) hO₁)
  | setTag hto hfl hc hJ hk ih =>
    intro I D Γo hI hO
    simp only [extra_setTag, Code.coal] at hO ⊢
    exact .setTag hto hfl hc hJ
      (ih (hI.cont_same (by simp [Code.binders]) (fun _ hx => by simp [Code.fv, hx])
        (fun _ hx => by simp [Code.jfv, hx]) (fun _ hx => by simpa using hx)) hO)
  | del hto hk ih =>
    intro I D Γo hI hO
    simp only [extra_del, Code.coal] at hO ⊢
    exact .del hto
      (ih (hI.cont_same (by simp [Code.binders]) (fun _ hx => by simp [Code.fv, hx])
        (fun _ hx => by simp [Code.jfv, hx]) (fun _ hx => by simp [ne_of_tok hto hx, hx])) hO)
  | @flagCases J Γ X cs t ti f hdi hto hfl h0 h1 hdf ih0 ih1 ihd =>
    intro I D Γo hI hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    simp only [coal_cases]
    have hdisjT : ∀ v b y, (Γ y).isSome → ((X.setTok t v).setBool f b).toks y = none :=
      fun _ _ y hy => by have := hI.disj y hy; simp [ne_of_tok hto this, this]
    refine .flagCases hdi hto hfl
      (fun info k h' hk' h0' => coal_ctor_step hI.hyg hk' (hdisjT _ _) fun k₀ hk₀ => ih0 info k₀ h' hk₀ h0')
      (fun info k h' hk' h0' => coal_ctor_step hI.hyg hk' (hdisjT _ _) fun k₀ hk₀ => ih1 info k₀ h' hk₀ h0')
      (fun k hk' => coal_default_step hI.hyg hk' hI.disj ihd)
  | @cases J Γ X cs i hx hl hig hwf hc hdf ihc ihd =>
    intro I D Γo hI hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    simp only [coal_cases]
    refine .cases hx hl hig
      (fun info k h' hk' he => by obtain ⟨k₀, hk₀, rfl⟩ := mem_coalAlts_ctor hk'; exact hwf info k₀ h' hk₀ he)
      (fun info k h' hk' he =>
        coal_ctor_step hI.hyg hk' (fun y hy => hI.disj y (by rwa [refine_dom] at hy))
          fun k₀ hk₀ => ihc info k₀ h' hk₀ he)
      (fun k hk' => coal_default_step hI.hyg hk' hI.disj ihd)
  | @jp J Γ X decl k ji hJ hps hsub htok hts hwf hpf hb hk ihb ihk =>
    intro I D Γo hI hO
    simp only [extra_jp, Code.coal] at hO ⊢
    have hsub' : ∀ y, (ji.ctx y).isSome → ∃ i, Γ y = some i := fun y hy =>
      Option.isSome_iff_exists.1 (hsub y hy)
    refine .jp ji hJ hps
      (fun y hy => by obtain ⟨i, hi⟩ := hsub' y hy; simp [hO.get hi])
      (fun y i i' h1 h2 => by
        obtain ⟨i₀, hi₀⟩ := hsub' y (by simp [h1])
        rw [hO.get hi₀] at h2; cases h2; simpa using htok y i i₀ h1 hi₀)
      hts hwf
      (fun p hp =>
        have hp' : p ∈ decl.params.toList := hp
        ⟨
          hO.none_of_zero (hpf p hp).1
            (extra_fresh fun ht =>
              (hI.touched _ ht).2.1 (by
                rw [binders_jp]
                exact List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp'))))),
          (hpf p hp).2
        ⟩)
      (coal_alt_step (bodyDisj hwf) hI.hyg.jp_value ihb)
      (ihk (hI.step hI.hyg.jp_cont (fun _ h => by simp [binders_jp, h]) hI.disj (fun _ h => h)
        (keeps_refl _ _)) hO)
  | jpDead hJ hk ih =>
    intro I D Γo hI hO
    simp only [extra_jp, Code.coal] at hO ⊢
    exact .jpDead hJ (ih (hI.step hI.hyg.jp_cont (fun _ h => by simp [binders_jp, h]) hI.disj
      (fun _ h => h) (keeps_refl _ _)) hO)
  | jmp a b c d e f g h' =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .jmp a b c d e f g h'
  | jmpReset a b c d e f g h' i =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .jmpReset a b c d e f g h' i
  | jmpReuse a b c d e f g h' =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .jmpReuse a b c d e f g h'
  | ret a b c d =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .ret a b c d
  | returnValues a b c d e f g h' i j =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .returnValues a b c d e f g h' i j
  | unreach =>
    intro I D Γo _ hO
    obtain rfl := (hO.eq_of_zero (fun _ => by simp [Code.extra, Code.incsB, Code.hasDecB])).symm
    rw [Code.coal]; exact .unreach
  | @inc J Γ X x n chk p k hh i m hx hm hp hc ho hn hk ih =>
    intro I D Γo hI hO
    have hm' : IncMode i n chk m := hm
    have hxb : x ∉ Code.binders k := fun hb =>
      hI.hyg.2 x (.inl (by simp [Code.fv])) (by simpa [Code.binders] using hb)
    have hxt : X.toks x = none := hI.disj x (by simp [hx])
    have hI' : SimInv (Γ.set x (some { i with mode := m })) X k (upd I x n) D := by
      refine ⟨
        fun y hy => by
          by_cases e : y = x
          · subst e; exact hxt
          · exact hI.disj y (by simpa [RcCtx.set, e] using hy),
        hI.hyg.cont (by simp [Code.binders])
          (fun _ hy => by simp [Code.fv, hy]) (fun _ hy => by simp [Code.jfv, hy]),
        fun y hy => ?_
      ⟩
      by_cases e : y = x
      · subst e
        refine ⟨hxt, hxb, fun i' hi' => ?_⟩
        simp only [RcCtx.set, ↓ reduceIte, Option.some.injEq] at hi'
        subst hi'; exact incMode_props hm'
      · have hy' : Touched I D y := by simpa [Touched, upd, e] using hy
        obtain ⟨h1, h2, h3⟩ := hI.touched y hy'
        exact ⟨h1, by simpa [Code.binders] using h2,
          fun i' hi' => h3 i' (by simpa [RcCtx.set, e] using hi')⟩
    have hoff
        : ∀ y, y ≠ x → Code.extra I D (.inc x n chk p k hh) y = Code.extra (upd I x n) D k y :=
      fun y hy => by
        simp only [Code.extra, Code.incsB, Code.hasDecB, upd, hy, Ne.symm hy, ↓ reduceIte,
          Nat.zero_add]
        try (first | rfl | congr 1 | (split <;> split <;> simp_all))
    have hEk
        : Code.extra (upd I x n) D k x
          = Code.incsB x k + (if Code.hasDecB x k then D x else 0) := by
      simp only [Code.extra, upd, ↓ reduceIte, show 0 < I x + n by omega]
    have hEc
        : Code.extra I D (.inc x n chk p k hh) x
          = (if 0 < I x then n + Code.incsB x k else 0)
            + (if Code.hasDecB x k then D x else 0) := by
      simp only [Code.extra, Code.incsB, Code.hasDecB, ↓ reduceIte]; rfl
    have hO' := hO.get hx
    rw [hEc] at hO'
    rw [Code.coal]
    split
    · rename_i hI0
      obtain ⟨m', hm'', he⟩ :=
        incMode_emit (a := Code.incsB x k) (d := if Code.hasDecB x k then D x else 0) hm'
      simp only [hI0, Nat.lt_irrefl, ↓ reduceIte, Nat.zero_add] at hO'
      exact .inc hO' hm'' (by simpa using hp) (by simpa using hc) (by simpa using ho) (by omega)
        (ih hI' (hO.set hoff (by simp only [OutPt, he, hEk])))
    · rename_i hI0
      simp only [Nat.pos_of_ne_zero hI0, ↓ reduceIte] at hO'
      have := ih hI' (hO.set hoff (x := x) (o' := Γo x) (by rw [hO', hEk, incMode_skip hm' hn]; rfl))
      rwa [RcCtx.set_self] at this
  | @dec J Γ X x n chk p o k hh i Γ₁ Γ₂ hx hm hd hwf hp hc ho hs hk ih =>
    intro I D Γo hI hO
    have hxb : x ∉ Code.binders k := fun hb =>
      hI.hyg.2 x (.inl (by simp [Code.fv])) (by simpa [Code.binders] using hb)
    have hxt : X.toks x = none := hI.disj x (by simp [hx])
    have ⟨hdom, hkeep, hxp⟩
        : (∀ y, Γ y = none → Γ₁ y = none)
          ∧ Keeps Γ Γ₁ (fun y => y ∈ Code.binders (.dec x n chk p o k hh) ∨ ¬ Touched I D y)
          ∧ (∀ i₁, Γ₁ x = some i₁ → ¬i₁.IsExcl ∧ i₁.mode ≠ .token) := by
      rcases i with ⟨mi, ty, c⟩
      cases mi with
      | token =>
        obtain ⟨-, -, -, rfl⟩ := hm
        refine ⟨fun y hy => by by_cases e : y = x <;> simp [RcCtx.set, e, hy],
          keeps_set_none, fun _ h => by simp [RcCtx.set] at h⟩
      | nonref =>
        obtain ⟨-, -, -, rfl⟩ := hm
        exact ⟨fun _ h => h, keeps_refl _ _,
          fun _ h => by rw [hx] at h; cases h; simp [VarInfo.IsExcl]⟩
      | _ =>
        exact ⟨fun _ h => (consumeN_weak hm).dom h, keeps_consumeN hm _,
          consumeN_at_x hm hx (fun h => nomatch h)⟩
    have hI' : SimInv Γ₂ X k I (upd D x n) := by
      refine ⟨
        disj_of_sub hI.disj (fun _ hy => hd.weak.dom (hdom _ hy)) (fun _ h => h),
        hI.hyg.cont (by simp [Code.binders])
          (fun _ hy => by simp [Code.fv, hy]) (fun _ hy => by simp [Code.jfv, hy]),
        fun y hy => ?_
      ⟩
      by_cases e : y = x
      · subst e
        refine ⟨hxt, hxb, fun i₂ hi₂ => ?_⟩
        obtain ⟨i₁, hi₁, he, ht⟩ := keeps_dropsTo hd (fun _ => False) y i₂ id hi₂
        exact ⟨he (hxp i₁ hi₁).1, ht (hxp i₁ hi₁).2⟩
      · have hy' : Touched I D y := by simpa [Touched, upd, e] using hy
        obtain ⟨h1, h2, h3⟩ := hI.touched y hy'
        refine ⟨h1, by simpa [Code.binders] using h2, fun i₂ hi₂ => ?_⟩
        obtain ⟨i₀, hi₀, he, ht⟩ :=
          keeps_trans hkeep (keeps_dropsTo hd _) y i₂
            (fun h => h.elim (fun h' => h2 (by simpa [Code.binders] using h')) (· hy')) hi₂
        exact ⟨he (h3 i₀ hi₀).1, ht (h3 i₀ hi₀).2⟩
    have hoff
        : ∀ y, y ≠ x → Code.extra I D (.dec x n chk p o k hh) y = Code.extra I (upd D x n) k y :=
      fun y hy => by
        simp only [Code.extra, Code.incsB, Code.hasDecB, upd, hy, Ne.symm hy, ↓ reduceIte,
          decide_false, Bool.false_or]
        try rfl
    have hEc
        : Code.extra I D (.dec x n chk p o k hh) x
          = (if 0 < I x then Code.incsB x k else 0) + D x := by
      simp only [Code.extra, Code.incsB, Code.hasDecB, decide_true, Bool.true_or, ↓ reduceIte]
      try rfl
    have hEk
        : Code.extra I (upd D x n) k x
          = (if 0 < I x then Code.incsB x k else 0)
            + (if Code.hasDecB x k then D x + n else 0) := by
      simp only [Code.extra, upd, ↓ reduceIte]
    rw [Code.coal]
    split
    · rename_i hdk
      have hEk' : Code.extra I (upd D x n) k x = Code.extra I D (.dec x n chk p o k hh) x + n := by
        rw [hEk, hEc]; simp [hdk]; omega
      obtain ⟨Γo₁, hd₁, hO₁⟩
          : ∃ Γo₁, Γo.DropsTo Γo₁ ∧ OutCtx (Code.extra I (upd D x n) k) Γ₁ Γo₁ := by
        rcases i with ⟨mi, ty, c⟩
        cases mi with
        | token =>
          obtain ⟨hn1, -, -, rfl⟩ := hm
          refine ⟨Γo, RcCtx.DropsTo.refl _, ?_⟩
          have := hO.set hoff (x := x) (o := none) (o' := Γo x)
            (.inr ⟨by rw [hEk']; omega, _, hO.get hx, .inl (by simp)⟩)
          rwa [RcCtx.set_self] at this
        | nonref =>
          obtain ⟨-, -, -, rfl⟩ := hm
          exact ⟨Γo, RcCtx.DropsTo.refl _,
            hO.congr hoff (by rw [hx, hO.get hx]; simp [OutPt, addI, addInfo])⟩
        | _ => exact hO.consumeN_keep hm hoff hEk'
      obtain ⟨Γo₂, hd₂, hO₂⟩ := hO₁.dropsTo hd
      exact .weaken (dt_trans hd₁ hd₂) (hO₂.wf hwf) (TokCtx.DropsTo.refl X) (ih hI' hO₂)
    · rename_i hdk
      have hEk' : Code.extra I (upd D x n) k x = if 0 < I x then Code.incsB x k else 0 := by
        rw [hEk]; simp [hdk]
      rcases i with ⟨mi, ty, c⟩
      cases mi with
      | token =>
        obtain ⟨hn1, hc1, ho1, rfl⟩ := hm
        have hnt : ¬ Touched I D x := fun ht => ((hI.touched x ht).2.2 _ hx).2 rfl
        have hI0 : I x = 0 ∧ D x = 0 := by simp only [Touched, not_or] at hnt; omega
        have hE0 : Code.extra I D (.dec x n chk p o k hh) x = 0 := by rw [hEc]; simp [hI0]
        obtain ⟨Γo₂, hd₂, hO₂⟩ :=
          (hO.set hoff (x := x) (o := none) (o' := none) (.inl rfl)).dropsTo hd
        exact .dec (i := ⟨.token, ty, c⟩) (by rw [hO.get hx, hE0]; rfl) ⟨by omega, hc1, ho1, rfl⟩
          hd₂ (hO₂.wf hwf) hp hc (fun h => absurd rfl h) hs (ih hI' hO₂)
      | nonref =>
        obtain ⟨ho', hc1, ho1, rfl⟩ := hm
        obtain ⟨Γo₂, hd₂, hO₂⟩ :=
          (hO.congr hoff (x := x) (by rw [hx, hO.get hx]; simp [OutPt, addI, addInfo])).dropsTo hd
        exact .dec (i := ⟨.nonref, ty, c⟩) (by rw [hO.get hx]; simp [addI, addInfo])
          ⟨ho', hc1, ho1, rfl⟩ hd₂ (hO₂.wf hwf) hp hc (fun _ => ho') hs (ih hI' hO₂)
      | persistent =>
        obtain ⟨Γo₁, hc₁, hO₁⟩ := hO.consumeN_shift (d := D x) hm hoff (by rw [hEc, hEk'])
        obtain ⟨Γo₂, hd₂, hO₂⟩ := hO₁.dropsTo hd
        exact .dec (i := ⟨.persistent, ty, c⟩) (by rw [hO.get hx]; simp [addI, addInfo]) hc₁ hd₂
          (hO₂.wf hwf) hp hc ho hs (ih hI' hO₂)
      | obj n₀ e b =>
        obtain ⟨Γo₁, hc₁, hO₁⟩ := hO.consumeN_shift (d := D x) hm hoff (by rw [hEc, hEk'])
        obtain ⟨Γo₂, hd₂, hO₂⟩ := hO₁.dropsTo hd
        obtain ⟨N, e', hN⟩ := addI_obj_shape (Code.extra I D (.dec x n chk p o k hh) x) n₀ e b ty c
        exact .dec (i := ⟨.obj N e' b, ty, c⟩) (by rw [hO.get hx, hN]) hc₁ hd₂ (hO₂.wf hwf)
          (fun h => by simpa using hp h) hc (fun _ => ho (fun h => nomatch h)) hs (ih hI' hO₂)
  | @uset J Γ X x i y k hh ix iy hx hm hy hl hty hJ hk ih =>
    intro I D Γo hI hO
    have hnt : ¬ Touched I D x := fun ht => ((hI.touched x ht).2.2 ix hx).1 ⟨1, none, hm⟩
    simp only [extra_uset, Code.coal] at hO ⊢
    exact .uset (by rw [hO.get hx, extra_fresh hnt]; rfl) hm (hO.get hy) (by simpa using hl)
      (by simpa using hty) hJ
      (ih (hI.cont_same (by simp [Code.binders]) (fun _ hx => by simp [Code.fv, hx])
        (fun _ hx => by simp [Code.jfv, hx]) (fun _ hx => by simpa using hx)) hO)
  | @sset J Γ X x n off y ty k hh ix iy hx hm hy hl hyt hty hJ hk ih =>
    intro I D Γo hI hO
    have hnt : ¬ Touched I D x := fun ht => ((hI.touched x ht).2.2 ix hx).1 ⟨1, none, hm⟩
    simp only [extra_sset, Code.coal] at hO ⊢
    exact .sset (by rw [hO.get hx, extra_fresh hnt]; rfl) hm (hO.get hy) (by simpa using hl)
      (by simpa using hyt) hty hJ
      (ih (hI.cont_same (by simp [Code.binders]) (fun _ hx => by simp [Code.fv, hx])
        (fun _ hx => by simp [Code.jfv, hx]) (fun _ hx => by simpa using hx)) hO)

end Lean.Compiler.LCNF.CoalSpec
