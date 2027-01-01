module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Defs
import all Lean.Compiler.LCNF.Basic

/-!
What a rebased step of the simulation of `RcTyped` code keeps: objects that nothing held reaches
stay unchanged and unreached, and the Impure-level claims only depend on the variables of the code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ σ' : Heap.State} {R R' : List Heap.Val} {E : List Addr} {Γ Γ' : RcCtx} {ρp ρp' : Impure.ValEnv}
  {ρh ρh' : Heap.ValEnv} {xs : List FVarId}

theorem FrameOk.ptr_fp
    {Fp : Addr → Prop} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {y : FVarId} {j : VarInfo} {a : Addr} (hy : Γ y = some j) (ha : ρh y = some (.ptr a))
    : Fp a ∨ σ.Persistent a := by
  by_cases ht : j.mode = .token
  · obtain ⟨tc, hv, -, hh, -, hu⟩ := (VarOk_token ht).1 (hF.vars y j hy)
    rw [ha] at hh
    cases hh
    exact .inl (hu a rfl).2
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars y j hy)
    exact hf.fp a (by have := hf.hh; rw [ha] at this; exact (Option.some.inj this).symm)

theorem HeldBy.of_mem_frameHandles
    {Γ : RcCtx} {ρh : Heap.ValEnv} {E : List Addr} {xs : List FVarId} {r : Addr}
    (h : r ∈ E ++ frameHandles Γ ρh xs)
    : HeldBy Γ ρh E r := by
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 h; exact .inr ⟨y, hy⟩

theorem varHandles_ptr
    {Γ : RcCtx} {ρh : Heap.ValEnv} {y : FVarId} {r : Addr} (h : r ∈ varHandles Γ ρh y)
    : ∃ j, Γ y = some j ∧ ρh y = some (.ptr r) := by
  unfold varHandles at h
  split at h
  · rename_i n e b ty c a hy hv; exact ⟨_, hy, by rw [hv]; simp at h; rw [h.2]⟩
  · rename_i ty c a hy hv; exact ⟨_, hy, by rw [hv]; simp at h; rw [h]⟩
  · simp at h

/--
An object with a positive count that nothing held reaches is outside of the footprint of a step
that is rebased to the frame: it stays unchanged and unreached, and no variable points to it.
-/
theorem SimInv.unreached_after
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hc : Covers Γ xs)
    (hxs : ∀ x, (Γ x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρh xs) E σ' Γ' ρp' ρh')
    {a : Addr} {o : Heap.Obj}
    (ha : σ.heap a = some o) (hrc : o.rc ≠ 0) (hnl : ∀ r, HeldBy Γ ρh E r → ¬ σ.Reaches (.ptr r) a)
    : σ'.heap a = some o ∧ (∀ r, HeldBy Γ' ρh' E r → ¬ σ'.Reaches (.ptr r) a)
      ∧ ∀ y j, Γ' y = some j → ρh' y ≠ some (.ptr a) := by
  have hok := hinv.frame.heap_of_covers hc
  have hnp : ¬ σ.Persistent a := fun h => hrc (h.rc ha)
  have hnf : ¬ Footprint σ (frameVals ρh xs) a := by
    rintro (⟨v, hv, hr⟩ | hn)
    · obtain ⟨y, hy, hyv⟩ := mem_frameVals.1 hv
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((hxs y).2 hy)
      obtain ⟨b, rfl⟩ := hr.isPtr
      by_cases hn : j.mode = .nonref
      · exact hinv.frame.nonref_noptr hj hn b hyv
      rcases hinv.frame.prot hc hj hn hyv with hp | ⟨r, hr', hrb⟩
      · exact hnp (hp.reaches hok hr)
      · exact hnl r (HeldBy.of_mem_frameHandles hr') (hrb.trans hr)
    · rw [ha] at hn; cases hn
  have ha' : σ'.heap a = some o := hinv'.foot.unchanged a o ha hnf
  have hnp' : ¬ σ'.Persistent a := fun h => hrc (h.rc ha')
  obtain ⟨xs', hc', -⟩ := hinv'.frame.covers
  have hok' := hinv'.frame.heap_of_covers hc'
  have hout : ¬(Footprint σ (frameVals ρh xs) a ∨ σ'.Persistent a) := fun h => h.elim hnf hnp'
  refine ⟨ha', fun r hr hra => ?_, fun y j hy hya => ?_⟩
  · rcases hr with hr | ⟨y, hy⟩
    · exact hnl r (.inl hr) (hinv'.foot.reaches_back hok' hout hra)
    · obtain ⟨j, hj, hyr⟩ := varHandles_ptr hy
      exact hout (hinv'.foot.reaches hok' (hinv'.frame.ptr_fp hj hyr) hra)
  · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (show (σ'.heap a).isSome by simp [ha'])
    exact hout (hinv'.foot.reaches hok' (hinv'.frame.ptr_fp hy hya) (.refl ho'))

/-- A token survives a rebased step that keeps its values and those of its ghosts and flag. -/
theorem TokInfoOk.step
    {Γg Γg' : RcCtx} {ρpg ρpg' : Impure.ValEnv} {ρhg ρhg' : Heap.ValEnv} {ρp₁ ρp₁' : Impure.ValEnv}
    {ρh₁ ρh₁' : Heap.ValEnv} {gs : Ghosts} {t : FVarId} {ti : TokInfo}
    (hinv : SimInv S consts G Init σ₀ R E σ Γg ρpg ρhg) (hc : Covers Γg xs)
    (hxs : ∀ x, (Γg x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' Γg' ρpg' ρhg')
    (htok : TokInfoOk σ₀ R E σ Γg gs ρp₁ ρpg ρh₁ ρhg t ti) (hpt : ρp₁' t = ρp₁ t)
    (hht : ρh₁' t = ρh₁ t) (hg : ∀ g k, (g, t, k) ∈ gs → ρpg' g = ρpg g ∧ ρhg' g = ρhg g)
    (hf : ∀ f, ti.flag = some f → ρp₁' f = ρp₁ f ∧ ρh₁' f = ρh₁ f)
    : TokInfoOk σ₀ R E σ' Γg' gs ρp₁' ρpg' ρh₁' ρhg' t ti := by
  have hfv
      : ∀ b,
        (∀ f, ti.flag = some f → FlagVal ρp₁ ρh₁ f b)
          → ∀ f, ti.flag = some f → FlagVal ρp₁' ρh₁' f b := fun b h f hfl => by
    obtain ⟨h1, h2⟩ := h f hfl
    obtain ⟨e1, e2⟩ := hf f hfl
    exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  rcases htok with
    ⟨a, hta, hflag, c, pc, hpv, hne, hty, hpr, ha, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩
      | ⟨f, hfl, hte, hpe, hfval⟩
  · obtain ⟨ha', hnl', hnv'⟩ := hinv.unreached_after hc hxs hinv' ha (by simp) hnl
    refine .inl ⟨
      a,
      hht ▸ hta,
      hfv false hflag,
      c,
      pc,
      hpt ▸ hpv,
      hne,
      hty,
      hpr,
      ha',
      htag,
      hlen,
      hus,
      hsc,
      hfa,
      hnl',
      hnv',
      fun k hk hkg => ?_
    ⟩
    obtain ⟨g, hmem, h1, h2⟩ := hgh k hk hkg
    obtain ⟨e1, e2⟩ := hg g k hmem
    exact ⟨g, hmem, e1 ▸ h1, e2 ▸ h2⟩
  · exact .inr ⟨
      f,
      hfl,
      hht ▸ hte,
      hpt ▸ hpe,
      hfv true (fun f' h => by rw [hfl] at h; cases h; exact hfval) f hfl
    ⟩

/-- An object of a token that is a pointer is unchanged by a rebased step. -/
theorem TokInfoOk.heap_unchanged
    {Γg Γg' : RcCtx} {ρpg ρpg' : Impure.ValEnv} {ρhg ρhg' : Heap.ValEnv} {ρp₁ : Impure.ValEnv}
    {ρh₁ : Heap.ValEnv} {gs : Ghosts} {t : FVarId} {ti : TokInfo} {b : Addr}
    (hinv : SimInv S consts G Init σ₀ R E σ Γg ρpg ρhg) (hc : Covers Γg xs)
    (hxs : ∀ x, (Γg x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' Γg' ρpg' ρhg')
    (htok : TokInfoOk σ₀ R E σ Γg gs ρp₁ ρpg ρh₁ ρhg t ti) (hb : ρh₁ t = some (.ptr b))
    : σ'.heap b = σ.heap b := by
  rcases htok with ⟨a, hta, -, c, -, -, -, -, -, ha, -, -, -, -, -, hnl, -, -⟩ | ⟨f, -, hte, -, -⟩
  · rw [hb] at hta
    cases hta
    rw [ha]
    exact (hinv.unreached_after hc hxs hinv' ha (by simp) hnl).1
  · rw [hb] at hte; cases hte

end

theorem Impure.LetValue.wp_oproj_fact
    {sig : Sigs} {Δ : Impure.Env} {ρ : Impure.ValEnv} {ty : Expr} {v : LetValue .impure} {tr : Impure.Trace}
    {K : Impure.Post} (h : Impure.LetValue.wp sig Δ ρ ty v tr K)
    : Impure.LetValue.wp sig Δ ρ ty v tr fun tr' r =>
      (∀ i q h', v = .oproj i q h' → (ρ q >>= (·.getObj? i)) = some r) ∧ K tr' r := by
  grind [Impure.LetValue.wp, Impure.LetValue.wp_mono']

theorem Heap.LetValue.wp_oproj_fact
    {S : Sigs} {Δ : Heap.Env} {ρ : Heap.ValEnv} {ty : Expr} {v : LetValue .impure} {tr : Impure.Trace}
    {σ : Heap.State} {K : Impure.Trace → Heap.Val → Heap.State → Prop}
    (h : Heap.LetValue.wp S Δ ρ ty v tr σ fun tr' r σ' =>
      (∀ i q h', v = .oproj i q h' → (ρ q >>= σ.ctorOf? >>= (·.objs[i]?)) = some r) → K tr' r σ')
    : Heap.LetValue.wp S Δ ρ ty v tr σ K := by
  cases v
  case oproj i q h' =>
    simp only [Heap.LetValue.wp, Option.Holds_bind] at h ⊢
    obtain ⟨qv, hq, c, hc, r, hr, h⟩ := h
    exact ⟨qv, hq, c, hc, r, hr, h fun _ _ _ e => by cases e; simp [hq, hc, hr]⟩
  all_goals
    exact
      Heap.LetValue.wp_mono (Heap.Env.Le.refl _) (fun _ r σ' hr => hr fun _ _ _ e => nomatch e) h

theorem LetTyped.oproj_inv
    {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {i : Nat} {q : FVarId} {h}
    (hl : LetTyped S Γ x ty (.oproj i q h) Γ')
    : ∃ j, Γ q = some j ∧ j.IsRef := by
  cases hl with
  | oproj _ hy hj => exact ⟨_, hy, hj⟩

theorem InfoLe.isRef_or_nonref {i i' : VarInfo} (h : InfoLe i i') (hr : i'.IsRef)
    : i.IsRef ∨ i.mode = .nonref := by
  obtain ⟨-, -, hm⟩ := h
  rcases i with ⟨m, ty, c⟩
  rcases i' with ⟨m', ty', c'⟩
  simp only [VarInfo.IsRef] at hr hm ⊢
  cases m <;> cases m' <;> simp_all

/-- A `let` followed by a weakening only weakens the other variables. -/
theorem Weak.of_drops
    {Γ Γ' Γ'' : RcCtx} {x : FVarId} (hW : Weak Γ (Γ'.set x none)) (hd : Γ'.DropsTo Γ'')
    : Weak Γ (Γ''.set x none) := by
  intro y j hy
  have hyx : y ≠ x := by rintro rfl; simp at hy
  rw [RcCtx.set_ne _ _ hyx] at hy
  obtain ⟨i', hi', hle'⟩ := hd.weak y j hy
  obtain ⟨i, hi, hle⟩ := hW y i' (by rw [RcCtx.set_ne _ _ hyx]; exact hi')
  exact ⟨i, hi, hle.trans hle'⟩

end Lean.Compiler.LCNF.Sem
