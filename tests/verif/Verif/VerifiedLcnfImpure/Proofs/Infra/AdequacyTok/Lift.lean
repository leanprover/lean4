module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Step
import all Lean.Compiler.LCNF.Basic

/-!
Lifting a rebased step of the simulation of `RcTyped` code, which neither mentions the tokens nor
their ghosts, to the invariant of `RcTypedTok` code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- A token whose `flag` field is `some f` guarantees that `f` holds a boolean flag value. -/
theorem TokInfoOk.flagVal
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg : RcCtx} {gs : Ghosts}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv} {t : FVarId} {ti : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti)
    {f : FVarId} (hf : ti.flag = some f)
    : ∃ b, FlagVal ρp ρh f b := by
  rcases h with ⟨-, -, hfl, -⟩ | ⟨f', hf', -, -, hfv⟩
  · exact ⟨false, hfl f hf⟩
  · rw [hf] at hf'; cases hf'; exact ⟨true, hfv⟩

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ σ' : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ Γ' : RcCtx} {X X' : TokCtx} {ρp ρp' ρpg ρpg' : Impure.ValEnv} {ρh ρh' ρhg ρhg' : Heap.ValEnv}

theorem FieldsKept.of_withGhosts
    {Γ : RcCtx} {gs : List FVarId} {ρh ρhg : Heap.ValEnv}
    (hk : FieldsKept (Γ.withGhosts gs) ρhg σ σ') (hng : ∀ y i, Γ y = some i → y ∉ gs)
    (hag : ∀ y, y ∉ gs → ρhg y = ρh y)
    {q : FVarId} {i' : VarInfo} {b : Addr} {rc : Nat} {c : Heap.Ctor} (hq : Γ q = some i')
    (hr : i'.IsRef) (hqb : ρh q = some (.ptr b)) (hbc : σ.heap b = some ⟨rc, .ctor c⟩)
    : ∃ rc' c', σ'.heap b = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs := by
  have hqg := hng q i' hq
  have hm : i'.mode ≠ .nonref ∧ i'.mode ≠ .token := by
    unfold VarInfo.IsRef at hr; split at hr <;> simp_all
  exact hk q i' b rc c (by rw [RcCtx.withGhosts_of_not_mem hqg]; exact hq) hm.1 hm.2
    (by rw [hag q hqg]; exact hqb) hbc

namespace SimInvTokG

theorem not_ghost
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) {y : FVarId} (hy : y ∈ V)
    : y ∉ gs.ids := fun hg =>
  hX.gV y hg hy

theorem ghost_none
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) {g : FVarId} (hg : g ∈ gs.ids)
    : Γ g = none := by
  cases h : Γ g with
  | none => rfl
  | some _ => exact absurd (hX.domV g (by simp [h])) (hX.gV g hg)

theorem ctx_not_ghost
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {y : FVarId} {i : VarInfo} (hy : Γ y = some i)
    : y ∉ gs.ids :=
  hX.not_ghost (hX.domV y (by simp [hy]))

theorem ctx_g
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {y : FVarId} {i : VarInfo} (hy : Γ y = some i)
    : Γ.withGhosts gs.ids y = some i := by
  rw [RcCtx.withGhosts_of_not_mem (hX.ctx_not_ghost hy)]; exact hy

theorem val_g
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh) {y : FVarId} (hy : y ∈ V)
    : ρpg y = ρp y ∧ ρhg y = ρh y :=
  hX.ag y (hX.not_ghost hy)

/--
A step of the frame extended by the ghosts that keeps the tokens, their flags, and the ghosts.
-/
theorem lift
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ x, ((Γ.withGhosts gs.ids) x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ'.withGhosts gs.ids) ρpg' ρhg')
    (hag' : ∀ y, y ∉ gs.ids → ρpg' y = ρp' y ∧ ρhg' y = ρh' y)
    (hgv : ∀ g ∈ gs.ids, ρpg' g = ρpg g ∧ ρhg' g = ρhg g) (hdom' : ∀ y, (Γ' y).isSome → y ∈ V)
    (hback' : ∀ y i n e ps, Γ' y = some i → i.mode = .obj n e (some ps) → ∀ p ∈ ps, p ∈ V)
    (htoks' : X'.toks = X.toks) (htokΓ : ∀ t, (X.toks t).isSome → Γ' t = none)
    (hkeepT : ∀ t ti, X.toks t = some ti → ρp' t = ρp t ∧ ρh' t = ρh t)
    (hkeepF : ∀ t ti f, X.toks t = some ti → ti.flag = some f → ρp' f = ρp f ∧ ρh' f = ρh f)
    (hflds' : ∀ y q k, X'.flds y = some (q, k) → FldOk σ' Γ' X' ρp' ρh' y q k)
    (hbools' : ∀ y b, X'.bools y = some b → FlagVal ρp' ρh' y b)
    (hptrs' : ∀ y, X'.ptrs y = true → ∃ a, ρh' y = some (.ptr a))
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg' ρhg' σ' Γ' X' ρp' ρh' where
  gnd := hX.gnd
  gnd₂ := hX.gnd₂
  gV := hX.gV
  ag := hag'
  inv := hX.inv.unbase hxs hinv'
  domV := hdom'
  tokV t ht := by rw [htoks'] at ht; exact ⟨(hX.tokV t ht).1, htokΓ t ht⟩
  toks t ti hti := by
    rw [htoks'] at hti
    exact TokInfoOk.step hX.inv hc hxs hinv' (hX.toks t ti hti) (hkeepT t ti hti).1
      (hkeepT t ti hti).2
      (fun g k hm => hgv g (List.mem_map.2 ⟨_, hm, rfl⟩))
      (fun f hf => hkeepF t ti f hti hf)
  gh g t k hm := by
    obtain ⟨ti, a, hti, hk, hta⟩ := hX.gh g t k hm
    exact ⟨ti, a, by rw [htoks']; exact hti, hk, by rw [(hkeepT t ti hti).2]; exact hta⟩
  dist t t' a htt' ht ht' hta := by
    rw [htoks'] at ht ht'
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨ti', hti'⟩ := Option.isSome_iff_exists.1 ht'
    rw [(hkeepT t ti hti).2] at hta
    rw [(hkeepT t' ti' hti').2]
    exact hX.dist t t' a htt' ht ht' hta
  flds := hflds'
  bools := hbools'
  ptrs := hptrs'
  backV := hback'

/--
A field fact carried over a step that keeps the values of `y`, the field of `q`, and the object
fields.
-/
theorem carry
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ x, ((Γ.withGhosts gs.ids) x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ'.withGhosts gs.ids) ρpg' ρhg')
    {y q : FVarId} {k : Nat} (hf : FldOk σ Γ X ρp ρh y q k) (hy : ρp' y = ρp y ∧ ρh' y = ρh y)
    (hqp : (ρp q).isSome → (ρp' q).isSome)
    (hqo : (ρp' q).bind (·.getObj? k) = (ρp q).bind (·.getObj? k)) (hqh : ρh' q = ρh q)
    (hWdom : ∀ i', Γ' q = some i' → ∃ i, Γ q = some i)
    (hW : ∀ i', Γ' q = some i' → i'.IsRef → ∃ i, Γ q = some i ∧ (i.IsRef ∨ i.mode = .nonref))
    (htq : (X'.toks q).isSome → (X.toks q).isSome)
    (hkept : ∀ i' b rc c,
      Γ' q = some i' → i'.IsRef → ρh q = some (.ptr b) → σ.heap b = some ⟨rc, .ctor c⟩
        → ∃ rc' c', σ'.heap b = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs)
    : FldOk σ' Γ' X' ρp' ρh' y q k := by
  obtain ⟨hpy, hpq, hptr, himp⟩ := hf
  refine ⟨by rw [hy.1]; exact hpy, hqp hpq, fun ⟨i', hi'⟩ => ?_, fun hcond b hqb => ?_⟩
  · rw [hqh]; exact hptr (hWdom i' hi')
  rw [hqh] at hqb
  rw [hy.2, hqo, hy.1]
  rcases hcond with ⟨i'', hi'', hir''⟩ | htq'
  · obtain ⟨i, hi, hle⟩ := hW i'' hi'' hir''
    rcases hle with hir | hn'
    · obtain ⟨rc, c, hbc, hci, hpi⟩ := himp (.inl ⟨i, hi, hir⟩) b hqb
      obtain ⟨rc', c', hbc', hobjs⟩ := hkept i'' b rc c hi'' hir'' hqb hbc
      exact ⟨rc', c', hbc', by rw [hobjs]; exact hci, hpi⟩
    · have hnr := hX.inv.frame.nonref_noptr (y := q) (hX.ctx_g hi) hn' b
      rw [(hX.ag q (hX.ctx_not_ghost hi)).2] at hnr
      exact absurd hqb hnr
  · have htq₀ := htq htq'
    obtain ⟨rc, c, hbc, hci, hpi⟩ := himp (.inr htq₀) b hqb
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 htq₀
    have hu := TokInfoOk.heap_unchanged hX.inv hc hxs hinv' (hX.toks q ti hti) hqb
    exact ⟨rc, c, by rw [hu]; exact hbc, hci, hpi⟩

/--
A step that keeps the environments, the tokens and the facts, and only weakens the context or
takes more references, with a heap step that keeps the object fields of the context.
-/
theorem liftSame
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ x, ((Γ.withGhosts gs.ids) x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ'.withGhosts gs.ids) ρpg ρhg)
    (hdom' : ∀ y, (Γ' y).isSome → (Γ y).isSome)
    (hback' : ∀ y i n e ps, Γ' y = some i → i.mode = .obj n e (some ps) → ∀ p ∈ ps, p ∈ V)
    (hW : ∀ q i', Γ' q = some i' → i'.IsRef → ∃ i, Γ q = some i ∧ (i.IsRef ∨ i.mode = .nonref))
    (hkept : FieldsKept (Γ'.withGhosts gs.ids) ρhg σ σ')
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ' Γ' X ρp ρh := by
  have hng : ∀ y i, Γ' y = some i → y ∉ gs.ids := fun y i hy =>
    hX.not_ghost (hX.domV y (hdom' y (by simp [hy])))
  refine hX.lift hc hxs hinv' hX.ag
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun y hy => hX.domV y (hdom' y hy))
    hback' rfl
    (fun t ht => ?_)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    (fun y q k hf =>
      hX.carry hc hxs hinv' (hX.flds y q k hf) ⟨rfl, rfl⟩ id rfl rfl
        (fun i' hi' => Option.isSome_iff_exists.1 (hdom' q (by simp [hi'])))
        (hW q) id
        fun i' b rc c hq hr hqb hbc =>
          FieldsKept.of_withGhosts hkept hng (fun y hy => (hX.ag y hy).2) hq hr hqb hbc)
    hX.bools
    hX.ptrs
  cases h : Γ' t with
  | none => rfl
  | some _ =>
    have := hdom' t (by simp [h])
    rw [(hX.tokV t ht).2] at this
    cases this

end SimInvTokG

end

end Lean.Compiler.LCNF.Sem
