module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimDel
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The simulation of a projection of a field of a token, which takes over the reference that the
ghost of the field holds.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Ghosts.eq_of_map {β : Type} (f : FVarId × FVarId × Nat → β)
    : ∀ {gs : Ghosts}, (gs.map f).Nodup → ∀ {e e'}, e ∈ gs → e' ∈ gs → f e = f e' → e = e'
  | [], _, _, _, he, _, _ => by simp at he
  | e₀ :: gs, hnd, e, e', he, he', hf => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at he he'
    rcases he with rfl | he₁ <;> rcases he' with rfl | he₁'
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem he₁') hnd.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem he₁) hnd.1
    · exact Ghosts.eq_of_map f hnd.2 he₁ he₁' hf

theorem HeldBy.of_handles
    {Γ Γ' : RcCtx} {ρh ρh' : Heap.ValEnv} {E : List Addr}
    (h : ∀ y, varHandles Γ' ρh' y = [] ∨ ∃ y', varHandles Γ' ρh' y = varHandles Γ ρh y')
    {r : Addr} (hr : HeldBy Γ' ρh' E r)
    : HeldBy Γ ρh E r := by
  rcases hr with hr | ⟨y, hy⟩
  · exact .inl hr
  · rcases h y with h | ⟨y', h⟩
    · rw [h] at hy; cases hy
    · exact .inr ⟨y', h ▸ hy⟩

/-- A token is kept when the context of the ghosts changes without new references or pointers. -/
theorem TokInfoOk.reghost
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg Γg' : RcCtx} {gs gs' : Ghosts}
    {ρp ρp' ρpg ρpg' : Impure.ValEnv} {ρh ρh' ρhg ρhg' : Heap.ValEnv} {t : FVarId} {ti ti' : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti) (hle : TokCtx.TokLe ti ti')
    (hpt : ρp' t = ρp t) (hht : ρh' t = ρh t)
    (hf : ∀ f, ti.flag = some f → ρp' f = ρp f ∧ ρh' f = ρh f)
    (hnl' : ∀ b,
      ρh t = some (.ptr b) → (∀ r, HeldBy Γg ρhg E r → ¬ σ.Reaches (.ptr r) b)
        → ∀ r, HeldBy Γg' ρhg' E r → ¬ σ.Reaches (.ptr r) b)
    (hvar : ∀ b,
      ρh t = some (.ptr b)
        → ∀ y j,
          Γg' y = some j → ρhg' y = some (.ptr b)
            → ∃ y' j', Γg y' = some j' ∧ ρhg y' = some (.ptr b))
    (hgh : ∀ g k,
      (g, t, k) ∈ gs → k ∉ ti'.garbage → ∃ g', (g', t, k) ∈ gs' ∧ ρpg' g' = ρpg g ∧ ρhg' g' = ρhg g)
    : TokInfoOk σ₀ R E σ Γg' gs' ρp' ρpg' ρh' ρhg' t ti' := by
  obtain ⟨hty, hfl, hgar⟩ := hle
  rcases h with
    ⟨b, htb, hflag, c, pc, hpv, hne, htyv, hpr, hb, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh₀⟩
      | ⟨f, hfl₀, hte, hpe, hfv⟩
  · refine .inl ⟨
      b,
      by rw [hht]; exact htb,
      fun f hf' => ?_,
      c,
      pc,
      by rw [hpt]; exact hpv,
      hne,
      hty ▸ htyv,
      hty ▸ hpr,
      hb,
      htag,
      hlen,
      hus,
      hsc,
      hfa,
      hnl' b htb hnl,
      fun y j hy hyb => ?_,
      fun k hk hkg => ?_
    ⟩
    · rw [hfl] at hf'
      obtain ⟨h1, h2⟩ := hflag f hf'
      obtain ⟨e1, e2⟩ := hf f hf'
      exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩
    · obtain ⟨y', j', h1, h2⟩ := hvar b htb y j hy hyb
      exact hnv y' j' h1 h2
    · grind
  · obtain ⟨e1, e2⟩ := hf f hfl₀
    exact .inr ⟨
      f,
      by rw [hfl]; exact hfl₀,
      by rw [hht]; exact hte,
      by rw [hpt]; exact hpe,
      by rw [e1]; exact hfv.1,
      by rw [e2]; exact hfv.2
    ⟩

/--
Re-ghosting a token when the new ghost environments are `ghostEnv gs'.ids ρpg ρp'` and
`ghostEnv gs'.ids ρhg ρh'`: any ghost preserved in `gs'` automatically keeps its values.
-/
theorem TokInfoOk.reghost_ghostEnv
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg Γg' : RcCtx} {gs gs' : Ghosts}
    {ρp ρp' ρpg : Impure.ValEnv} {ρh ρh' ρhg : Heap.ValEnv} {t : FVarId} {ti ti' : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti) (hle : TokCtx.TokLe ti ti')
    (hpt : ρp' t = ρp t) (hht : ρh' t = ρh t)
    (hf : ∀ f, ti.flag = some f → ρp' f = ρp f ∧ ρh' f = ρh f)
    (hnl' : ∀ b,
      ρh t = some (.ptr b) → (∀ r, HeldBy Γg ρhg E r → ¬ σ.Reaches (.ptr r) b)
        → ∀ r, HeldBy Γg' (ghostEnv gs'.ids ρhg ρh') E r → ¬ σ.Reaches (.ptr r) b)
    (hvar : ∀ b,
      ρh t = some (.ptr b)
        → ∀ y j,
          Γg' y = some j → ghostEnv gs'.ids ρhg ρh' y = some (.ptr b)
            → ∃ y' j', Γg y' = some j' ∧ ρhg y' = some (.ptr b))
    (hgh : ∀ g k, (g, t, k) ∈ gs → k ∉ ti'.garbage → (g, t, k) ∈ gs')
    : TokInfoOk σ₀ R E σ Γg' gs' ρp' (ghostEnv gs'.ids ρpg ρp') ρh' (ghostEnv gs'.ids ρhg ρh')
      t ti' :=
  h.reghost hle hpt hht hf hnl' hvar fun g k hm hk =>
    have hm' := hgh g k hm hk
    have hg : g ∈ gs'.ids := List.mem_map.2 ⟨_, hm', rfl⟩
    ⟨g, hm', by simp [ghostEnv, hg], by simp [ghostEnv, hg]⟩

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/-- The variable `g`, which holds one reference, is renamed to `d`. -/
theorem FrameOk.rename
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {g d : FVarId} {i : VarInfo} (hg : Γ g = some i) (hd : Γ d = none)
    (hm : i.mode = .obj 1 false none) (hig : ¬ IsIgnoredTy i.ty)
    {pv : Impure.Val} {hv : Heap.Val} (hpg : ρp g = some pv) (hhg : ρh g = some hv)
    (hnb : ∀ x i' n e ps, Γ x = some i' → i'.mode = .obj n e (some ps) → g ∉ ps)
    : FrameOk S σ Fp ((Γ.set g none).set d (some i)) (ρp.set d pv) (ρh.set d hv) E := by
  have hdg : d ≠ g := by rintro rfl; rw [hd] at hg; cases hg
  obtain ⟨xs, hc, hxs⟩ := hF.covers
  have hdxs : d ∉ xs := fun h => by have := (hxs d).2 h; rw [hd] at this; cases this
  have hgxs : g ∈ xs := (hxs g).1 (by simp [hg])
  have hΓ'd : ((Γ.set g none).set d (some i)) d = some i := by simp
  have hΓ'y : ∀ y, y ≠ d → y ≠ g → ((Γ.set g none).set d (some i)) y = Γ y := fun y hyd hyg => by
    rw [RcCtx.set_ne _ _ hyd, RcCtx.set_ne _ _ hyg]
  have hΓ'g : ((Γ.set g none).set d (some i)) g = none := by rw [RcCtx.set_ne _ _ hdg.symm]; simp
  have hc' : Covers ((Γ.set g none).set d (some i)) (d :: xs) := ⟨
    List.nodup_cons.2 ⟨hdxs, hc.1⟩,
    fun x hx => by
      by_cases hxd : x = d
      · subst hxd; simp
      · by_cases hxg : x = g
        · subst hxg; rw [hΓ'g] at hx; cases hx
        · rw [hΓ'y x hxd hxg] at hx; exact List.mem_cons_of_mem _ (hc.2 x hx)
  ⟩
  have hvd : varHandles ((Γ.set g none).set d (some i)) (ρh.set d hv) d = varHandles Γ ρh g := by
    simp only [varHandles, hΓ'd, hg, hhg, Heap.ValEnv.set_same]
  have hfh
      : frameHandles ((Γ.set g none).set d (some i)) (ρh.set d hv) xs
        = frameHandles (Γ.set g none) ρh xs :=
    frameHandles_congr fun y hy => by
      have hyd : y ≠ d := fun h => hdxs (h ▸ hy)
      simp only [varHandles, RcCtx.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd]
  have hperm :=
    frameHandles_update (Γ := Γ) (Γ' := Γ.set g none) (ρh := ρh) (ρh' := ρh) (x := g)
      (fun y hy => by simp only [varHandles, RcCtx.set_ne _ _ hy])
      hc.1 hgxs
  rw [varHandles_of_none (by simp), List.append_nil] at hperm
  have hok
      : HeapOk S σ (E ++ frameHandles ((Γ.set g none).set d (some i)) (ρh.set d hv) (d :: xs)) := by
    refine (hF.heap_of_covers hc).perm ?_
    rw [frameHandles_cons, hvd, hfh]
    exact (hperm.trans List.perm_append_comm).append_left E
  have hne : ∀ y j, Γ y = some j → y ≠ d := fun y j hy h => by subst h; rw [hd] at hy; cases hy
  refine FrameOk.of_covers hc' hok
    (fun x i' hx => ?_)
    (fun x i' n e ps a hx hm' hxa p hp => ?_)
    ?_
    (fun x i' a hx hex hxa y j hyx hy hjig => ?_)
  · by_cases hxd : x = d
    · subst hxd
      rw [hΓ'd] at hx
      cases hx
      have hmt : i.mode ≠ .token := by rw [hm]; simp
      obtain ⟨pv', hv', hf⟩ := (VarOk_ne hmt).1 (hF.vars g i hg)
      have e1 := hf.hp
      rw [hpg] at e1
      cases e1
      have e2 := hf.hh
      rw [hhg] at e2
      cases e2
      have hmo := hf.mode
      rw [hm] at hmo
      have hmo' : ModeOk σ (ρh.set x hv) E hv i.mode := by
        rw [hm]; exact ⟨hmo.1, hmo.2.1, fun ps a hps => by cases hps⟩
      exact (VarOk_ne hmt).2 ⟨
        pv,
        hv,
        ⟨by simp, by simp, hf.rep, hf.ty, hf.hty, fun h => absurd h hig, hf.shape, hf.fp, hmo'⟩
      ⟩
    · have hxg : x ≠ g := by rintro rfl; rw [hΓ'g] at hx; cases hx
      rw [hΓ'y x hxd hxg] at hx
      refine (hF.vars x i' hx).congr (Impure.ValEnv.set_ne _ _ hxd) (Heap.ValEnv.set_ne _ _ hxd)
        fun n e ps a hm' hxa p hp => ?_
      obtain ⟨j, hj, -⟩ := hF.wf x i' n e ps a hx hm' hxa p hp
      exact Heap.ValEnv.set_ne _ _ (hne p j hj)
  · by_cases hxd : x = d
    · subst hxd; rw [hΓ'd] at hx; cases hx; rw [hm] at hm'; cases hm'
    · have hxg : x ≠ g := by rintro rfl; rw [hΓ'g] at hx; cases hx
      rw [hΓ'y x hxd hxg] at hx
      rw [Heap.ValEnv.set_ne _ _ hxd] at hxa
      obtain ⟨j, hj, hl, hji⟩ := hF.wf x i' n e ps a hx hm' hxa p hp
      have hpg' : p ≠ g := fun h => hnb x i' n e ps hx hm' (h ▸ hp)
      exact ⟨j, by rw [hΓ'y p (hne p j hj) hpg']; exact hj, hl, hji⟩
  · obtain ⟨rk, hrk⟩ := hF.ranked
    refine ⟨rk, fun x i' n e ps a hx hm' hxa p hp => ?_⟩
    by_cases hxd : x = d
    · subst hxd; rw [hΓ'd] at hx; cases hx; rw [hm] at hm'; cases hm'
    · have hxg : x ≠ g := by rintro rfl; rw [hΓ'g] at hx; cases hx
      rw [hΓ'y x hxd hxg] at hx
      rw [Heap.ValEnv.set_ne _ _ hxd] at hxa
      exact hrk x i' n e ps a hx hm' hxa p hp
  · have hxd : x ≠ d := by
      rintro rfl
      rw [hΓ'd] at hx
      cases hx
      rcases hex with ⟨n, b, h⟩ | h <;> rw [hm] at h <;> cases h
    have hxg : x ≠ g := by rintro rfl; rw [hΓ'g] at hx; cases hx
    rw [hΓ'y x hxd hxg] at hx
    rw [Heap.ValEnv.set_ne _ _ hxd] at hxa
    by_cases hyd : y = d
    · subst hyd
      rw [Heap.ValEnv.set_same, ← hhg]
      exact hF.noAlias x i' a hx hex hxa g i (Ne.symm hxg) hg hig
    · have hyg : y ≠ g := by rintro rfl; rw [hΓ'g] at hy; cases hy
      rw [hΓ'y y hyd hyg] at hy
      rw [Heap.ValEnv.set_ne _ _ hyd]
      exact hF.noAlias x i' a hx hex hxa y j hyx hy hjig

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

theorem ghostInfo_ignored : ¬ IsIgnoredTy ghostInfo.ty := by
  simp [IsIgnoredTy, ghostInfo, ImpureType.tobject, ImpureType.erased, ImpureType.void]

/-- The projection `d` of field `j` of the token `t` takes over the reference of its ghost. -/
theorem SimInvTokG.tokOproj
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {t d : FVarId} {ti : TokInfo} {j : Nat}
    (h' : _) (hti : X.toks t = some ti) (hfl : ti.flag = none) (hjg : j ∉ ti.garbage)
    (hdΓ : Γ d = none) (hdt : X.toks d = none) (hdV : d ∈ V) (hdp : ρp d = none)
    {pv : Impure.Val} {hv : Heap.Val} (hpv : (ρp t >>= (·.getObj? j)) = some pv)
    (hhv : (ρh t >>= σ.ctorOf? >>= (·.objs[j]?)) = some hv)
    : ∃ gs' ρpg' ρhg',
      SimInvTokG S consts G Init σ₀ R E V gs' ρpg' ρhg' σ
        (Γ.bind d ImpureType.tobject (.obj 1 false none))
        ((X.bindLet d (.oproj j t h')).setTok t (some { ti with garbage := j :: ti.garbage }))
        (ρp.set d pv) (ρh.set d hv) := by
  obtain ⟨a, hta, hp⟩ := hX.ptrTok hti hfl
  have hp₀ := hp
  obtain ⟨c, pc, hpt, -, -, -, ha, -, hlen, -, -, -, hnl, hnv, hgh⟩ := hp₀
  rw [hpt] at hpv
  simp only [Option.bind_eq_bind, Option.bind_some, Impure.Val.getObj?] at hpv
  rw [hta] at hhv
  simp only [Option.bind_eq_bind, Option.bind_some, Heap.State.ctorOf?, ha] at hhv
  have hjl : j < pc.objs.length := by
    rcases Nat.lt_or_ge j pc.objs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hpv; cases hpv
  obtain ⟨g, hgm, hgp, hgh'⟩ := hgh j hjl hjg
  rw [hpv] at hgp
  rw [hhv] at hgh'
  have hgid : g ∈ gs.ids := List.mem_map.2 ⟨_, hgm, rfl⟩
  have hgΓ := hX.ghost_none hgid
  have hdg : d ∉ gs.ids := hX.not_ghost hdV
  have hdgne : d ≠ g := fun h => hdg (h ▸ hgid)
  have htd : t ≠ d := by rintro rfl; rw [hdt] at hti; cases hti
  let gs' : Ghosts := gs.filter fun e => e.1 ≠ g
  have hmem' : ∀ e, e ∈ gs' ↔ e ∈ gs ∧ e.1 ≠ g := fun e => by simp [gs', List.mem_filter]
  have hids' : ∀ y, y ∈ gs'.ids ↔ y ∈ gs.ids ∧ y ≠ g := fun y => by
    simp only [Ghosts.ids, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; obtain ⟨he, hne⟩ := (hmem' e).1 he; exact ⟨⟨e, he, rfl⟩, hne⟩
    · rintro ⟨⟨e, he, rfl⟩, hne⟩; exact ⟨e, (hmem' e).2 ⟨he, hne⟩, rfl⟩
  have hsub : gs'.Sublist gs := List.filter_sublist
  have hctx
      : ((Γ.withGhosts gs.ids).set g none).set d (some ghostInfo)
        = (Γ.bind d ImpureType.tobject (.obj 1 false none)).withGhosts gs'.ids := by
    funext y
    by_cases hyd : y = d
    · subst y
      rw [RcCtx.withGhosts_of_not_mem (fun h => hdg ((hids' d).1 h).1)]
      simp [RcCtx.bind, ghostInfo, tobject_isPossibleRef]
    · rw [RcCtx.set_ne _ _ hyd]
      by_cases hyg : y = g
      · subst hyg
        rw [RcCtx.withGhosts_of_not_mem (fun h => ((hids' y).1 h).2 rfl)]
        simp [RcCtx.bind, RcCtx.set_ne _ _ hyd, hgΓ]
      · rw [RcCtx.set_ne _ _ hyg]
        by_cases hyG : y ∈ gs.ids
        · rw [RcCtx.withGhosts_of_mem hyG, RcCtx.withGhosts_of_mem ((hids' y).2 ⟨hyG, hyg⟩)]
        · rw [RcCtx.withGhosts_of_not_mem hyG,
            RcCtx.withGhosts_of_not_mem (fun h => hyG ((hids' y).1 h).1)]
          simp [RcCtx.bind, RcCtx.set_ne _ _ hyd]
  let ρpg' := ghostEnv gs'.ids ρpg (ρp.set d pv)
  let ρhg' := ghostEnv gs'.ids ρhg (ρh.set d hv)
  have hnb
      : ∀ x i' n e ps,
        (Γ.withGhosts gs.ids) x = some i' → i'.mode = .obj n e (some ps)
          → g ∉ ps := fun x i' n e ps hx hm hgps => by
    by_cases hxg : x ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hxg] at hx; cases hx; cases hm
    · rw [RcCtx.withGhosts_of_not_mem hxg] at hx
      exact hX.not_ghost (hX.backV x i' n e ps hx hm g hgps) hgid
  have hF :=
    hX.inv.frame.rename (RcCtx.withGhosts_of_mem hgid)
      (by rw [RcCtx.withGhosts_of_not_mem hdg]; exact hdΓ) rfl ghostInfo_ignored hgp hgh' hnb
  rw [hctx] at hF
  have hF' := hF.congr_ghostEnv (ρp' := ρp.set d pv) (ρh' := ρh.set d hv)
    (fun y hyg => by
      have hyd : y ≠ d := fun h => hdg (h ▸ ((hids' y).1 hyg).1)
      exact ⟨Impure.ValEnv.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd⟩)
    (fun y hy _ => by
      by_cases hyd : y = d
      · subst y; simp
      · have hyΓ : (Γ y).isSome := by simpa [RcCtx.bind, RcCtx.set_ne _ _ hyd] using hy
        obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hyΓ
        have := hX.ag y (hX.ctx_not_ghost hiy)
        simp [Impure.ValEnv.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd, this.1, this.2])
  have hΓ'y
      : ∀ y, y ≠ d → (Γ.bind d ImpureType.tobject (.obj 1 false none)) y = Γ y := fun y hy => by
    simp [RcCtx.bind, RcCtx.set_ne _ _ hy]
  have hΓ'd : (Γ.bind d ImpureType.tobject (.obj 1 false none)) d = some ghostInfo := by
    simp [RcCtx.bind, ghostInfo, tobject_isPossibleRef]
  have hvalne : ∀ y, (ρp y).isSome → y ≠ d := fun y hy h => by subst h; rw [hdp] at hy; cases hy
  have hpy : ∀ y, y ≠ d → (ρp.set d pv) y = ρp y := fun y hy => Impure.ValEnv.set_ne _ _ hy
  have hhy : ∀ y, y ≠ d → (ρh.set d hv) y = ρh y := fun y hy => Heap.ValEnv.set_ne _ _ hy
  let X' := (X.bindLet d (.oproj j t h')).setTok t (some { ti with garbage := j :: ti.garbage })
  have hX'toks : ∀ q, (X'.toks q).isSome = (X.toks q).isSome := fun q => by
    by_cases hq : q = t
    · subst hq; simp [X', TokCtx.setTok, hti]
    · simp [X', TokCtx.setTok, hq]
  have hX'tok
      : ∀ q tq,
        X'.toks q = some tq
          → ∃ tq₀,
            X.toks q = some tq₀ ∧ TokCtx.TokLe tq₀ tq
              ∧ (q = t → tq = { ti with garbage := j :: ti.garbage }) := fun q tq hq => by
    by_cases hqt : q = t
    · subst hqt
      simp only [X', TokCtx.setTok, ↓ reduceIte, Option.some.injEq] at hq
      subst hq
      exact ⟨ti, hti, ⟨rfl, rfl, fun k hk => List.mem_cons_of_mem _ hk⟩, fun _ => rfl⟩
    · simp only [X', TokCtx.setTok, hqt, ↓ reduceIte, TokCtx.bindLet_toks] at hq
      exact ⟨tq, hq, ⟨rfl, rfl, fun _ h => h⟩, fun h => absurd h hqt⟩
  have hvarg
      : ∀ y jy,
        (Γ.bind d ImpureType.tobject (.obj 1 false none)).withGhosts gs'.ids y = some jy
          → ∃ y' j', Γ.withGhosts gs.ids y' = some j' ∧ ρhg' y = ρhg y' := fun y jy hy => by
    by_cases hyg : y ∈ gs'.ids
    · exact
        ⟨y, ghostInfo, RcCtx.withGhosts_of_mem ((hids' y).1 hyg).1, by simp [ρhg', ghostEnv, hyg]⟩
    · by_cases hyd : y = d
      · subst y
        exact ⟨g, ghostInfo, RcCtx.withGhosts_of_mem hgid, by simp [ρhg', ghostEnv, hyg, hgh']⟩
      · rw [RcCtx.withGhosts_of_not_mem hyg, hΓ'y y hyd] at hy
        exact ⟨
          y,
          jy,
          hX.ctx_g hy,
          by
            simp [ρhg', ghostEnv, hyg, Heap.ValEnv.set_ne _ _ hyd,
              (hX.ag y (hX.ctx_not_ghost hy)).2]
        ⟩
  have hheld
      : ∀ r,
        HeldBy ((Γ.bind d ImpureType.tobject (.obj 1 false none)).withGhosts gs'.ids) ρhg' E r
          → HeldBy (Γ.withGhosts gs.ids) ρhg E r := fun r =>
    HeldBy.of_handles fun y => by
      cases hy : (Γ.bind d ImpureType.tobject (.obj 1 false none)).withGhosts gs'.ids y with
      | none => exact .inl (varHandles_of_none hy)
      | some jy =>
        refine .inr ?_
        by_cases hyg : y ∈ gs'.ids
        · refine ⟨y, ?_⟩
          rw [RcCtx.withGhosts_of_mem hyg] at hy
          cases hy
          simp only [varHandles, RcCtx.withGhosts_of_mem ((hids' y).1 hyg).1,
            RcCtx.withGhosts_of_mem hyg]
          simp [ρhg', ghostEnv, hyg]
        · by_cases hyd : y = d
          · subst y
            refine ⟨g, ?_⟩
            rw [RcCtx.withGhosts_of_not_mem hyg, hΓ'd] at hy
            simp only [varHandles, RcCtx.withGhosts_of_not_mem hyg, hΓ'd,
              RcCtx.withGhosts_of_mem hgid]
            simp [ρhg', ghostEnv, hyg, hgh']
          · have hyg' : y ≠ g := by
              rintro rfl
              rw [RcCtx.withGhosts_of_not_mem hyg, hΓ'y _ hyd, hgΓ] at hy
              cases hy
            have hyG : y ∉ gs.ids := fun h => hyg ((hids' y).2 ⟨h, hyg'⟩)
            refine ⟨y, ?_⟩
            simp only [varHandles, RcCtx.withGhosts_of_not_mem hyg, RcCtx.withGhosts_of_not_mem hyG,
              hΓ'y y hyd]
            simp [ρhg', ghostEnv, hyg, Heap.ValEnv.set_ne _ _ hyd, (hX.ag y hyG).2]
  refine ⟨
    gs',
    ρpg',
    ρhg',
    ⟨
      hX.gnd.sublist (hsub.map _),
      hX.gnd₂.sublist (hsub.map _),
      fun y hy => hX.gV y ((hids' y).1 hy).1,
      fun y hy => by simp [ρpg', ρhg', ghostEnv, hy],
      ⟨hF', hX.inv.foot, hX.inv.glob, hX.inv.pres⟩,
      fun y hy => ?_,
      fun q hq => ?_,
      fun q tq hq => ?_,
      fun g₁ q k hm => ?_,
      fun q q' b hqq hq hq' hqb => ?_,
      fun y q k hf => ?_,
      fun y b hyb => ?_,
      fun y hyp => ?_,
      fun y iy n e ps hy hm p hp => ?_
    ⟩
  ⟩
  · by_cases hyd : y = d
    · subst y; exact hdV
    · rw [hΓ'y y hyd] at hy; exact hX.domV y hy
  · have hq' : (X'.toks q).isSome := hq
    rw [hX'toks] at hq'
    obtain ⟨h1, h2⟩ := hX.tokV q hq'
    have hqd : q ≠ d := by rintro rfl; rw [hdt] at hq'; cases hq'
    exact ⟨h1, by rw [hΓ'y q hqd]; exact h2⟩
  · obtain ⟨tq₀, hq₀, hle, hqt⟩ := hX'tok q tq hq
    have htk := hX.toks q tq₀ hq₀
    have hqd : q ≠ d := hvalne q htk.valSome
    refine htk.reghost_ghostEnv hle (hpy q hqd) (hhy q hqd)
      (fun f hf => ?_)
      (fun _ _ hnl r hr => hnl r (hheld r hr))
      (fun b _ y jy hy hb => let ⟨y', j', h1, h2⟩ := hvarg y jy hy; ⟨y', j', h1, h2 ▸ hb⟩)
      (fun g₁ k hm hk => (hmem' _).2 ⟨hm, by
        rintro rfl
        have := Ghosts.eq_of_map (·.1) hX.gnd hm hgm rfl
        cases this
        rw [hqt rfl] at hk
        exact hk (List.mem_cons_self ..)⟩)
    · obtain ⟨b, hfb⟩ := htk.flagVal hf
      have hfd : f ≠ d := hvalne f (by rw [hfb.1]; rfl)
      exact ⟨hpy f hfd, hhy f hfd⟩
  · obtain ⟨hm₀, hg₁⟩ := (hmem' _).1 hm
    obtain ⟨tq, b, hq, hk, hqb⟩ := hX.gh g₁ q k hm₀
    have hqd : q ≠ d := by rintro rfl; rw [hdt] at hq; cases hq
    by_cases hqt : q = t
    · subst hqt
      rw [hti] at hq
      cases hq
      refine ⟨
        { ti with garbage := j :: ti.garbage },
        b,
        by simp [TokCtx.setTok],
        fun hk' => ?_,
        by rw [hhy _ hqd]; exact hqb
      ⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact hg₁ (by have := Ghosts.eq_of_map (·.2) hX.gnd₂ hm₀ hgm rfl; cases this; rfl)
      · exact hk hk'
    · exact ⟨tq, b, by simp [TokCtx.setTok, hqt, hq], hk, by rw [hhy _ hqd]; exact hqb⟩
  · have hq₁ : (X'.toks q).isSome := hq
    have hq₂ : (X'.toks q').isSome := hq'
    rw [hX'toks] at hq₁ hq₂
    clear hq hq'
    have hq := hq₁
    have hq' := hq₂
    have hqd : q ≠ d := by rintro rfl; rw [hdt] at hq; cases hq
    have hqd' : q' ≠ d := by rintro rfl; rw [hdt] at hq'; cases hq'
    rw [hhy q hqd] at hqb
    rw [hhy q' hqd']
    exact hX.dist q q' b hqq hq hq' hqb
  · by_cases hyd : y = d
    · subst y
      simp [TokCtx.setTok, TokCtx.bindLet_flds_self] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨by simp [], by rw [hpy t htd, hpt]; rfl,
        fun _ => ⟨a, by rw [hhy t htd]; exact hta⟩, fun _ b htb => ?_⟩
      rw [hhy t htd, hta] at htb
      cases htb
      refine ⟨1, c, ha, by simp [hhv], ?_⟩
      rw [hpy t htd, hpt]
      simp [Impure.Val.getObj?, hpv]
    · have hf' : X.flds y = some (q, k) := by
        simpa [X', TokCtx.setTok, TokCtx.bindLet_flds_ne _ _ hyd] using hf
      obtain ⟨hpy₀, hpq, hptr, himp⟩ := hX.flds y q k hf'
      have hqd := hvalne q hpq
      refine ⟨by rw [hpy y hyd]; exact hpy₀, by rw [hpy q hqd]; exact hpq,
        fun ⟨iq, hiq⟩ => by rw [hhy q hqd]; exact hptr ⟨iq, by rw [hΓ'y q hqd] at hiq; exact hiq⟩,
        fun hcond b hqb => ?_⟩
      rw [hpy y hyd, hhy y hyd, hpy q hqd]
      rw [hhy q hqd] at hqb
      refine himp ?_ b hqb
      rcases hcond with ⟨iq, hiq, hr⟩ | ht
      · exact .inl ⟨iq, by rw [hΓ'y q hqd] at hiq; exact hiq, hr⟩
      · have ht' : (X'.toks q).isSome := ht
        rw [hX'toks] at ht'
        exact .inr ht'
  · have hyd : y ≠ d := by rintro rfl; simp [TokCtx.setTok] at hyb
    have hyb' : X.bools y = some b := by
      simpa [X', TokCtx.setTok, TokCtx.bindLet_bools_ne _ _ hyd] using hyb
    obtain ⟨h1, h2⟩ := hX.bools y b hyb'
    exact ⟨by rw [hpy y hyd]; exact h1, by rw [hhy y hyd]; exact h2⟩
  · have hyd : y ≠ d := by rintro rfl; simp [TokCtx.setTok] at hyp
    have hyp' : X.ptrs y = true := by
      simpa [X', TokCtx.setTok, TokCtx.bindLet_ptrs_ne _ _ hyd] using hyp
    obtain ⟨b, hb⟩ := hX.ptrs y hyp'
    exact ⟨b, by rw [hhy y hyd]; exact hb⟩
  · by_cases hyd : y = d
    · subst y; rw [hΓ'd] at hy; cases hy; cases hm
    · rw [hΓ'y y hyd] at hy; exact hX.backV y iy n e ps hy hm p hp

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_tokOprojTok
    {Γ : RcCtx} {X : TokCtx} {decl : LetDecl .impure} {k : Code .impure} {t : FVarId} {ti : TokInfo}
    {j : Nat} {h} (hv : decl.value = .oproj j t h) (hdx : Γ decl.fvarId = none)
    (hdt : X.toks decl.fvarId = none) (hti : X.toks t = some ti) (hfl : ti.flag = none)
    (hjg : j ∉ ti.garbage) (hty : decl.type = ImpureType.tobject)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J (Γ.bind decl.fvarId decl.type (.obj 1 false none))
      ((X.bindLet decl.fvarId decl.value).setTok t (some { ti with garbage := j :: ti.garbage })) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.let decl k) := by
  obtain ⟨d, n, ty, v⟩ := decl
  simp only at hv hdx hdt hty ih ⊢
  subst hv hty
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_cons, List.nodup_cons, forall_eq_or_imp] at hb hnd hbV
  simp only [impureWp_unfold, Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
  obtain ⟨tv, htv, pv, hpv, -, hk⟩ := hwp
  replace hpv : (ρp t >>= (·.getObj? j)) = some pv := by simp [htv, hpv]
  obtain ⟨a, hta, hp⟩ := hX.ptrTok hti hfl
  obtain ⟨c, pc, hpt, -, -, -, ha, -, hlen, -⟩ := hp
  have hpv' := hpv
  rw [hpt] at hpv'
  simp only [Option.bind_eq_bind, Option.bind_some, Impure.Val.getObj?] at hpv'
  have hjl : j < c.objs.length := by
    rw [hlen]
    rcases Nat.lt_or_ge j pc.objs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hpv'; cases hpv'
  obtain ⟨hv, hhv⟩ : ∃ hv, (ρh t >>= σ.ctorOf? >>= (·.objs[j]?)) = some hv :=
    ⟨c.objs[j], by simp [hta, Heap.State.ctorOf?, ha, hjl]⟩
  simp only [heapWp_unfold, Heap.LetValue.wp, Option.Holds_bind]
  refine ⟨
    _,
    hta,
    c,
    by simp [Heap.State.ctorOf?, ha],
    hv,
    by simpa [hta, Heap.State.ctorOf?, ha] using hhv,
    ?_
  ⟩
  obtain ⟨gs', ρpg', ρhg', hX'⟩ := hX.tokOproj h hti hfl hjg hdx hdt hbV.1 hb.1 hpv hhv
  have hhvty : hv.HasTy ImpureType.tobject := by
    have hdctx : (Γ.bind d ImpureType.tobject (.obj 1 false none)) d =
        some ⟨.obj 1 false none, ImpureType.tobject, none⟩ := by
      simp [RcCtx.bind, tobject_isPossibleRef]
    obtain ⟨hv', hhh, hkd, -⟩ := hX'.inv.frame.valsOk d _ (hX'.ctx_g hdctx) (by simp)
    rw [(hX'.val_g hbV.1).2, Heap.ValEnv.set_same] at hhh
    cases hhh
    exact hkd
  refine ⟨hhvty,
    ih ⟨gs', ρpg', ρhg', hX'⟩ (fun z hz => ?_) hnd.2 hn.2 (fun z hz => ?_) hbV.2 (hj.set hb.1) hr hk⟩
  · have hzd : z ≠ d := fun h => hnd.1 (h ▸ hz)
    rw [Impure.ValEnv.set_ne _ _ hzd]
    exact hb.2 z hz
  · by_cases hzd : z = d
    · subst hzd; exact hbV.1
    · exact hfv z (.inr ⟨hzd, hz⟩)

end

end Lean.Compiler.LCNF.Sem
