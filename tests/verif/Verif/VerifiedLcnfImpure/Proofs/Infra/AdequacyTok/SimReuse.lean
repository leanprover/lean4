module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimConvert
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The simulation of a jump to a join point with an exclusive parameter, which takes over the
exclusive argument.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_jmpReuseTok
    {Γ : RcCtx} {X : TokCtx} {j : FVarId} {ji : JInfoTok} {rp : Param .impure} {a : FVarId}
    {ia : VarInfo} (hji : J j = some ji) (hkind : ji.kind = .reuse) (hps : ji.params.toList = [rp])
    (ha : Γ a = some ia) (hm : ia.mode = .obj 1 true none) (hfit : ArgFits Γ (.fvar a) rp.type)
    (hd : (Γ.set a none).DropsTo ji.ctx) (hJT : X.JumpsTo ji)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.jmp j #[.fvar a]) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs₀, ρpg₀, ρhg₀, hX₀⟩ := hX
  obtain ⟨hwfji, -, hpV, ρp', ρh', hag, hJX⟩ := hj j ji hji
  obtain ⟨hwfc, hpfresh, -, -, htokw, hfldw, hfldp⟩ := hwfji
  have haV := hX₀.domV a (by simp [ha])
  have hag₀ := hX₀.val_g haV
  obtain ⟨pv, hv, hfa⟩ :=
    hX₀.inv.frame.facts (hX₀.ctx_g ha) (by unfold VarInfo.IsLive; rw [hm]; trivial)
  have hpa : ρp a = some pv := by rw [← hag₀.1]; exact hfa.hp
  have hha : ρh a = some hv := by rw [← hag₀.2]; exact hfa.hh
  simp only [impureWp_unfold, Impure.ValEnv.evalArgs, List.mapM_cons, List.mapM_nil, Impure.ValEnv.evalArg,
      hpa]
    at hwp
  simp only [heapWp_unfold, Heap.ValEnv.evalArgs, List.mapM_cons, List.mapM_nil,
    Heap.ValEnv.evalArg, hha]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hwp ⊢
  have hsize : ji.params.size = 1 := by rw [← Array.length_toList, hps]; rfl
  refine hJX tr [pv] [hv] σ (by simp [hsize]) (by simp [hsize]) hwp fun htys => ?_
  rw [hps] at htys
  have hty : pv.HasTy rp.type := htys.1
  have hrfresh := hpfresh rp (by rw [hps]; simp)
  have hrV : rp.fvarId ∈ V := hpV rp (by rw [hps]; simp)
  have hjca : ji.ctx a = none := by
    cases h : ji.ctx a with
    | none => rfl
    | some i => obtain ⟨i₀, hi₀, -⟩ := hd.weak a i h; simp at hi₀
  have hbody : ji.bodyCtx = ji.ctx.bind rp.fvarId rp.type (.obj 1 true none) := by
    simp only [JInfoTok.bodyCtx, hkind, hps]
  have hbodyTok : ji.bodyTokCtx = { toks := ji.toks, flds := ji.flds } := by
    simp only [JInfoTok.bodyTokCtx, hkind]
  have hρp : ρp'.bindAll ji.params.toList [pv] = ρp'.set rp.fvarId pv := by rw [hps]; rfl
  have hρh : ρh'.bindAll ji.params.toList [hv] = ρh'.set rp.fvarId hv := by rw [hps]; rfl
  rw [hbody, hbodyTok, hρp, hρh]
  let X₁ : TokCtx := { toks := ji.toks, flds := ji.flds }
  have hXd : X.DropsTo X₁ := by
    refine ⟨hJT.1, fun y f hf => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    obtain ⟨q, k⟩ := f
    refine hJT.2 y q k hf fun hq => ?_
    obtain ⟨G, t, f, hk, -⟩ := hfldp y q k hf hq
    rw [hkind] at hk
    cases hk
  let Γ₂ := ji.ctx.set a (some ia)
  have hW₂ : Weak Γ Γ₂ := fun y i hy => by
    by_cases hya : y = a
    · subst hya
      simp only [Γ₂, RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      exact ⟨_, ha, InfoLe.refl _⟩
    · simp only [Γ₂, RcCtx.set_ne _ _ hya] at hy
      obtain ⟨i₀, hi₀, hle⟩ := hd.weak y i hy
      rw [RcCtx.set_ne _ _ hya] at hi₀
      exact ⟨i₀, hi₀, hle⟩
  have hWj : Weak Γ ji.ctx := fun y i hy => by
    obtain ⟨i₀, hi₀, hle⟩ := hd.weak y i hy
    have hya : y ≠ a := by rintro rfl; rw [hjca] at hy; cases hy
    rw [RcCtx.set_ne _ _ hya] at hi₀
    exact ⟨i₀, hi₀, hle⟩
  have hwf₂ : Γ₂.WF := fun x i n e ps hx hm' p hp => by
    by_cases hxa : x = a
    · subst hxa
      simp only [Γ₂, RcCtx.set_same, Option.some.injEq] at hx
      subst hx
      rw [hm] at hm'
      cases hm'
    · simp only [Γ₂, RcCtx.set_ne _ _ hxa] at hx
      obtain ⟨j', hj', h1, h2⟩ := hwfc x i n e ps hx hm' p hp
      have hpa : p ≠ a := by rintro rfl; rw [hjca] at hj'; cases hj'
      exact ⟨j', by simp only [Γ₂, RcCtx.set_ne _ _ hpa]; exact hj', h1, h2⟩
  have hY := hX₀.weaken hW₂ hwf₂ hXd
  generalize Ghosts.keep X₁ gs₀ = gs at hY
  generalize ghostEnv gs.ids ρpg₀ ρp = ρpg at hY
  generalize ghostEnv gs.ids ρhg₀ ρh = ρhg at hY
  have hag₁ := hY.val_g haV
  have hrg : rp.fvarId ∉ gs.ids := hY.not_ghost hrV
  have hrΓ : ji.ctx rp.fvarId = none := hrfresh.1
  have hag₂ : ∀ y, y ∉ gs.ids → ρpg y = ρp y ∧ ρhg y = ρh y := hY.ag
  have hΓ₂a : Γ₂ a = some ia := by simp [Γ₂]
  obtain ⟨xs, hc, hxs⟩ := hY.inv.frame.covers
  have hcons₀ : Γ₂.consumeN a 1 = some ji.ctx := by
    rcases ia with ⟨m, ty, ct⟩
    simp only at hm
    subst hm
    simp only [RcCtx.consumeN, Γ₂, RcCtx.set_same, Nat.le_refl, ↓ reduceIte, Mode.obj?]
    simp only [and_self, ↓ reduceIte, Option.map_none, Option.some.injEq]
    funext y
    by_cases hya : y = a
    · subst hya; simp [hjca]
    · simp [RcCtx.set, hya]
  have hcons : (Γ₂.withGhosts gs.ids).consumeN a 1 = some (ji.ctx.withGhosts gs.ids) := by
    rw [RcCtx.consumeN_withGhosts (hY.ctx_not_ghost hΓ₂a), hcons₀]; rfl
  have hheap :=
    consume_heap (L := E) (M := []) hcons hY.inv.frame.valsOk (by rw [hag₁.2]; exact hha) hc
      (by simpa using hY.inv.frame.heap_of_covers hc)
  simp only [List.append_nil] at hheap
  have hWg : Weak (Γ₂.withGhosts gs.ids) (ji.ctx.withGhosts gs.ids) := consumeN_weak hcons
  have hF₁ := hY.inv.frame.weakP hWg (hwfc.withGhosts.ptrWF ρhg)
  obtain ⟨xs', hc', hxs'⟩ := hF₁.covers
  have hheap' : HeapOk S σ (E ++ frameHandles (ji.ctx.withGhosts gs.ids) ρhg xs' ++ hv.addrs) :=
    hheap.perm (List.Perm.append_right _
      (List.Perm.append_left _
        (frameHandles_perm_of_covers ⟨hc.1, fun z hz => hc.2 z (hWg.isSome hz)⟩ hc')))
  have hrxs' : rp.fvarId ∉ xs' := fun h => by
    have := (hxs' _).2 h; rw [RcCtx.withGhosts_of_not_mem hrg, hrΓ] at this; cases this
  have hiaig : ¬ IsIgnoredTy ia.ty := fun h => by have := hfa.ign h; rw [hm] at this; cases this
  have hhty : hv.HasTy rp.type := by
    obtain ⟨i', hi', hiff, -⟩ := hfit
    rw [ha] at hi'
    cases hi'
    exact Heap.Val.hasTy_of_valRep hty (hfa.hty.kindOk.trans hiff) hfa.rep
  have hmo := hfa.mode
  rw [hm] at hmo
  have hjg₂
      : ∀ y j,
        (ji.ctx.withGhosts gs.ids) y = some j
          → y ≠ a ∧ Γ₂.withGhosts gs.ids y = some j := fun y j hy => by
    have hya : y ≠ a := by
      rintro rfl
      rw [RcCtx.withGhosts_of_not_mem (hY.ctx_not_ghost hΓ₂a), hjca] at hy
      cases hy
    refine ⟨hya, ?_⟩
    by_cases hyg : y ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hyg] at hy ⊢; exact hy
    · rw [RcCtx.withGhosts_of_not_mem hyg] at hy ⊢; simp only [Γ₂, RcCtx.set_ne _ _ hya]; exact hy
  have hρhga : ρhg a = some hv := by rw [hag₁.2]; exact hha
  have hF₂ :=
    hF₁.bind_unbacked (ty := rp.type) hc' hrxs' (.inr ⟨true, rfl⟩) hheap' hfa.rep hty hhty
      (fun h => by cases h)
      hfa.fp
      (fun _ => hmo.2.1 rfl |>.2.2)
      (fun _ b hb y j hy hjig hyb => by
        obtain ⟨hya, hy₂⟩ := hjg₂ y j hy
        exact hY.inv.frame.noAlias a ia b
          (RcCtx.withGhosts_of_not_mem (hY.ctx_not_ghost hΓ₂a) ▸ hΓ₂a) (.inl ⟨1, none, hm⟩)
          (by rw [hρhga, hb]) y j hya hy₂ hjig hyb)
      (fun _ b hb y j hy hex hyb => by
        obtain ⟨hya, hy₂⟩ := hjg₂ y j hy
        exact hY.inv.frame.noAlias y j b hy₂ hex hyb a ia (Ne.symm hya)
          (RcCtx.withGhosts_of_not_mem (hY.ctx_not_ghost hΓ₂a) ▸ hΓ₂a) hiaig (by rw [hρhga, hb]))
  rw [RcCtx.bind_withGhosts hrg] at hF₂
  have hΓb
      : ∀ y,
        y ≠ rp.fvarId
          → (ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)) y = ji.ctx y := fun y hy => by
    simp [RcCtx.bind, RcCtx.set_ne _ _ hy]
  let ρpgB := ghostEnv gs.ids ρpg (Impure.ValEnv.set ρp' rp.fvarId pv)
  let ρhgB := ghostEnv gs.ids ρhg (Heap.ValEnv.set ρh' rp.fvarId hv)
  have hagB
      : ∀ y,
        (((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) y).isSome
          → Impure.ValEnv.set ρpg rp.fvarId pv y = ρpgB y
            ∧ Heap.ValEnv.set ρhg rp.fvarId hv y = ρhgB y :=
    ghostEnv_agree (Γ := ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)) (gs' := gs.ids)
    (ρpg := Impure.ValEnv.set ρpg rp.fvarId pv) (ρpg' := ρpg) (ρp' := Impure.ValEnv.set ρp' rp.fvarId pv)
    (ρhg := Heap.ValEnv.set ρhg rp.fvarId hv) (ρhg' := ρhg) (ρh' := Heap.ValEnv.set ρh' rp.fvarId hv)
    (fun y hyg => by
      have hyr : y ≠ rp.fvarId := fun h => hrg (h ▸ hyg)
      exact ⟨Impure.ValEnv.set_ne _ _ hyr, Heap.ValEnv.set_ne _ _ hyr⟩)
    (fun y hy hyg => by
      by_cases hyr : y = rp.fvarId
      · subst hyr; simp
      · rw [hΓb y hyr] at hy
        obtain ⟨_, h2, h4⟩ := hag y (.inl hy)
        simp [Impure.ValEnv.set_ne _ _ hyr, Heap.ValEnv.set_ne _ _ hyr,
          (hag₂ y hyg).1, (hag₂ y hyg).2, h2, h4])
  have hF₄ := hF₂.congr_env hagB
  have hrt : ∀ t, (ji.toks t).isSome → t ≠ rp.fvarId := fun t ht h => by
    rw [h, hrfresh.2] at ht; cases ht
  have hrc : ∀ y, (ji.ctx y).isSome → y ≠ rp.fvarId := fun y hy h => by rw [h, hrΓ] at hy; cases hy
  have hpB : ∀ y, y ≠ rp.fvarId → Impure.ValEnv.set ρp' rp.fvarId pv y = ρp' y := fun y hy =>
    Impure.ValEnv.set_ne _ _ hy
  have hhB : ∀ y, y ≠ rp.fvarId → Heap.ValEnv.set ρh' rp.fvarId hv y = ρh' y := fun y hy =>
    Heap.ValEnv.set_ne _ _ hy
  have hΓbg
      : ∀ y,
        y ≠ rp.fvarId
          → ((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) y
            = (ji.ctx.withGhosts gs.ids) y := fun y hy => by
    by_cases hyg : y ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hyg, RcCtx.withGhosts_of_mem hyg]
    · rw [RcCtx.withGhosts_of_not_mem hyg, RcCtx.withGhosts_of_not_mem hyg, hΓb y hy]
  have hρhgB
      : ∀ y,
        y ≠ rp.fvarId
          → (((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) y).isSome
          → ρhgB y = ρhg y := fun y hy h => by
    rw [← (hagB y h).2, Heap.ValEnv.set_ne _ _ hy]
  have hvarB
      : ∀ y,
        varHandles ((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) ρhgB y
            = []
          ∨ ∃ y',
            varHandles ((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) ρhgB y
              = varHandles (Γ₂.withGhosts gs.ids) ρhg y' := by
    intro y
    cases hy : ((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) y with
    | none => exact .inl (varHandles_of_none hy)
    | some iy =>
      refine .inr ?_
      by_cases hyr : y = rp.fvarId
      · subst hyr
        refine ⟨a, ?_⟩
        have hrB : ρhgB rp.fvarId = some hv := by
          rw [← (hagB _ (Option.isSome_iff_exists.2 ⟨_, hy⟩)).2]; simp
        unfold varHandles
        rw [hrB, hρhga, RcCtx.withGhosts_of_not_mem (hY.ctx_not_ghost hΓ₂a), hΓ₂a,
          RcCtx.withGhosts_of_not_mem hrg]
        simp only [RcCtx.bind, RcCtx.set_same]
        rcases ia with ⟨m, ty, ct⟩
        simp only at hm
        subst hm
        cases hpr : rp.type.isPossibleRef
        · cases hv with
          | ptr b => exact absurd rfl (hhty.not_ptr_of_not_possibleRef hpr b)
          | _ => simp
        · cases hv <;> simp
      · refine ⟨y, ?_⟩
        obtain ⟨-, hy₂⟩ := hjg₂ y iy (by rw [← hΓbg y hyr]; exact hy)
        unfold varHandles
        rw [hρhgB y hyr (Option.isSome_iff_exists.2 ⟨_, hy⟩), hy, hy₂]
  have hheldB
      : ∀ r,
        HeldBy ((ji.ctx.bind rp.fvarId rp.type (.obj 1 true none)).withGhosts gs.ids) ρhgB E r
          → HeldBy (Γ₂.withGhosts gs.ids) ρhg E r := fun r =>
    HeldBy.of_handles hvarB
  refine ⟨
    by rw [hps]; exact ⟨hhty, trivial⟩,
    gs,
    ρpgB,
    ρhgB,
    ⟨
      hY.gnd,
      hY.gnd₂,
      hY.gV,
      fun y hy => by simp [ρpgB, ρhgB, ghostEnv, hy],
      ⟨hF₄, hY.inv.foot, hY.inv.glob, hY.inv.pres⟩,
      fun y hy => ?_,
      fun t ht => ?_,
      fun t ti hti => ?_,
      fun g t k hm => ?_,
      fun t t' b htt' ht ht' htb => ?_,
      fun y q k hf => ?_,
      fun _ _ h => (by cases h),
      fun _ h => (by cases h),
      fun y i n e ps hy hm' p hp => ?_
    ⟩
  ⟩
  · by_cases hyr : y = rp.fvarId
    · rw [hyr]; exact hrV
    · rw [hΓb y hyr] at hy; exact hX₀.domV y (hWj.isSome hy)
  · have ht' : (ji.toks t).isSome := ht
    obtain ⟨h1, -⟩ := hY.tokV t ht'
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 ht'
    refine ⟨h1, ?_⟩
    rw [hΓb t (hrt t ht'), (htokw t ti hti).1]
  · have hti' : ji.toks t = some ti := hti
    have htr := hrt t (by simp [hti'])
    obtain ⟨-, e1, e2⟩ := hag t (.inr (by simp [hti']))
    refine (hY.toks t ti hti').reghost_ghostEnv ⟨rfl, rfl, fun _ h => h⟩ (by rw [hpB t htr, e1])
      (by rw [hhB t htr, e2])
      (fun f hf => ?_)
      (fun b _ hnl r hr => hnl r (hheldB r hr))
      (fun b _ y j hy hyb => ?_)
      (fun _ _ hm _ => hm)
    · have hfc := (htokw t ti hti').2 f hf
      obtain ⟨-, f1, f2⟩ := hag f (.inl hfc)
      exact ⟨by rw [hpB f (hrc f hfc), f1], by rw [hhB f (hrc f hfc), f2]⟩
    · change ρhgB y = _ at hyb
      by_cases hyr : y = rp.fvarId
      · subst hyr
        have hrB : ρhgB rp.fvarId = some hv := by
          rw [← (hagB _ (Option.isSome_iff_exists.2 ⟨_, hy⟩)).2]; simp
        rw [hrB] at hyb
        exact ⟨
          a,
          ia,
          RcCtx.withGhosts_of_not_mem (hY.ctx_not_ghost hΓ₂a) ▸ hΓ₂a,
          by rw [hρhga]; exact hyb
        ⟩
      · obtain ⟨-, hy₂⟩ := hjg₂ y j (by rw [← hΓbg y hyr]; exact hy)
        exact ⟨y, j, hy₂, by rw [← hρhgB y hyr (Option.isSome_iff_exists.2 ⟨_, hy⟩)]; exact hyb⟩
  · obtain ⟨ti, b, hti, hk, hb⟩ := hY.gh g t k hm
    have hti' : ji.toks t = some ti := hti
    obtain ⟨-, -, e2⟩ := hag t (.inr (by simp [hti']))
    exact ⟨ti, b, hti, hk, by rw [hhB t (hrt t (by simp [hti'])), ← e2]; exact hb⟩
  · have ht₁ : (ji.toks t).isSome := ht
    have ht₂ : (ji.toks t').isSome := ht'
    obtain ⟨-, -, e2⟩ := hag t (.inr ht₁)
    obtain ⟨-, -, e2'⟩ := hag t' (.inr ht₂)
    rw [hhB t (hrt t ht₁), ← e2] at htb
    rw [hhB t' (hrt t' ht₂), ← e2']
    exact hY.dist t t' b htt' ht ht' htb
  · have hf' : ji.flds y = some (q, k) := hf
    obtain ⟨hyc, hqc⟩ := hfldw y q k hf'
    have hqc' : (ji.ctx q).isSome ∨ (ji.toks q).isSome := by
      rcases hqc with h | h | h
      · exact .inl h
      · exact .inr h
      · obtain ⟨G, t, f, hk, -⟩ := hfldp y q k hf' h; rw [hkind] at hk; cases hk
    have hqr : q ≠ rp.fvarId := by
      rcases hqc' with h | h
      · exact hrc q h
      · exact hrt q h
    obtain ⟨-, y1, y2⟩ := hag y (.inl hyc)
    obtain ⟨-, q1, q2⟩ := hag q hqc'
    obtain ⟨h1, h2, hptr, himp⟩ := hY.flds y q k hf'
    refine ⟨
      by rw [hpB y (hrc y hyc), ← y1]; exact h1,
      by rw [hpB q hqr, ← q1]; exact h2,
      fun ⟨i, hi⟩ => by
        rw [hΓb q hqr] at hi
        have hqa : q ≠ a := by rintro rfl; rw [hjca] at hi; cases hi
        obtain ⟨b, hqb⟩ := hptr ⟨i, by simp only [Γ₂, RcCtx.set_ne _ _ hqa]; exact hi⟩
        exact ⟨b, by rw [hhB q hqr, ← q2]; exact hqb⟩,
      fun hcond b hqb => ?_
    ⟩
    rw [hhB q hqr, ← q2] at hqb
    rw [hhB y (hrc y hyc), ← y2, hpB q hqr, ← q1, hpB y (hrc y hyc), ← y1]
    refine himp ?_ b hqb
    rcases hcond with ⟨i, hi, hir⟩ | h
    · rw [hΓb q hqr] at hi
      have hqa : q ≠ a := by rintro rfl; rw [hjca] at hi; cases hi
      exact .inl ⟨i, by simp only [Γ₂, RcCtx.set_ne _ _ hqa]; exact hi, hir⟩
    · exact .inr h
  · have hyr : y ≠ rp.fvarId := by
      rintro rfl
      simp only [RcCtx.bind, RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      simp only at hm'
      split at hm' <;> cases hm'
    rw [hΓb y hyr] at hy
    obtain ⟨jp, hjp, -⟩ := hwfc y i n e ps hy hm' p hp
    exact hX₀.domV p (hWj.isSome (by simp [hjp]))

end

end Lean.Compiler.LCNF.Sem
