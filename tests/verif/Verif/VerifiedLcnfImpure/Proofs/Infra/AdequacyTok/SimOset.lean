module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimOproj
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The simulation of `oset` on a token: the reference of the stored value moves to a fresh ghost.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem FVarId.exists_fresh (l : List FVarId) : ∃ g : FVarId, g ∉ l := by
  let f : FVarId → Nat := fun x =>
    match x.name with
    | .num _ k => k
    | _ => 0
  refine ⟨⟨.num .anonymous ((l.map f).sum + 1)⟩, fun h => ?_⟩
  have := nat_le_sum_of_mem (List.mem_map_of_mem (f := f) h)
  simp only [f] at this
  omega

theorem List.perm_drop_mid {α : Type} [DecidableEq α] {E F F' D A : List α} (h : F.Perm (F' ++ D))
    : (E ++ F ++ A).Perm ((E ++ F' ++ A) ++ D) := by
  grind

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

theorem TokInfoOk.heap_one
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg : RcCtx} {gs : Ghosts}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv} {t : FVarId} {ti : TokInfo}
    (h : TokInfoOk σ₀ R E σ Γg gs ρp ρpg ρh ρhg t ti)
    {b : Addr} (hb : ρh t = some (.ptr b))
    : ∃ c, σ.heap b = some ⟨1, .ctor c⟩ := by
  rcases h with ⟨b', htb, -, c, -, -, -, -, -, hb', -⟩ | ⟨-, -, hte, -⟩
  · rw [hb] at htb; cases htb; exact ⟨c, hb'⟩
  · rw [hb] at hte; cases hte

/--
Storing `vy` into field `j` of the token `x`, given the reference of `vy` that the frame hands
over when going from `Γ` to `Γ₁`.
-/
theorem SimInvTokG.osetCore
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x : FVarId} {ti : TokInfo} {j : Nat} {Γ₁ : RcCtx}
    (hti : X.toks x = some ti) (hfl : ti.flag = none) (hW : Weak Γ Γ₁) (hwf₁ : Γ₁.WF)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ z, ((Γ.withGhosts gs.ids) z).isSome ↔ z ∈ xs)
    {pvy : Impure.Val} {vy : Heap.Val}
    (hheap : HeapOk S σ (E ++ frameHandles (Γ₁.withGhosts gs.ids) ρhg xs ++ vy.addrs))
    (hrep : ValRep σ pvy vy) (hty : pvy.HasTy ImpureType.tobject) (hkind : vy.isObj = true)
    (hfp : ∀ b, vy = .ptr b → Footprint σ₀ R b ∨ σ.Persistent b)
    (hna : ∀ b,
      vy = .ptr b
        → ∀ z jz,
          (Γ₁.withGhosts gs.ids) z = some jz → (jz.IsExcl ∨ jz.mode = .token)
            → ρhg z ≠ some (.ptr b))
    (hvar : ∀ b,
      vy = .ptr b
        → ∃ y iy, Γ y = some iy ∧ ρh y = some (.ptr b) ∧ (b ∈ varHandles Γ ρh y ∨ σ.Persistent b))
    {pc : Impure.Ctor} (hpx : ρp x = some (.ctor pc)) (hjl : j < pc.objs.length)
    {a : Addr} (hxa : ρh x = some (.ptr a))
    {c : Heap.Ctor} (ha : σ.heap a = some ⟨1, .ctor c⟩)
    : ∃ gs' ρpg' ρhg',
      SimInvTokG S consts G Init σ₀ R E V gs' ρpg' ρhg'
        (σ.set a ⟨1, .ctor { c with objs := c.objs.set j vy }⟩) Γ₁
        (((X.clearFld x j).setFld x none).setTok x
          (some { ti with garbage := ti.garbage.filter (· ≠ j) }))
        (ρp.set x (.ctor { pc with objs := pc.objs.set j pvy })) ρh := by
  have hxV := (hX.tokV x (by simp [hti])).1
  have hxΓ := (hX.tokV x (by simp [hti])).2
  have hxg := hX.not_ghost hxV
  obtain ⟨a', hxa', hp⟩ := hX.ptrTok hti hfl
  rw [hxa] at hxa'
  cases hxa'
  obtain ⟨c₀, pc₀, hpv, hne, htyv, hpr, ha₀, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩ := hp
  rw [hpx] at hpv
  cases hpv
  rw [ha] at ha₀
  cases ha₀
  obtain ⟨gn, hgn⟩ := FVarId.exists_fresh (V ++ gs.ids)
  have hgnV : gn ∉ V := fun h => hgn (List.mem_append_left _ h)
  have hgnG : gn ∉ gs.ids := fun h => hgn (List.mem_append_right _ h)
  have hgnx : gn ≠ x := fun h => hgnV (h ▸ hxV)
  have hW₁ : ∀ z i, Γ₁ z = some i → (Γ z).isSome := fun z i hz => hW.isSome (by simp [hz])
  have hgnΓ : Γ gn = none := by
    cases h : Γ gn with
    | none => rfl
    | some _ => exact absurd (hX.domV gn (by simp [h])) hgnV
  have hgnΓ₁ : Γ₁ gn = none := by
    cases h : Γ₁ gn with
    | none => rfl
    | some i => have := hW₁ gn i h; rw [hgnΓ] at this; cases this
  have hxΓ₁ : Γ₁ x = none := by
    cases h : Γ₁ x with
    | none => rfl
    | some i => have := hW₁ x i h; rw [hxΓ] at this; cases this
  let gs₀ : Ghosts := gs.filter fun e => e.2 ≠ (x, j)
  let gs' : Ghosts := (gn, x, j) :: gs₀
  have hmem₀ : ∀ e, e ∈ gs₀ ↔ e ∈ gs ∧ e.2 ≠ (x, j) := fun e => by simp [gs₀, List.mem_filter]
  have hsub₀ : gs₀.Sublist gs := List.filter_sublist
  have hids₀ : ∀ z, z ∈ gs₀.ids → z ∈ gs.ids := fun z hz => (hsub₀.map _).subset hz
  have hids' : ∀ z, z ∈ gs'.ids ↔ z ∈ gs₀.ids ∨ z = gn := fun z => by
    simp [gs', Ghosts.ids, or_comm]
  have hgn₀ : gn ∉ gs₀.ids := fun h => hgnG (hids₀ gn h)
  let ρpg' : Impure.ValEnv :=
    ghostEnv gs'.ids (ρpg.set gn pvy) (ρp.set x (.ctor { pc with objs := pc.objs.set j pvy }))
  let ρhg' : Heap.ValEnv := ghostEnv gs'.ids (ρhg.set gn vy) ρh
  have hng₁ : ∀ z i, Γ₁ z = some i → z ∉ gs.ids := fun z i hz =>
    hX.not_ghost (hX.domV z (hW₁ z i hz))
  have hsub₁
      : ∀ z i,
        Γ₁.withGhosts gs₀.ids z = some i → Γ₁.withGhosts gs.ids z = some i := fun z i hz => by
    by_cases hz₀ : z ∈ gs₀.ids
    · rw [RcCtx.withGhosts_of_mem hz₀] at hz; rw [RcCtx.withGhosts_of_mem (hids₀ z hz₀)]; exact hz
    · rw [RcCtx.withGhosts_of_not_mem hz₀] at hz
      rw [RcCtx.withGhosts_of_not_mem (hng₁ z i hz)]
      exact hz
  have hWg : Weak (Γ.withGhosts gs.ids) (Γ₁.withGhosts gs₀.ids) := by
    intro z i' hz
    have hz' := hsub₁ z i' hz
    by_cases hzg : z ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hzg] at hz' ⊢; exact ⟨i', hz', InfoLe.refl _⟩
    · rw [RcCtx.withGhosts_of_not_mem hzg] at hz' ⊢; exact hW z i' hz'
  have hWg₁ : Weak (Γ₁.withGhosts gs.ids) (Γ₁.withGhosts gs₀.ids) := fun z i' hz =>
    ⟨i', hsub₁ z i' hz, InfoLe.refl _⟩
  have hWgg : Weak (Γ.withGhosts gs.ids) (Γ₁.withGhosts gs.ids) := by
    intro z i' hz
    by_cases hzg : z ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hzg] at hz ⊢; exact ⟨i', hz, InfoLe.refl _⟩
    · rw [RcCtx.withGhosts_of_not_mem hzg] at hz ⊢; exact hW z i' hz
  have hnp₁
      : ∀ z i,
        Γ₁.withGhosts gs.ids z = some i → i.mode = .nonref → i.ty.isPossibleRef = true
          → ∀ b, ρhg z ≠ some (.ptr b) := fun z i hz hn _ b =>
    hX.inv.frame.nonref_noptr' hWgg hz hn b
  have hnp
      : ∀ z i,
        Γ.withGhosts gs.ids z = some i → i.mode = .nonref → i.ty.isPossibleRef = true
          → ∀ b, ρhg z ≠ some (.ptr b) := fun z i hz hn _ b =>
    hX.inv.frame.nonref_noptr hz hn b
  obtain ⟨D, hD⟩ := hWg₁.handles ρhg xs hnp₁
  have hok₀ : HeapOk S σ (E ++ frameHandles (Γ₁.withGhosts gs₀.ids) ρhg xs ++ vy.addrs) :=
    hheap.weaken (List.perm_drop_mid hD)
  have hF₀ := hX.inv.frame.weakP hWg (hwf₁.withGhosts.ptrWF ρhg)
  have hc₀ : Covers (Γ₁.withGhosts gs₀.ids) xs := ⟨hc.1, fun z hz => hc.2 z (hWg.isSome hz)⟩
  have hgnxs : gn ∉ xs := fun h => by
    have := (hxs gn).2 h; rw [RcCtx.withGhosts_of_not_mem hgnG, hgnΓ] at this; cases this
  have hF₁ :=
    hF₀.bind_unbacked hc₀ hgnxs (.inr ⟨false, rfl⟩) hok₀ hrep hty hkind
      (fun h => by cases h)
      hfp
      (fun h => by cases h)
      (fun h => by cases h)
      (fun _ b hb z jz hz hex => hna b hb z jz (hsub₁ z jz hz) hex)
  have hbindG : (Γ₁.withGhosts gs₀.ids).bind gn ImpureType.tobject (.obj 1 false none)
      = (Γ₁.withGhosts gs₀.ids).set gn (some ghostInfo) := by
    simp [RcCtx.bind, ghostInfo, tobject_isPossibleRef]
  rw [hbindG] at hF₁
  have hctx : (Γ₁.withGhosts gs₀.ids).set gn (some ghostInfo) = Γ₁.withGhosts gs'.ids := by
    funext z
    by_cases hz : z = gn
    · rw [hz, RcCtx.set_same, RcCtx.withGhosts_of_mem ((hids' gn).2 (.inr rfl))]
    · rw [RcCtx.set_ne _ _ hz]
      by_cases hz₀ : z ∈ gs₀.ids
      · rw [RcCtx.withGhosts_of_mem hz₀, RcCtx.withGhosts_of_mem ((hids' z).2 (.inl hz₀))]
      · rw [RcCtx.withGhosts_of_not_mem hz₀,
          RcCtx.withGhosts_of_not_mem (fun h => ((hids' z).1 h).elim hz₀ hz)]
  rw [hctx] at hF₁
  have hnew
      : ∀ z i,
        z ≠ gn → Γ₁.withGhosts gs'.ids z = some i
          → Γ₁.withGhosts gs₀.ids z = some i := fun z i hz h => by
    rw [← hctx, RcCtx.set_ne _ _ hz] at h; exact h
  have hcn : Covers (Γ₁.withGhosts gs'.ids) (gn :: xs) := ⟨
    List.nodup_cons.2 ⟨hgnxs, hc.1⟩,
    fun z hz => by
      by_cases hzg : z = gn
      · rw [hzg]; exact List.mem_cons_self ..
      · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hz
        exact List.mem_cons_of_mem _ (hc₀.2 z (by simp [hnew z i hzg hi]))
  ⟩
  have hvhg
      : ∀ y iy,
        Γ y = some iy
          → varHandles (Γ.withGhosts gs.ids) ρhg y = varHandles Γ ρh y := fun y iy hy => by
    simp only [varHandles, RcCtx.withGhosts_of_not_mem (hX.ctx_not_ghost hy),
      (hX.ag y (hX.ctx_not_ghost hy)).2]
  have hok₀' := hX.inv.frame.heap_of_covers hc
  have hheldn
      : ∀ r,
        HeldBy (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) E r
          → HeldBy (Γ.withGhosts gs.ids) ρhg E r ∨ σ.Persistent r := by
    rintro r (hr | ⟨z, hz⟩)
    · exact .inl (.inl hr)
    · by_cases hzg : z = gn
      · rw [hzg] at hz
        have he : varHandles (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) gn = vy.addrs := by
          rw [← hctx]; cases vy <;> simp [varHandles, ghostInfo, Heap.Val.addrs]
        rw [he] at hz
        cases vy with
        | ptr b =>
          simp only [Heap.Val.addrs, List.mem_singleton] at hz
          subst hz
          obtain ⟨y, iy, hy, -, hb⟩ := hvar r rfl
          rcases hb with hb | hb
          · exact .inl (.inr ⟨y, by rw [hvhg y iy hy]; exact hb⟩)
          · exact .inr hb
        | _ => simp [Heap.Val.addrs] at hz
      · have he
            : varHandles (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) z
              = varHandles (Γ₁.withGhosts gs₀.ids) ρhg z := by
          rw [← hctx]; simp only [varHandles, RcCtx.set_ne _ _ hzg, Heap.ValEnv.set_ne _ _ hzg]
        rw [he] at hz
        exact .inl (HeldBy.weak hWg (fun _ _ => rfl) hnp (.inr ⟨z, hz⟩))
  have hunr
      : ∀ b (cb : Heap.Ctor),
        σ.heap b = some ⟨1, .ctor cb⟩
          → (∀ r, HeldBy (Γ.withGhosts gs.ids) ρhg E r → ¬ σ.Reaches (.ptr r) b)
          → ∀ r,
            HeldBy (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) E r
              → ¬ σ.Reaches (.ptr r) b := fun b cb hb hnlb r hr hrb => by
    rcases hheldn r hr with h | h
    · exact hnlb r h hrb
    · exact (h.reaches hok₀' hrb).ne_rc_pos hb (by simp)
  have hnr := hunr a c ha hnl
  have hnlive
      : ¬ σ.LiveFrom (E ++ frameHandles (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) (gn :: xs)) a := by
    rintro ⟨r, hr, hra⟩; exact hnr r (HeldBy.of_mem_frameHandles hr) hra
  have hvya : ∀ b, vy = .ptr b → b ≠ a := fun b hb hba => by
    subst hba
    obtain ⟨y, iy, hy, hyb, -⟩ := hvar b hb
    exact hnv y iy (hX.ctx_g hy) (by rw [(hX.ag y (hX.ctx_not_ghost hy)).2]; exact hyb)
  have hnvn
      : ∀ z jz,
        Γ₁.withGhosts gs'.ids z = some jz
          → (ρhg.set gn vy) z ≠ some (.ptr a) := fun z jz hz hza => by
    by_cases hzg : z = gn
    · rw [hzg, Heap.ValEnv.set_same, Option.some.injEq] at hza; exact hvya a hza rfl
    · rw [Heap.ValEnv.set_ne _ _ hzg] at hza
      obtain ⟨i₀, hi₀, -⟩ := hWg z jz (hnew z jz hzg hz)
      exact hnv z i₀ hi₀ hza
  obtain ⟨hF₂, hpres⟩ :=
    hF₁.set_dead hcn ha (by simp) hnlive hnvn (d := .ctor { c with objs := c.objs.set j vy })
      trivial
  have hagr
      : ∀ z, ((Γ₁.withGhosts gs'.ids) z).isSome → (ρpg.set gn pvy) z = ρpg' z ∧ (ρhg.set gn vy) z = ρhg' z :=
    ghostEnv_agree (Γ := Γ₁) (gs' := gs'.ids)
    (ρpg := ρpg.set gn pvy) (ρpg' := ρpg.set gn pvy)
    (ρp' := ρp.set x (.ctor { pc with objs := pc.objs.set j pvy }))
    (ρhg := ρhg.set gn vy) (ρhg' := ρhg.set gn vy) (ρh' := ρh)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun z hz hzg => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hz
      have hzn : z ≠ gn := fun h => hzg ((hids' z).2 (.inr h))
      have hzx : z ≠ x := by rintro rfl; rw [hxΓ₁] at hi; cases hi
      have := hX.ag z (hng₁ z i hi)
      simp [Impure.ValEnv.set_ne _ _ hzn, Heap.ValEnv.set_ne _ _ hzn,
        Impure.ValEnv.set_ne _ _ hzx, this.1, this.2])
  have hF₃ := hF₂.congr_env hagr
  have hfoot :=
    hX.inv.foot.of_set (o := ⟨1, .ctor { c with objs := c.objs.set j vy }⟩) hfa fun b hb => by
      simp only [Heap.ObjData.children] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | hb
      · exact hX.inv.foot.closed a _ b hfa ha (by simpa [Heap.ObjData.children] using hb)
      · exact hfp b hb.symm

  have hheld'
      : ∀ r,
        HeldBy (Γ₁.withGhosts gs'.ids) ρhg' E r
          → HeldBy (Γ₁.withGhosts gs'.ids) (ρhg.set gn vy) E r := fun r =>
    HeldBy.of_handles fun z => by
      cases hz : (Γ₁.withGhosts gs'.ids) z with
      | none => exact .inl (varHandles_of_none hz)
      | some _ =>
        refine .inr ⟨z, ?_⟩
        unfold varHandles
        rw [(hagr z (by simp [hz])).2]
  have hnvn'
      : ∀ z jz, Γ₁.withGhosts gs'.ids z = some jz → ρhg' z ≠ some (.ptr a) := fun z jz hz => by
    rw [← (hagr z (by simp [hz])).2]; exact hnvn z jz hz
  have hX'toks
      : ∀ q,
        (((X.clearFld x j).setFld x none).setTok x
            (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks q
          = if q = x then
              some { ti with garbage := ti.garbage.filter (· ≠ j) }
            else
              X.toks q := fun q => by
    simp [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld]
  have hX'some
      : ∀ q,
        ((((X.clearFld x j).setFld x none).setTok x
            (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks q).isSome
          = (X.toks q).isSome := fun q => by
    rw [hX'toks]; split <;> simp_all
  have hρp'x
      : (ρp.set x (.ctor { pc with objs := pc.objs.set j pvy })) x
        = some (.ctor { pc with objs := pc.objs.set j pvy }) := by
    simp
  have hρp' : ∀ z, z ≠ x → (ρp.set x (.ctor { pc with objs := pc.objs.set j pvy })) z = ρp z :=
    fun z hz => Impure.ValEnv.set_ne _ _ hz
  have hbx : ∀ y b, FlagVal ρp ρh y b → y ≠ x := fun y b hf h => by
    subst h; have h1 := hf.1; rw [hpx] at h1; simp [Impure.Val.bool] at h1
  have hne' : ¬(pc.objs.set j pvy = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by simpa using hne
  have hjc : j < c.objs.length := hlen ▸ hjl
  refine ⟨
    gs',
    ρpg',
    ρhg',
    ⟨
      ?_,
      ?_,
      fun z hz => ?_,
      fun z hz => ?_,
      ⟨hF₃, hfoot, hX.inv.glob.preserve hok₀'.of_append hpres, hX.inv.pres.trans hpres⟩,
      fun z hz => hX.domV z (hW.isSome hz),
      fun t ht => ?_,
      fun q tq hq => ?_,
      fun g t k hm => ?_,
      fun t t' b htt' ht ht' htb => ?_,
      fun y q k hf => ?_,
      fun y b hyb => ?_,
      fun y hyp => hX.ptrs y (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] using hyp),
      fun y iy n e ps hy hm p hp => ?_
    ⟩
  ⟩
  · exact List.nodup_cons.2 ⟨hgn₀, hX.gnd.sublist (hsub₀.map _)⟩
  · refine List.nodup_cons.2 ⟨fun h => ?_, hX.gnd₂.sublist (hsub₀.map _)⟩
    obtain ⟨e, he, he2⟩ := List.mem_map.1 h
    exact ((hmem₀ e).1 he).2 he2
  · rcases (hids' z).1 hz with hz | rfl
    · exact hX.gV z (hids₀ z hz)
    · exact hgnV
  · simp [ρpg', ρhg', ghostEnv, hz]
  · rw [hX'some] at ht
    obtain ⟨h1, h2⟩ := hX.tokV t ht
    refine ⟨h1, ?_⟩
    cases h : Γ₁ t with
    | none => rfl
    | some i => have := hW₁ t i h; rw [h2] at this; cases this
  · rw [hX'toks] at hq
    by_cases hqx : q = x
    · subst q
      simp only [↓ reduceIte, Option.some.injEq] at hq
      subst hq
      refine .inl ⟨
        a,
        hxa,
        fun f hf => by simp [hfl] at hf,
        { c with objs := c.objs.set j vy },
        { pc with objs := pc.objs.set j pvy },
        hρp'x,
        hne',
        htyv.ctor_congr hne hne',
        hpr,
        by simp,
        htag,
        by simp [hlen],
        hus,
        hsc,
        hfa,
        fun r hr hra => ?_,
        hnvn',
        fun k hk hkg => ?_
      ⟩
      · have h₁ := hnr r (hheld' r hr)
        exact h₁ (Heap.State.Reaches.of_set_unreached (by simp [ha]) hra h₁)
      · by_cases hkj : k = j
        · subst hkj
          refine ⟨gn, List.mem_cons_self .., ?_, ?_⟩
          · simp [ρpg', ghostEnv, hids', List.getElem?_set_self hjl]
          · simp [ρhg', ghostEnv, hids', List.getElem?_set_self hjc]
        · have hkg' : k ∉ ti.garbage := fun h => hkg (List.mem_filter.2 ⟨h, by simpa using hkj⟩)
          obtain ⟨g, hm, h1, h2⟩ := hgh k (by simpa using hk) hkg'
          have hm₀ : (g, x, k) ∈ gs₀ := (hmem₀ _).2 ⟨hm, by simp [hkj]⟩
          have hg₀ : g ∈ gs₀.ids := List.mem_map.2 ⟨_, hm₀, rfl⟩
          have hgg : g ≠ gn := fun h => hgn₀ (h ▸ hg₀)
          refine ⟨g, List.mem_cons_of_mem _ hm₀, ?_, ?_⟩
          · simp [ρpg', ghostEnv, hids', hg₀, Impure.ValEnv.set_ne _ _ hgg, h1,
              List.getElem?_set_ne (Ne.symm hkj)]
          · simp [ρhg', ghostEnv, hids', hg₀, Heap.ValEnv.set_ne _ _ hgg, h2,
              List.getElem?_set_ne (Ne.symm hkj)]
    · simp only [hqx, ↓ reduceIte] at hq
      have htk := hX.toks q tq hq
      refine (htk.reghost (ti' := tq) ⟨rfl, rfl, fun _ h => h⟩ (hρp' q hqx) rfl
          (fun f hf => ?_)
          (fun b hqb hnlb r hr => ?_)
          (fun b _ z jz hz hzb => ?_)
          (fun g k hm hk => ?_)).transport rfl
        (fun _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun b hqb => ?_)
        (fun b hqb r hr hrb => ?_)
      · obtain ⟨b, hfb⟩ := htk.flagVal hf
        exact ⟨hρp' f (hbx f b hfb), rfl⟩
      · obtain ⟨cb, hcb⟩ := htk.heap_one hqb
        exact hunr b cb hcb hnlb r (hheld' r hr)
      · by_cases hzg : z = gn
        · subst hzg
          have : vy = .ptr b := by simpa [ρhg', ghostEnv, hids'] using hzb
          obtain ⟨y, iy, hy, hyb, -⟩ := hvar b this
          exact ⟨y, iy, hX.ctx_g hy, by rw [(hX.ag y (hX.ctx_not_ghost hy)).2]; exact hyb⟩
        · obtain ⟨i₀, hi₀, -⟩ := hWg z jz (hnew z jz hzg hz)
          refine ⟨z, i₀, hi₀, ?_⟩
          rw [← (hagr z (by simp [hz])).2, Heap.ValEnv.set_ne _ _ hzg] at hzb
          exact hzb
      · have hm₀ : (g, q, k) ∈ gs₀ := (hmem₀ _).2 ⟨hm, by simp [hqx]⟩
        have hg₀ : g ∈ gs₀.ids := List.mem_map.2 ⟨_, hm₀, rfl⟩
        have hgg : g ≠ gn := fun h => hgn₀ (h ▸ hg₀)
        exact ⟨g, List.mem_cons_of_mem _ hm₀,
          by simp [ρpg', ghostEnv, hids', hg₀, Impure.ValEnv.set_ne _ _ hgg],
          by simp [ρhg', ghostEnv, hids', hg₀, Heap.ValEnv.set_ne _ _ hgg]⟩
      · have hba : b ≠ a := by
          rintro rfl; exact hX.dist q x b hqx (by simp [hq]) (by simp [hti]) hqb hxa
        simp [hba]
      · have h₁ := hnr r (hheld' r hr)
        exact Heap.State.Reaches.of_set_unreached (by simp [ha]) hrb h₁
  · rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact
        ⟨{ ti with garbage := ti.garbage.filter (· ≠ j) }, a, by rw [hX'toks]; simp, by simp, hxa⟩
    · obtain ⟨hm₀, hne₀⟩ := (hmem₀ _).1 hm
      obtain ⟨tq, b, hq, hk, hb⟩ := hX.gh g t k hm₀
      by_cases htx : t = x
      · subst t
        rw [hti] at hq
        cases hq
        exact ⟨
          { ti with garbage := ti.garbage.filter (· ≠ j) },
          b,
          by rw [hX'toks]; simp,
          fun h => hk (List.mem_filter.1 h).1,
          hb
        ⟩
      · exact ⟨tq, b, by rw [hX'toks]; simp [htx, hq], hk, hb⟩
  · rw [hX'some] at ht ht'
    exact hX.dist t t' b htt' ht ht' htb
  · have hyx : y ≠ x := by rintro rfl; simp [TokCtx.setTok, TokCtx.setFld] at hf
    have hf' : X.flds y = some (q, k) ∧ ¬(q = x ∧ k = j) := by
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hyx, ↓ reduceIte] at hf
      split at hf
      · cases hf
      · rename_i hn
        refine ⟨hf, fun ⟨h1, h2⟩ => hn (by rw [hf, h1, h2])⟩
    obtain ⟨hpy₀, hpq, hptr, himp⟩ := hX.flds y q k hf'.1
    refine ⟨by rw [hρp' y hyx]; exact hpy₀, ?_,
      fun ⟨i', hi'⟩ => let ⟨i, hi, _⟩ := hW q i' hi'; hptr ⟨i, hi⟩,
      fun hcond b hqb => ?_⟩
    · by_cases hqx : q = x
      · rw [hqx, hρp'x]; rfl
      · rw [hρp' q hqx]; exact hpq
    · rw [hρp' y hyx]
      by_cases hqx : q = x
      · subst q
        rw [hxa] at hqb
        cases hqb
        have hkj : k ≠ j := fun h => hf'.2 ⟨rfl, h⟩
        obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp (.inr (by simp [hti])) a hxa
        rw [ha] at hbc
        cases hbc
        refine ⟨1, { c with objs := c.objs.set j vy }, by simp, ?_, ?_⟩
        · rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hci
        · rw [hρp'x]
          rw [hpx] at hpi
          simpa [Impure.Val.getObj?, List.getElem?_set_ne (Ne.symm hkj)] using hpi
      · rw [hρp' q hqx]
        have hcond' : (∃ i, Γ q = some i ∧ i.IsRef) ∨ (X.toks q).isSome := by
          rcases hcond with ⟨i', hi', hr⟩ | h
          · obtain ⟨i, hi, hle⟩ := hW q i' hi'
            rcases hle.isRef_or_nonref hr with h | h
            · exact .inl ⟨i, hi, h⟩
            · exact absurd hqb (by
                have := hX.inv.frame.nonref_noptr (hX.ctx_g hi) h b
                rwa [(hX.ag q (hX.ctx_not_ghost hi)).2] at this)
          · exact .inr (by rw [hX'some] at h; exact h)
        obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp hcond' b hqb
        have hba : b ≠ a := by
          rintro rfl
          rcases hcond' with ⟨i, hi, -⟩ | ht
          · exact hnv q i (hX.ctx_g hi) (by rw [(hX.ag q (hX.ctx_not_ghost hi)).2]; exact hqb)
          · exact hX.dist q x b hqx ht (by simp [hti]) hqb hxa
        exact ⟨rc, c₁, by simp [hba, hbc], hci, hpi⟩
  · have hyb' : X.bools y = some b := by
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] using hyb
    have hf := hX.bools y b hyb'
    exact ⟨by rw [hρp' y (hbx y b hf)]; exact hf.1, hf.2⟩
  · obtain ⟨jp, hjp, -⟩ := hwf₁ y iy n e ps hy hm p hp
    exact hX.domV p (hW.isSome (by simp [hjp]))

/-- The facts about an argument whose reference is consumed. -/
theorem SimInvTokG.consumeArgFacts
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {y : Arg .impure} {Γ₁ : RcCtx} (hyo : Γ.ArgObj y) (hcons : Γ.consumeArg y = some Γ₁)
    {xs : List FVarId} (hc : Covers (Γ.withGhosts gs.ids) xs)
    {pvy : Impure.Val} (hpy : ρp.evalArg y = some pvy)
    : ∃ vy,
      ρh.evalArg y = some vy ∧ Weak Γ Γ₁
        ∧ HeapOk S σ (E ++ frameHandles (Γ₁.withGhosts gs.ids) ρhg xs ++ vy.addrs) ∧ ValRep σ pvy vy
        ∧ pvy.HasTy ImpureType.tobject ∧ vy.isObj = true
        ∧ (∀ b, vy = .ptr b → Footprint σ₀ R b ∨ σ.Persistent b)
        ∧ (∀ b,
          vy = .ptr b
            → ∀ z jz,
              (Γ₁.withGhosts gs.ids) z = some jz → (jz.IsExcl ∨ jz.mode = .token)
                → ρhg z ≠ some (.ptr b))
        ∧ (∀ b,
          vy = .ptr b
            → ∃ y iy,
              Γ y = some iy ∧ ρh y = some (.ptr b) ∧ (b ∈ varHandles Γ ρh y ∨ σ.Persistent b)) := by
  cases y with
  | erased =>
    simp only [Impure.ValEnv.evalArg, Option.some.injEq] at hpy
    subst hpy
    simp only [RcCtx.consumeArg, Option.some.injEq] at hcons
    subst hcons
    have hh0
        : HeapOk S σ (E ++ frameHandles (Γ.withGhosts gs.ids) ρhg xs ++ Heap.Val.erased.addrs) := by
      simpa [Heap.Val.erased, Heap.Val.addrs] using hX.inv.frame.heap_of_covers hc
    refine ⟨
      .erased,
      rfl,
      Weak.refl _,
      hh0,
      .inr rfl,
      Impure.Val.hasTy_tobject _,
      rfl,
      fun b h => (by cases h),
      fun b h => (by cases h),
      fun b h => (by cases h)
    ⟩
  | fvar y' =>
    obtain ⟨iy, hiy, hiyo⟩ := hyo
    have hcons' : Γ.consumeN y' 1 = some Γ₁ := hcons
    obtain ⟨iy', hiy', hmt, hoth, hnp, hobj⟩ := consumeN_spec hcons'
    rw [hiy] at hiy'
    cases hiy'
    have hy'g := hX.ctx_not_ghost hiy
    obtain ⟨pv, hv, hf⟩ :=
      hX.inv.frame.facts (hX.ctx_g hiy) (by unfold VarInfo.IsLive; split <;> simp_all)
    have e1 := hf.hp
    rw [(hX.ag y' hy'g).1] at e1
    simp only [Impure.ValEnv.evalArg] at hpy
    rw [e1] at hpy
    cases hpy
    have e2 := hf.hh
    rw [(hX.ag y' hy'g).2] at e2
    have hcg : (Γ.withGhosts gs.ids).consumeN y' 1 = some (Γ₁.withGhosts gs.ids) := by
      rw [RcCtx.consumeN_withGhosts hy'g, hcons']; rfl
    have hheap :=
      consume_heap (L := E) (M := []) hcg hX.inv.frame.valsOk hf.hh hc
        (by simpa using hX.inv.frame.heap_of_covers hc)
    refine ⟨
      hv,
      e2,
      consumeN_weak hcons',
      by simpa using hheap,
      hf.rep,
      Impure.Val.hasTy_tobject _,
      hf.hty.kindOk.2 hiyo.isObjTy,
      hf.fp,
      fun b hb z jz hz hex hzb => ?_,
      fun b hb => ⟨y', iy, hiy, hb ▸ e2, ?_⟩
    ⟩
    · by_cases hzg : z ∈ gs.ids
      · rw [RcCtx.withGhosts_of_mem hzg] at hz
        cases hz
        rcases hex with ⟨n, b, h⟩ | h <;> simp [ghostInfo] at h
      rw [RcCtx.withGhosts_of_not_mem hzg] at hz
      by_cases hzy : z = y'
      · subst z
        rcases hm : iy.mode with _ | ⟨n, e, bk⟩ | _ | _
        · rw [hnp (.inl hm), hiy] at hz
          cases hz
          rcases hex with ⟨_, _, h⟩ | h <;> rw [hm] at h <;> cases h
        · rw [(hobj n e bk hm).2] at hz
          simp only [Mode.obj?] at hz
          split at hz
          · cases hz
          · simp only [Option.map_some, Option.some.injEq] at hz
            subst hz
            rcases hex with ⟨_, _, h⟩ | h <;> cases h
        · rw [hnp (.inr hm), hiy] at hz
          cases hz
          rcases hex with ⟨_, _, h⟩ | h <;> rw [hm] at h <;> cases h
        · exact hmt hm
      · rw [hoth z hzy] at hz
        exact hX.inv.frame.noAlias z jz b (hX.ctx_g hz) hex hzb y' iy (Ne.symm hzy) (hX.ctx_g hiy)
          (hf.not_ignored_of_ptr hb) (by rw [hf.hh, hb])
    · have hmo := hf.mode
      rcases hm : iy.mode with _ | ⟨n, e, bk⟩ | _ | _
      · rw [hm] at hmo; exact absurd hb (hmo b)
      · refine .inl ?_
        have hn := (hobj n e bk hm).1
        rcases iy with ⟨m, ty, ct⟩
        simp only at hm
        subst hm
        simp only [varHandles, hiy, e2, hb]
        exact List.mem_replicate.2 ⟨by omega, rfl⟩
      · rw [hm] at hmo; exact .inr (hmo b hb)
      · exact absurd hm hmt
  | type _ h => nomatch h

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_osetTok
    {Γ Γ₁ : RcCtx} {X : TokCtx} {x : FVarId} {j : Nat} {y : Arg .impure} {k : Code .impure} {h}
    {ti : TokInfo} (hti : X.toks x = some ti) (hfl : ti.flag = none) (hyo : Γ.ArgObj y)
    (hcons : Γ.consumeArg y = some Γ₁) (hwf₁ : Γ₁.WF)
    (hJ : ∀ j' ji, J j' = some ji → ji.ctx x = none ∧ ji.toks x = none)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ₁
      (((X.clearFld x j).setFld x none).setTok x
        (some { ti with garbage := ti.garbage.filter (· ≠ j) }))
      k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.oset x j y k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  let .oset hx hpy hs hwp := hwp
  obtain ⟨a, hxa, hp⟩ := hX.ptrTok hti hfl
  obtain ⟨c, pc, hpx, -, -, -, ha, -, hlen, -⟩ := hp
  cases hpx.symm.trans hx
  simp only [Impure.Val.setObj?] at hs
  by_cases hjl : j < pc.objs.length
  case neg => simp [hjl] at hs
  simp only [hjl, ↓ reduceIte, Option.some.injEq] at hs
  subst hs
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  obtain ⟨vy, hvy, hW, hheap, hrep, hty, hkind, hfp, hna, hvar⟩ :=
    hX.consumeArgFacts hyo hcons hc hpy
  have hjc : j < c.objs.length := hlen ▸ hjl
  simp only [heapWp_unfold, hxa, hvy, Heap.State.modifyCtor?, ha, Heap.Ctor.setObj?, hjc, hkind,
    and_self, ↓ reduceIte, Option.map_some]
  obtain ⟨gs', ρpg', ρhg', hX'⟩ :=
    hX.osetCore hti hfl hW hwf₁ hc hxs hheap hrep hty hkind hfp hna hvar hpx hjl hxa ha
  refine ih ⟨gs', ρpg', ρhg', hX'⟩
    (fun z hz => ?_)
    hnd hn
    (fun z hz => hfv z (.inr (.inr hz)))
    hbV (hj.update hJ) hr hwp
  have hzx : z ≠ x := by rintro rfl; rw [hb z hz] at hpx; cases hpx
  rw [Impure.ValEnv.set_ne _ _ hzx]
  exact hb z hz

end

end Lean.Compiler.LCNF.Sem
