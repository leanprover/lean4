module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimSharedCases
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The invariant in the alternative of `let c := isShared x; cases c` where `x` held the only
reference of its object, which becomes a token.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem RcCtx.transfer_some
    {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)} {y : FVarId} {j : VarInfo}
    (h : Γ.transfer x ts y = some j)
    : ∃ j₀,
      Γ y = some j₀ ∧ y ≠ x ∧ j.ty = j₀.ty
        ∧ ((y ∈ ts.map (·.1)
            ∧ ∃ m e b, j₀.mode = .obj m e b
              ∧ j = ⟨.obj (m + 1) false (b.bind fun ps => if x ∈ ps then none else some ps),
                j₀.ty, j₀.ctor?⟩)
          ∨ (y ∉ ts.map (·.1) ∧ j = j₀) ∨ (∀ m e b, j₀.mode ≠ .obj m e b) ∧ j = j₀) := by
  unfold RcCtx.transfer at h
  by_cases hyx : y = x
  · simp [hyx] at h
  simp only [hyx, ↓ reduceIte] at h
  cases hy : Γ y with
  | none => rw [hy] at h; cases h
  | some j₀ =>
    rw [hy] at h
    rcases j₀ with ⟨m, ty, cc⟩
    cases m with
    | obj n e b =>
      simp only at h
      by_cases hyt : y ∈ ts.map (·.1) <;> grind
    | _ =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hyx, rfl, .inr (.inr ⟨by simp, rfl⟩)⟩

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

theorem SimInvTokG.isSharedFast
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {x d : FVarId} {i : VarInfo} {e : Bool}
    (hx : Γ x = some i) (hm : i.mode = .obj 1 e none) (hpr : i.ty.isPossibleRef = true)
    {ts : List (FVarId × Nat)} (hts1 : (ts.map (·.1)).Nodup) (hts2 : (ts.map (·.2)).Nodup)
    (htsz : ∀ z j,
      (z, j) ∈ ts
        → z ≠ x ∧ X.flds z = some (x, j) ∧ ∃ m e' b' ty c, Γ z = some ⟨.obj m e' b', ty, c⟩)
    (hall
      : ∀ z iz m e' ps, Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1))
    {pc : Impure.Ctor}
    (hpx : ρp x = some (.ctor pc)) (hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0))
    {a : Addr} {rc : Nat} {c : Heap.Ctor}
    (hxa : ρh x = some (.ptr a)) (ha : σ.heap a = some ⟨rc, .ctor c⟩) (hrc : rc = 1)
    (hdΓ : Γ d = none) (hdt : X.toks d = none) (hdp : ρp d = none) (hdV : d ∈ V)
    {ty : Expr} (hty : (Impure.Val.bool false).HasTy ty) (hno : ¬ IsObjTy ty)
    {v : LetValue .impure} (hv : ∀ i q h, v ≠ .oproj i q h)
    : ∃ gs' ρpg' ρhg',
      SimInvTokG S consts G Init σ₀ R E V gs' ρpg' ρhg' σ ((Γ.transfer x ts).bind d ty .nonref)
        (((X.bindLet d v).setTok x (some ⟨i.ty, none, ts.map (·.2)⟩)).setBool d (some false))
        (ρp.set d (Impure.Val.bool false)) (ρh.set d (Heap.Val.bool false)) := by
  subst hrc
  have hxV := hX.domV x (by simp [hx])
  have hxg := hX.not_ghost hxV
  obtain ⟨a', rc', c', hxa', ha', htag, hobjs, hus, hsc, hfx⟩ :=
    hX.ctor_obj hx (by unfold VarInfo.IsLive; rw [hm]; trivial) hpx hne
  rw [hxa] at hxa'
  cases hxa'
  rw [ha] at ha'
  cases ha'
  have hxt : X.toks x = none := by
    cases h : X.toks x with
    | none => rfl
    | some _ => have := (hX.tokV x (by simp [h])).2; rw [hx] at this; cases this
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hxgΓ : (Γ.withGhosts gs.ids) x = some i := hX.ctx_g hx
  have hρhx : ρhg x = some (.ptr a) := by rw [(hX.ag x hxg).2]; exact hxa
  -- the fields that the projections of `ts` take over
  have hfld : ∀ z k, (z, k) ∈ ts → ρh z = c.objs[k]? := fun z k h => by
    obtain ⟨-, -, -, himp⟩ := hX.flds z x k (htsz z k h).2.1
    obtain ⟨rc₁, c₁, hbc, hci, -⟩ :=
      himp (.inl ⟨i, hx, by unfold VarInfo.IsRef; rw [hm]; trivial⟩) a hxa
    rw [ha] at hbc
    cases hbc
    exact hci.symm
  have htsg : ∀ z ∈ ts.map (·.1), z ∉ gs.ids := fun z hz => by
    obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hz
    obtain ⟨-, -, m, e', b', ty', cc, hz'⟩ := htsz z k hzk
    exact hX.ctx_not_ghost hz'
  -- fresh ghosts for the other fields
  let rest := (List.range c.objs.length).filter fun k => decide (k ∉ ts.map (·.2))
  obtain ⟨ns, hnsl, hnsnd, hnsf⟩ := FVarId.exists_fresh_list (V ++ gs.ids) rest.length
  let L := ns.zip rest
  have hLfst : L.map (·.1) = ns := by simp [L, List.map_fst_zip, hnsl]
  have hLsnd : L.map (·.2) = rest := by simp [L, List.map_snd_zip, hnsl]
  have hnsV : ∀ g ∈ ns, g ∉ V := fun g hg h => hnsf g hg (List.mem_append_left _ h)
  have hnsG : ∀ g ∈ ns, g ∉ gs.ids := fun g hg h => hnsf g hg (List.mem_append_right _ h)
  have hLΓ : ∀ g ∈ L.map (·.1), (Γ.withGhosts gs.ids) g = none := fun g hg => by
    rw [hLfst] at hg
    rw [RcCtx.withGhosts_of_not_mem (hnsG g hg)]
    cases h : Γ g with
    | none => rfl
    | some _ => exact absurd (hX.domV g (by simp [h])) (hnsV g hg)
  have htsk : ∀ z k, (z, k) ∈ ts → k < c.objs.length := fun z k h => by
    have := hfld z k h
    obtain ⟨-, -, m, e', b', ty', cc, hz'⟩ := htsz z k h
    obtain ⟨pv, hv', hf⟩ := hX.inv.frame.facts (hX.ctx_g hz') (by simp [VarInfo.IsLive])
    have hh := hf.hh
    rw [(hX.ag z (hX.ctx_not_ghost hz')).2, this] at hh
    exact (List.getElem?_eq_some_iff.1 hh).1
  have hL : ((ts.map (·.2)) ++ L.map (·.2)).Perm (List.range c.objs.length) := by
    rw [hLsnd]
    refine (List.perm_ext_iff_of_nodup
      (List.nodup_append.2 ⟨hts2, List.nodup_range.filter _, fun k hk k' hk' hkk => ?_⟩)
      List.nodup_range).2 fun k => ?_
    · subst hkk
      have := (List.mem_filter.1 hk').2
      simp only [decide_eq_true_eq] at this
      exact this hk
    · simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨h, -⟩)
        · obtain ⟨⟨z, k'⟩, hzk, rfl⟩ := List.mem_map.1 h; exact htsk z k' hzk
        · exact h
      · intro h
        by_cases hk : k ∈ ts.map (·.2)
        · exact .inl hk
        · exact .inr ⟨h, hk⟩
  have hLnd : (L.map (·.1)).Nodup := by rw [hLfst]; exact hnsnd
  have hfpa : ∀ b, Heap.Val.ptr b ∈ c.objs → Footprint σ₀ R b ∨ σ.Persistent b := by
    intro b hb
    rcases hfx.fp a rfl with h | h
    · exact hX.inv.foot.closed a _ b h ha (by simpa [Heap.ObjData.children] using hb)
    · exact absurd (h.ne_rc_pos ha (by simp)) id
  have hF :=
    hX.inv.frame.isSharedFast hxgΓ hm hρhx ha hobjs hfpa (ts := ts) hts1
      (fun z k h => by
        obtain ⟨hzx, -, m, e', b', ty', cc, hz'⟩ := htsz z k h
        refine ⟨
          hzx,
          by rw [(hX.ag z (hX.ctx_not_ghost hz')).2]; exact hfld z k h,
          m,
          e',
          b',
          ty',
          cc,
          hX.ctx_g hz'
        ⟩)
      (fun z iz m e' ps hz hm' hps => by
        by_cases hzg : z ∈ gs.ids
        · rw [RcCtx.withGhosts_of_mem hzg] at hz; cases hz; cases hm'
        · rw [RcCtx.withGhosts_of_not_mem hzg] at hz; exact hall z iz m e' ps hz hm' hps)
      hL hLnd hLΓ
  rw [RcCtx.transfer_withGhosts hxg htsg, RcCtx.withGhosts_append, hLfst] at hF
  have hdx : d ≠ x := by rintro rfl; rw [hdΓ] at hx; cases hx
  have hdgs : d ∉ gs.ids ++ ns := fun h =>
    (List.mem_append.1 h).elim (hX.not_ghost hdV) (fun h => hnsV d h hdV)
  have hdT : Γ.transfer x ts d = none := by simp [RcCtx.transfer, hdx, hdΓ]
  have hdctx : ((Γ.transfer x ts).withGhosts (gs.ids ++ ns)) d = none := by
    rw [RcCtx.withGhosts_of_not_mem hdgs, hdT]
  have hF₁ := hF.bind_scalar (x := d) hdctx (sv := ScalarVal.ofNat .uint8 0) hty hno
  rw [RcCtx.bind_withGhosts hdgs] at hF₁
  let gs' : Ghosts := gs ++ L.map fun e => (e.1, x, e.2)
  have hids' : gs'.ids = gs.ids ++ ns := by
    simp only [gs', Ghosts.ids, List.map_append, List.map_map]
    rw [← hLfst]
    rfl
  rw [← hids'] at hF₁
  let ρpgF := Impure.ValEnv.set (ghostVals L (pc.objs[·]?) ρpg) d (Impure.Val.bool false)
  let ρhgF := Heap.ValEnv.set (ghostVals L (c.objs[·]?) ρhg) d (Heap.Val.bool false)
  have hFg := hX.inv.frame
  obtain ⟨-, hokm⟩ := hFg.consume_one hxgΓ hm hρhx hc
  obtain ⟨-, hnlz⟩ := hokm.zombie ha
  simp only [Heap.ObjData.children] at hnlz
  have hΓ'd
      : ∀ y, y ≠ d → ((Γ.transfer x ts).bind d ty .nonref) y = Γ.transfer x ts y := fun y hy => by
    simp [RcCtx.bind, RcCtx.set_ne _ _ hy]
  have hgV : ∀ y ∈ gs'.ids, y ∉ V := fun y hy => by
    rw [hids'] at hy
    rcases List.mem_append.1 hy with h | h
    · exact hX.gV y h
    · exact hnsV y h
  have hρhF : ∀ y, y ≠ d → y ∉ ns → ρhgF y = ρhg y := fun y hyd hyn => by
    simp only [ρhgF, Heap.ValEnv.set_ne _ _ hyd]; exact ghostVals_of_not_mem (hLfst ▸ hyn)
  have hρpF : ∀ y, y ≠ d → y ∉ ns → ρpgF y = ρpg y := fun y hyd hyn => by
    simp only [ρpgF, Impure.ValEnv.set_ne _ _ hyd]; exact ghostVals_of_not_mem (hLfst ▸ hyn)
  have hnsk : ∀ g, g ∈ ns → ∃ k, (g, k) ∈ L ∧ k ∈ rest := fun g hg => by
    rw [← hLfst] at hg
    obtain ⟨⟨g', k⟩, hgk, rfl⟩ := List.mem_map.1 hg
    exact ⟨k, hgk, hLsnd ▸ List.mem_map_of_mem (f := (·.2)) hgk⟩
  -- the references held in the new context
  have hheldN
      : ∀ r,
        HeldBy (((Γ.transfer x ts).bind d ty .nonref).withGhosts gs'.ids) ρhgF E r
          → r ∈ E ++ frameHandles ((Γ.withGhosts gs.ids).set x none) ρhg xs
            ∨ Heap.Val.ptr r ∈ c.objs := by
    rintro r (hr | ⟨y, hy⟩)
    · exact .inl (List.mem_append_left _ hr)
    by_cases hyd : y = d
    · subst hyd
      simp [varHandles, RcCtx.withGhosts_of_not_mem (hids' ▸ hdgs), RcCtx.bind] at hy
    by_cases hyn : y ∈ ns
    · obtain ⟨k, hgk, -⟩ := hnsk y hyn
      have hv : ρhgF y = c.objs[k]? := by
        simp only [ρhgF, Heap.ValEnv.set_ne _ _ hyd]; exact ghostVals_of_mem hLnd hgk
      have hyg : y ∈ gs'.ids := hids' ▸ List.mem_append_right _ hyn
      simp only [varHandles, RcCtx.withGhosts_of_mem hyg, hv, ghostInfo] at hy
      refine .inr ?_
      cases hck : c.objs[k]? with
      | none => rw [hck] at hy; cases hy
      | some w =>
        rw [hck] at hy
        cases w with
        | ptr r' => simp at hy; subst hy; exact List.mem_of_getElem? hck
        | _ => cases hy
    by_cases hyg : y ∈ gs.ids
    · have hyg' : y ∈ gs'.ids := hids' ▸ List.mem_append_left _ hyg
      have hyx : y ≠ x := fun h => hxg (h ▸ hyg)
      refine .inl (List.mem_append_right _
        (mem_frameHandles (hc.2 y (by simp [RcCtx.withGhosts_of_mem hyg])) ?_))
      simp only [varHandles, RcCtx.withGhosts_of_mem hyg', RcCtx.set_ne _ _ hyx,
          RcCtx.withGhosts_of_mem hyg, hρhF y hyd hyn]
        at hy ⊢
      exact hy
    · have hyg' : y ∉ gs'.ids := by rw [hids']; simp [hyg, hyn]
      rw [varHandles, RcCtx.withGhosts_of_not_mem hyg', hΓ'd y hyd, hρhF y hyd hyn] at hy
      cases hyt : Γ.transfer x ts y with
      | none => rw [hyt] at hy; cases hy
      | some j =>
        rw [hyt] at hy
        obtain ⟨j₀, hj₀, hyx, -, hcase⟩ := RcCtx.transfer_some hyt
        rcases hcase with ⟨hyts, m, e', b, hm₀, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨⟨z, k⟩, hzk, hz⟩ := List.mem_map.1 hyts
          simp only at hz
          subst hz
          have hval : ρhg z = c.objs[k]? := by rw [(hX.ag z hyg).2]; exact hfld z k hzk
          refine .inr ?_
          rw [hval] at hy
          cases hck : c.objs[k]? with
          | none => rw [hck] at hy; cases hy
          | some w =>
            rw [hck] at hy
            cases w with
            | ptr r' =>
              simp only [List.mem_replicate] at hy
              obtain ⟨-, rfl⟩ := hy
              exact List.mem_of_getElem? hck
            | _ => cases hy
        · refine .inl (List.mem_append_right _
            (mem_frameHandles (hc.2 y (by simp [hX.ctx_g hj₀])) ?_))
          simp only [varHandles, RcCtx.set_ne _ _ hyx, RcCtx.withGhosts_of_not_mem hyg, hj₀]
          exact hy
        · refine .inl (List.mem_append_right _
            (mem_frameHandles (hc.2 y (by simp [hX.ctx_g hj₀])) ?_))
          simp only [varHandles, RcCtx.set_ne _ _ hyx, RcCtx.withGhosts_of_not_mem hyg, hj₀]
          exact hy
  have hheldOld
      : ∀ r,
        r ∈ E ++ frameHandles ((Γ.withGhosts gs.ids).set x none) ρhg xs
          → HeldBy (Γ.withGhosts gs.ids) ρhg E r := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact .inl h
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 h
      by_cases hyx : y = x
      · subst hyx; simp [varHandles] at hy
      · exact .inr ⟨y, by simpa only [varHandles, RcCtx.set_ne _ _ hyx] using hy⟩
  have haHeld : HeldBy (Γ.withGhosts gs.ids) ρhg E a := by
    refine .inr ⟨x, ?_⟩
    have : varHandles (Γ.withGhosts gs.ids) ρhg x = [a] := by
      unfold varHandles
      rw [hxgΓ, hρhx]
      rcases i with ⟨m, _, _⟩
      simp only at hm
      subst hm
      rfl
    rw [this]
    simp
  have hX'toks
      : ∀ q,
        (((X.bindLet d v).setTok x (some ⟨i.ty, none, ts.map (·.2)⟩)).setBool d (some false)).toks q
          = if q = x then some ⟨i.ty, none, ts.map (·.2)⟩ else X.toks q := fun q => by
    simp [TokCtx.setTok, TokCtx.setBool]
  have htokx : ∀ t, (X.toks t).isSome → t ≠ x := fun t ht h => by rw [h, hxt] at ht; cases ht
  have htokd : ∀ t, (X.toks t).isSome → t ≠ d := fun t ht h => by rw [h, hdt] at ht; cases ht
  have hbx : ∀ y b, FlagVal ρp ρh y b → y ≠ d := fun y b hf h => by
    subst h; have := hf.1; rw [hdp] at this; cases this
  refine ⟨
    gs',
    ρpgF,
    ρhgF,
    ⟨
      ?_,
      ?_,
      hgV,
      fun y hy => ?_,
      ⟨hF₁, hX.inv.foot, hX.inv.glob, hX.inv.pres⟩,
      fun y hy => ?_,
      fun t ht => ?_,
      fun t ti hti => ?_,
      fun g t k hm' => ?_,
      fun t t' b htt' ht ht' htb => ?_,
      fun y q k hf => ?_,
      fun y b hyb => ?_,
      fun y hyp => ?_,
      fun y iy n e' ps hy hm' p hp => ?_
    ⟩
  ⟩
  · rw [hids']
    exact List.nodup_append.2 ⟨hX.gnd, hnsnd, fun g hg g' hg' hgg => hnsG g' hg' (hgg ▸ hg)⟩
  · simp only [gs', List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨hX.gnd₂, ?_, fun p hp p' hp' hpp => ?_⟩
    · have : (L.map ((·.2) ∘ fun e => (e.1, x, e.2))) = (L.map (·.2)).map fun k => (x, k) := by
        simp [List.map_map, Function.comp]
      rw [this, hLsnd]
      exact List.nodup_map_of_eq_on (g := id) (by rw [List.map_id]; exact List.nodup_range.filter _)
        fun _ _ _ _ h => (Prod.mk.inj h).2
    · subst hpp
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hp
      obtain ⟨e₂, -, he₂⟩ := List.mem_map.1 hp'
      simp only [Function.comp] at he₂
      obtain ⟨tq, -, htq, -⟩ := hX.gh e₁.1 e₁.2.1 e₁.2.2 he₁
      have : e₁.2.1 = x := by rw [← he₂]
      rw [this, hxt] at htq
      cases htq
  · have hyn : y ∉ ns := fun h => hy (hids' ▸ List.mem_append_right _ h)
    have hyg : y ∉ gs.ids := fun h => hy (hids' ▸ List.mem_append_left _ h)
    by_cases hyd : y = d
    · subst hyd; simp [ρpgF, ρhgF]
    · rw [hρpF y hyd hyn, hρhF y hyd hyn, Impure.ValEnv.set_ne _ _ hyd, Heap.ValEnv.set_ne _ _ hyd]
      exact hX.ag y hyg
  · by_cases hyd : y = d
    · rw [hyd]; exact hdV
    · rw [hΓ'd y hyd] at hy
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨j₀, hj₀, -⟩ := RcCtx.transfer_some hj
      exact hX.domV y (by simp [hj₀])
  · rw [hX'toks] at ht
    by_cases htx : t = x
    · subst htx; exact ⟨hxV, by rw [hΓ'd t (Ne.symm hdx)]; simp [RcCtx.transfer]⟩
    · simp only [htx, ↓ reduceIte] at ht
      obtain ⟨h1, h2⟩ := hX.tokV t ht
      refine ⟨h1, ?_⟩
      rw [hΓ'd t (htokd t ht)]
      simp [RcCtx.transfer, htx, h2]
  · rw [hX'toks] at hti
    by_cases htx : t = x
    · subst htx
      simp only [↓ reduceIte, Option.some.injEq] at hti
      subst hti
      have hfpa' : Footprint σ₀ R a := by
        rcases hfx.fp a rfl with h | h
        · exact h
        · exact absurd (h.ne_rc_pos ha (by simp)) id
      have hback
          : ∀ y j m e' ps b,
            (Γ.withGhosts gs.ids) y = some j → j.mode = .obj m e' (some ps) → t ∈ ps
              → ρhg y = some (.ptr b)
              → Heap.Val.ptr b ∈ c.objs := fun y j m e' ps b hy hm' hps hyb => by
        by_cases hyg : y ∈ gs.ids
        · rw [RcCtx.withGhosts_of_mem hyg] at hy; cases hy; cases hm'
        · rw [RcCtx.withGhosts_of_not_mem hyg] at hy
          obtain ⟨⟨z, k⟩, hzk, hz⟩ := List.mem_map.1 (hall y j m e' ps hy hm' hps)
          simp only at hz
          subst hz
          rw [(hX.ag z hyg).2, hfld z k hzk] at hyb
          exact List.mem_of_getElem? hyb
      have honly := hFg.only_ptr hxgΓ hm hρhx ha hback
      refine .inl ⟨
        a,
        (by rw [Heap.ValEnv.set_ne _ _ (Ne.symm hdx)]; exact hxa),
        (fun f hf => by cases hf),
        c,
        pc,
        (by rw [Impure.ValEnv.set_ne _ _ (Ne.symm hdx)]; exact hpx),
        hne,
        hfx.ty,
        hpr,
        ha,
        htag,
        hobjs.length.symm,
        hus,
        hsc,
        hfpa',
        fun r hr hra => ?_,
        fun y j hy hya => ?_,
        fun k hk hkg => ?_
      ⟩
      · rcases hheldN r hr with h | h
        · exact hnlz ⟨r, List.mem_append_left _ h, hra⟩
        · exact hnlz ⟨r, List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 h), hra⟩
      · by_cases hyd : y = d
        · subst hyd; simp [ρhgF, Heap.Val.bool] at hya
        by_cases hyn : y ∈ ns
        · obtain ⟨k, hgk, -⟩ := hnsk y hyn
          have hv : ρhgF y = c.objs[k]? := by
            simp only [ρhgF, Heap.ValEnv.set_ne _ _ hyd]; exact ghostVals_of_mem hLnd hgk
          rw [hv] at hya
          exact hnlz ⟨
            a,
            List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 (List.mem_of_getElem? hya)),
            .refl ha
          ⟩
        rw [hρhF y hyd hyn] at hya
        by_cases hyg : y ∈ gs.ids
        · exact honly y ghostInfo (fun h => hxg (h ▸ hyg)) (RcCtx.withGhosts_of_mem hyg) hya
        · have hyg' : y ∉ gs'.ids := by rw [hids']; simp [hyg, hyn]
          rw [RcCtx.withGhosts_of_not_mem hyg', hΓ'd y hyd] at hy
          obtain ⟨j₀, hj₀, hyx, -⟩ := RcCtx.transfer_some hy
          exact honly y j₀ hyx (hX.ctx_g hj₀) hya
      · have hkr : k ∈ rest := by
          simp only [rest, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hobjs.length ▸ hk, hkg⟩
        rw [← hLsnd] at hkr
        obtain ⟨⟨g, k'⟩, hgk, hk'⟩ := List.mem_map.1 hkr
        simp only at hk'
        subst hk'
        have hgn : g ∈ ns := hLfst ▸ List.mem_map_of_mem (f := (·.1)) hgk
        have hgd : g ≠ d := fun h => hdgs (h ▸ List.mem_append_right _ hgn)
        refine ⟨g, List.mem_append_right _ (List.mem_map.2 ⟨_, hgk, rfl⟩), ?_, ?_⟩
        · simp only [ρpgF, Impure.ValEnv.set_ne _ _ hgd]; exact ghostVals_of_mem hLnd hgk
        · simp only [ρhgF, Heap.ValEnv.set_ne _ _ hgd]; exact ghostVals_of_mem hLnd hgk
    · simp only [htx, ↓ reduceIte] at hti
      have htk := hX.toks t ti hti
      have htd := htokd t (by simp [hti])
      have hunreach : ∀ b, ρh t = some (.ptr b) → ¬ σ.Reaches (.ptr a) b := fun b hb => by
        rcases htk with ⟨b', hb', -, hp'⟩ | ⟨-, -, hte, -⟩
        · rw [hb] at hb'
          cases hb'
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnl', -⟩ := hp'
          exact hnl' a haHeld
        · rw [hb] at hte; cases hte
      refine htk.reghost ⟨rfl, rfl, fun _ h => h⟩ (Impure.ValEnv.set_ne _ _ htd)
        (Heap.ValEnv.set_ne _ _ htd)
        (fun f hf => ?_)
        (fun b hb hnlb r hr => ?_)
        (fun b hb y j hy hyb => ?_)
        (fun g k hm' _ =>
          have hg : g ∈ gs.ids := List.mem_map.2 ⟨_, hm', rfl⟩
          have hgn : g ∉ ns := fun h => hnsG g h hg
          have hgd : g ≠ d := fun h => hX.not_ghost hdV (h ▸ hg)
          ⟨g, List.mem_append_left _ hm', hρpF g hgd hgn, hρhF g hgd hgn⟩)
      · obtain ⟨bf, hfb⟩ := htk.flagVal hf
        have hfd := hbx f bf hfb
        exact ⟨Impure.ValEnv.set_ne _ _ hfd, Heap.ValEnv.set_ne _ _ hfd⟩
      · rcases hheldN r hr with h | h
        · exact hnlb r (hheldOld r h)
        · exact fun hrb => hunreach b hb (.child ha h hrb)
      · by_cases hyd : y = d
        · subst hyd; simp [ρhgF, Heap.Val.bool] at hyb
        by_cases hyn : y ∈ ns
        · obtain ⟨k, hgk, -⟩ := hnsk y hyn
          have hv : ρhgF y = c.objs[k]? := by
            simp only [ρhgF, Heap.ValEnv.set_ne _ _ hyd]; exact ghostVals_of_mem hLnd hgk
          rw [hv] at hyb
          obtain ⟨o, ho⟩ :=
            Option.isSome_iff_exists.1 ((hokm.children a _ _ ha
              (.inl (Heap.State.LiveFrom.of_mem (by simp) ha)) (List.mem_of_getElem? hyb)).2 b rfl)
          exact absurd (.child ha (List.mem_of_getElem? hyb) (.refl ho)) (hunreach b hb)
        rw [hρhF y hyd hyn] at hyb
        by_cases hyg : y ∈ gs.ids
        · exact ⟨y, ghostInfo, RcCtx.withGhosts_of_mem hyg, hyb⟩
        · have hyg' : y ∉ gs'.ids := by rw [hids']; simp [hyg, hyn]
          rw [RcCtx.withGhosts_of_not_mem hyg', hΓ'd y hyd] at hy
          obtain ⟨j₀, hj₀, -⟩ := RcCtx.transfer_some hy
          exact ⟨y, j₀, hX.ctx_g hj₀, hyb⟩
  · rcases List.mem_append.1 hm' with hm₀ | hm₀
    · obtain ⟨tq, b, hq, hk, hb⟩ := hX.gh g t k hm₀
      have htx := htokx t (by simp [hq])
      exact ⟨
        tq,
        b,
        by rw [hX'toks]; simp [htx, hq],
        hk,
        by rw [Heap.ValEnv.set_ne _ _ (htokd t (by simp [hq]))]; exact hb
      ⟩
    · obtain ⟨e₁, he₁, he⟩ := List.mem_map.1 hm₀
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hkr : e₁.2 ∈ rest := hLsnd ▸ List.mem_map_of_mem (f := (·.2)) he₁
      refine ⟨
        ⟨i.ty, none, ts.map (·.2)⟩,
        a,
        by rw [hX'toks]; simp,
        fun h => ?_,
        by rw [Heap.ValEnv.set_ne _ _ (Ne.symm hdx)]; exact hxa
      ⟩
      have := (List.mem_filter.1 hkr).2
      simp only [decide_eq_true_eq] at this
      exact this h
  · rw [hX'toks] at ht ht'
    have hsome
        : ∀ u,
          (if u = x then some (⟨i.ty, none, ts.map (·.2)⟩ : TokInfo) else X.toks u).isSome
            → ∀ bu,
              (ρh.set d (Heap.Val.bool false)) u = some (.ptr bu)
                → (u = x ∧ bu = a) ∨ (u ≠ x ∧ (X.toks u).isSome ∧ ρh u = some (.ptr bu)) := by
      intro u hu bu hub
      by_cases hux : u = x
      · subst hux
        rw [Heap.ValEnv.set_ne _ _ (Ne.symm hdx), hxa] at hub
        cases hub
        exact .inl ⟨rfl, rfl⟩
      · simp only [hux, ↓ reduceIte] at hu
        rw [Heap.ValEnv.set_ne _ _ (htokd u hu)] at hub
        exact .inr ⟨hux, hu, hub⟩
    intro htb'
    have hobj : ∀ u bu, u ≠ x → (X.toks u).isSome → ρh u = some (.ptr bu) → bu ≠ a := by
      intro u bu hux hu hub hba
      subst hba
      obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.1 hu
      rcases hX.toks u tu htu with ⟨b', hb', -, hp'⟩ | ⟨-, -, hte, -⟩
      · rw [hub] at hb'
        cases hb'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnv', -⟩ := hp'
        exact hnv' x i hxgΓ hρhx
      · rw [hub] at hte; cases hte
    rcases hsome t ht b htb with ⟨htx, hba⟩ | ⟨htx, hts, htb₀⟩
      <;> rcases hsome t' ht' b htb' with ⟨htx', hba'⟩ | ⟨htx', hts', htb₀'⟩
    · exact htt' (htx.trans htx'.symm)
    · exact hobj t' b htx' hts' htb₀' hba
    · exact hobj t b htx hts htb₀ hba'
    · exact hX.dist t t' b htt' hts hts' htb₀ htb₀'
  · have hyd : y ≠ d := by
      rintro rfl
      simp [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet_flds_self] at hf
    have hf' : X.flds y = some (q, k) := by
      simpa [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet_flds_ne _ _ hyd] using hf
    obtain ⟨h1, h2, hptr, himp⟩ := hX.flds y q k hf'
    have hqd : q ≠ d := fun h => by rw [h, hdp] at h2; cases h2
    refine ⟨
      by rw [Impure.ValEnv.set_ne _ _ hyd]; exact h1,
      by rw [Impure.ValEnv.set_ne _ _ hqd]; exact h2,
      fun ⟨j, hj⟩ => by
        rw [hΓ'd q hqd] at hj
        obtain ⟨j₀, hj₀, -⟩ := RcCtx.transfer_some hj
        obtain ⟨b, hb⟩ := hptr ⟨j₀, hj₀⟩
        exact ⟨b, by rw [Heap.ValEnv.set_ne _ _ hqd]; exact hb⟩,
      fun hcond b hqb => ?_
    ⟩
    rw [Heap.ValEnv.set_ne _ _ hqd] at hqb
    rw [Heap.ValEnv.set_ne _ _ hyd, Impure.ValEnv.set_ne _ _ hqd, Impure.ValEnv.set_ne _ _ hyd]
    refine himp ?_ b hqb
    rcases hcond with ⟨j, hj, hjr⟩ | h
    · rw [hΓ'd q hqd] at hj
      obtain ⟨j₀, hj₀, -, -, hcase⟩ := RcCtx.transfer_some hj
      rcases hcase with ⟨-, m, e', bk, hm₀, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inl ⟨j₀, hj₀, by unfold VarInfo.IsRef; rw [hm₀]; trivial⟩
      · exact .inl ⟨j, hj₀, hjr⟩
      · exact .inl ⟨j, hj₀, hjr⟩
    · rw [hX'toks] at h
      by_cases hqx : q = x
      · subst hqx; exact .inl ⟨i, hx, by unfold VarInfo.IsRef; rw [hm]; trivial⟩
      · simp only [hqx, ↓ reduceIte] at h; exact .inr h
  · by_cases hyd : y = d
    · subst hyd
      simp only [TokCtx.setBool, ↓ reduceIte, Option.some.injEq] at hyb
      subst hyb
      exact ⟨by simp, by simp⟩
    · have hyb' : X.bools y = some b := by
        simpa [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet_bools_ne _ _ hyd, hyd] using hyb
      obtain ⟨h1, h2⟩ := hX.bools y b hyb'
      exact
        ⟨by rw [Impure.ValEnv.set_ne _ _ hyd]; exact h1, by rw [Heap.ValEnv.set_ne _ _ hyd]; exact h2⟩
  · have hyd : y ≠ d := by rintro rfl; simp [TokCtx.setBool, TokCtx.setTok] at hyp
    have hyp' : X.ptrs y = true := by
      simpa [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet_ptrs_ne _ _ hyd] using hyp
    obtain ⟨b, hb⟩ := hX.ptrs y hyp'
    exact ⟨b, by rw [Heap.ValEnv.set_ne _ _ hyd]; exact hb⟩
  · have hyd : y ≠ d := by
      rintro rfl
      simp [RcCtx.bind] at hy
      subst hy
      first | (cases hm') | (split at hm' <;> cases hm') | simp at hm'
    rw [hΓ'd y hyd] at hy
    obtain ⟨j₀, hj₀, -, -, hcase⟩ := RcCtx.transfer_some hy
    rcases hcase with ⟨-, m₀, e₀, bk₀, hm₀, hiy⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [hiy] at hm'
      simp only [Mode.obj.injEq] at hm'
      obtain ⟨-, -, hps⟩ := hm'
      cases bk₀ with
      | none => cases hps
      | some ps₀ =>
        simp only [Option.bind_some] at hps
        split at hps
        · cases hps
        · cases hps; exact hX.backV y j₀ m₀ e₀ ps hj₀ hm₀ p hp
    · exact hX.backV y iy n e' ps hj₀ hm' p hp
    · exact hX.backV y iy n e' ps hj₀ hm' p hp

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_isSharedCasesTok
    {Γ : RcCtx} {X : TokCtx} {decl : LetDecl .impure} {cs : Cases .impure} {x : FVarId} {h}
    {i : VarInfo} {n : Nat} {e : Bool} {b : Option (List FVarId)}
    (ts : List (FVarId × Nat))
    (hv : decl.value = .isShared x h) (hcd : cs.discr = decl.fvarId) (hdx : Γ decl.fvarId = none)
    (hdt : X.toks decl.fvarId = none) (hty : ScalarTy.ofExpr? decl.type = some .uint8)
    (hx : Γ x = some i) (hm : i.mode = .obj n e b) (hn : 0 < n) (hpr : i.ty.isPossibleRef = true)
    (hts : n = 1 → b = none
      → (ts.map (·.1)).Nodup ∧ (ts.map (·.2)).Nodup
        ∧ (∀ z j,
          (z, j) ∈ ts
            → z ≠ x ∧ X.flds z = some (x, j)
              ∧ ∃ m e' b' ty c, Γ z = some ⟨.obj m e' b', ty, c⟩)
        ∧ (∀ z iz m e' ps,
          Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1)))
    (ih₀ : ∀ info k h',
      Alt.ctorAlt info k h' ∈ cs.alts.toList → info.cidx = 0 → n = 1 → b = none
        → SimGoalTok S consts G Init Δp retTy rl? V J
          ((RcCtx.transfer Γ x ts).bind decl.fvarId decl.type .nonref)
          (((X.bindLet decl.fvarId decl.value).setTok x (some ⟨i.ty, none, ts.map (·.2)⟩)).setBool
            decl.fvarId (some false))
          k)
    (ih₁ : ∀ info k h',
      Alt.ctorAlt info k h' ∈ cs.alts.toList → info.cidx ≠ 0
        → SimGoalTok S consts G Init Δp retTy rl? V J (Γ.bind decl.fvarId decl.type .nonref)
          (((X.bindLet decl.fvarId decl.value).setBool decl.fvarId (some true)).setPtr x true) k)
    (ihd : ∀ k,
      Alt.default k ∈ cs.alts.toList
        → SimGoalTok S consts G Init Δp retTy rl? V J (Γ.bind decl.fvarId decl.type .nonref)
          (X.bindLet decl.fvarId decl.value) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.let decl (.cases cs)) := by
  obtain ⟨d, nm, ty, v⟩ := decl
  simp only at hv hcd hdx hdt hty ⊢
  subst hv
  rcases cs with ⟨tn, rt, discr, ⟨alts⟩⟩
  change discr = d at hcd
  subst discr
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn' hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_cons, List.nodup_cons, forall_eq_or_imp] at hb hnd hbV
  simp only [impureWp_unfold, Impure.LetValue.wp_isShared] at hwp
  obtain ⟨pc, hpx, hne, hK⟩ := hwp
  have hir : i.IsRef := by unfold VarInfo.IsRef; rw [hm]; trivial
  obtain ⟨a, rc, c, hhx, ha, -⟩ := hX.ctor_obj hx (VarInfo.IsRef.isLive hir) hpx hne
  simp only [heapWp_unfold, Heap.LetValue.wp, hhx, ha, Option.Holds_bind, Option.Holds_some,
    Option.some.injEq, exists_eq_left']
  obtain ⟨hty', hk⟩ := hK (rc != 1)
  have hno : ¬ IsObjTy ty := not_isObjTy_of_scalar hty
  simp only [Impure.ValEnv.set_same] at hk
  obtain ⟨tag, hs, hsh, k, hsel, hw⟩ := hk
  have htag : (Impure.Val.bool (rc != 1)).tag? = some (if (rc != 1) then 1 else 0) := by
    cases (rc != 1) <;> rfl
  have hhtag
      : σ.tag? (Heap.Val.bool (rc != 1)) = some (if (rc != 1) then 1 else 0) := by
    cases (rc != 1) <;> rfl
  cases htag.symm.trans hs.tag
  refine ⟨Heap.Val.hasTy_scalar hty, _, _, k, Heap.ValEnv.set_same .., hhtag, hsel, ?_⟩
  have hsub := alt_simGoalTok_hyps (ρp := ρp.set d (Impure.Val.bool (rc != 1)))
    (fun z hz => by
      have hzd : z ≠ d := fun h => hnd.1 (h ▸ hz)
      rw [Impure.ValEnv.set_ne _ _ hzd]; exact hb.2 z hz)
    hnd.2 hn'.2.2
    (fun z hz => if hzd : z = d then hzd ▸ hbV.1 else hfv z (.inr ⟨hzd, .inr hz⟩))
    hbV.2
  have hjs
      : ∀ bv : Bool,
        JOkTok S consts G Init J Jp Jh E σ₀ R V (ρp.set d (Impure.Val.bool bv))
          (ρh.set d (Heap.Val.bool bv)) := fun bv =>
    hj.set hb.1
  rcases hsh.select hsel with ⟨info, h', hm', hci, -⟩ | hm'
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inl ⟨info, h', hm'⟩)
    by_cases hrc : rc = 1
    · have hbv : (rc != 1) = false := by simp [hrc]
      rw [hbv] at hci hty' hw h1 ⊢
      simp only [Bool.false_eq_true, ↓ reduceIte] at hci
      obtain ⟨hn1, hb1⟩ :=
        hX.inv.frame.rc_one (hX.ctx_g hx) hm hn
          (by rw [(hX.ag x (hX.ctx_not_ghost hx)).2]; exact hhx) (hrc ▸ ha)
      subst hn1 hb1
      obtain ⟨hts1, hts2, htsz, hall⟩ := hts rfl rfl
      obtain ⟨gs', ρpg', ρhg', hX'⟩ :=
        hX.isSharedFast hx hm hpr hts1 hts2 htsz hall hpx hne hhx ha hrc hdx hdt hb.1 hbV.1 hty' hno
          (v := .isShared x h) (fun _ _ _ h => by cases h)
      exact ih₀ info k h' hm' hci rfl rfl ⟨gs', ρpg', ρhg', hX'⟩ h1 h2 h3 h4 h5 (hjs false) hr hw
    · have hbv : (rc != 1) = true := by simp [hrc]
      rw [hbv] at hci hty' hw h1 ⊢
      have hX' :=
        (hX.bindScalar hdx hdt hb.1 hbV.1 hty' hno (.isShared x h)
          (fun _ _ _ h => by cases h)
          (bo := some true)
          (fun b' hb' => by simp only [Option.some.injEq] at hb'; subst hb'; rfl)).setPtr (x := x)
          (by rw [Heap.ValEnv.set_ne _ _ (fun h => by rw [h, hdx] at hx; cases hx)]; exact hhx)
      exact ih₁ info k h' hm' (by simp at hci; omega) ⟨gs, _, _, hX'⟩ h1 h2 h3 h4 h5 (hjs true) hr
        hw
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inr hm')
    have hX' :=
      hX.bindScalar hdx hdt hb.1 hbV.1 hty' hno (.isShared x h)
        (fun _ _ _ h => by cases h)
        (bo := none)
        (fun _ h => by cases h)
    rw [TokCtx.setBool_bindLet_none] at hX'
    exact ihd k hm' ⟨gs, _, _, hX'⟩ h1 h2 h3 h4 h5 (hjs _) hr hw

end

end Lean.Compiler.LCNF.Sem
