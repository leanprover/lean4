module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimOset
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The simulation of the ghost rules that turn a token back into an exclusive object: covering a
garbage field by a reference of a variable known to be the field, and converting a token without
garbage fields.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Impure.ValEnv.set_self {ρ : Impure.ValEnv} {x : FVarId} {v : Impure.Val} (h : ρ x = some v)
    : ρ.set x v = ρ := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [h]
  · exact Impure.ValEnv.set_ne _ _ hz

theorem List.set_of_getElem? {α : Type} {l : List α} {i : Nat} {v : α} (h : l[i]? = some v)
    : l.set i v = l := by
  grind [List.set_getElem_self]

theorem List.flatMap_range_getElem? (l : List Heap.Val)
    : (List.range l.length).flatMap (fun k => (l[k]?).elim [] Heap.Val.addrs)
      = l.flatMap Heap.Val.addrs := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, Option.elim, List.getElem?_cons_succ, List.flatMap_cons]
    exact congrArg _ ih

theorem frameHandles_perm_filter
    {Γ : RcCtx} {ρh : Heap.ValEnv} {xs : List FVarId} (P : FVarId → Bool)
    : (frameHandles Γ ρh xs).Perm
      (frameHandles Γ ρh (xs.filter P) ++ frameHandles Γ ρh (xs.filter fun x => ! P x)) := by
  unfold frameHandles
  rw [← List.flatMap_append]
  exact (List.filter_append_perm P xs).symm.flatMap_right _

theorem ObjsRep.of_getElem {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val},
      ps.length = vs.length → (∀ k (hk : k < ps.length) (hk' : k < vs.length), ObjRep σ ps[k] vs[k])
        → ObjsRep σ ps vs
  | [], [], _, _ => trivial
  | p :: ps, v :: vs, hl, h => ⟨
    h 0 (by simp) (by simp),
    ObjsRep.of_getElem (by simpa using hl) fun k hk hk' =>
      h (k + 1) (by simpa using hk) (by simpa using hk')
  ⟩
  | [], _ :: _, hl, _
  | _ :: _, [], hl, _ => by
    simp at hl

theorem List.flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x)
    : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId} {gs : Ghosts}
  {Γ : RcCtx} {X : TokCtx} {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv}

/--
A token without garbage fields becomes an exclusive object that takes over the references of
the ghosts of its fields.
-/
theorem SimInvTokG.convert
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {t : FVarId} {ti : TokInfo}
    (hti : X.toks t = some ti) (hfl : ti.flag = none) (hgar : ti.garbage = [])
    : ∃ gs' ρpg' ρhg',
      SimInvTokG S consts G Init σ₀ R E V gs' ρpg' ρhg' σ
        (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) ρp ρh := by
  have htV := (hX.tokV t (by simp [hti])).1
  have htΓ := (hX.tokV t (by simp [hti])).2
  have htg := hX.not_ghost htV
  obtain ⟨a, hta, hp⟩ := hX.ptrTok hti hfl
  obtain ⟨c, pc, hpt, hne, hty, hpr, ha, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh⟩ := hp
  let L : Ghosts := gs.filter fun e => e.2.1 = t
  let gs' : Ghosts := gs.filter fun e => e.2.1 ≠ t
  have hmemL : ∀ e, e ∈ L ↔ e ∈ gs ∧ e.2.1 = t := fun e => by simp [L]
  have hmem' : ∀ e, e ∈ gs' ↔ e ∈ gs ∧ e.2.1 ≠ t := fun e => by simp [gs']
  have hsubL : L.Sublist gs := List.filter_sublist
  have hsub' : gs'.Sublist gs := List.filter_sublist
  have hids' : ∀ y, y ∈ gs'.ids → y ∈ gs.ids := fun y hy => (hsub'.map _).subset hy
  have hidsL : ∀ y, y ∈ L.ids → y ∈ gs.ids := fun y hy => (hsubL.map _).subset hy
  have hdisj : ∀ y, y ∈ L.ids → y ∉ gs'.ids := fun y hy hy' => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨e', he', he'1⟩ := List.mem_map.1 hy'
    have := Ghosts.eq_of_map (·.1) hX.gnd ((hmem' e').1 he').1 ((hmemL e).1 he).1 he'1
    subst this
    exact ((hmem' e').1 he').2 ((hmemL e').1 he).2
  have hsplit : ∀ y, y ∈ gs.ids → y ∈ L.ids ∨ y ∈ gs'.ids := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    by_cases het : e.2.1 = t
    · exact .inl (List.mem_map.2 ⟨e, (hmemL e).2 ⟨he, het⟩, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨e, (hmem' e).2 ⟨he, het⟩, rfl⟩)
  have hgv
      : ∀ e ∈ L, e.2.2 < pc.objs.length → ρpg e.1 = pc.objs[e.2.2]? ∧ ρhg e.1 = c.objs[e.2.2]? := by
    rintro ⟨g, t', k⟩ he hk
    obtain ⟨hm, rfl⟩ := (hmemL _).1 he
    obtain ⟨g', hm', h1, h2⟩ := hgh k hk (by simp [hgar])
    have := Ghosts.eq_of_map (·.2) hX.gnd₂ hm' hm rfl
    cases this
    exact ⟨h1, h2⟩
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hΓs
      : ∀ y i, Γ.withGhosts gs'.ids y = some i → Γ.withGhosts gs.ids y = some i := fun y i hy => by
    by_cases hy' : y ∈ gs'.ids
    · rw [RcCtx.withGhosts_of_mem hy'] at hy; rw [RcCtx.withGhosts_of_mem (hids' y hy')]; exact hy
    · rw [RcCtx.withGhosts_of_not_mem hy'] at hy
      rw [RcCtx.withGhosts_of_not_mem (hX.ctx_not_ghost hy)]
      exact hy
  have htxs : t ∉ xs := fun h => by
    have := (hxs t).2 h; rw [RcCtx.withGhosts_of_not_mem htg, htΓ] at this; cases this
  have hok := hX.inv.frame.heap_of_covers hc
  let P : FVarId → Bool := fun y => decide (y ∈ L.ids)
  let hfun : FVarId × FVarId × Nat → List Addr := fun e => (ρhg e.1).elim [] Heap.Val.addrs
  let ffun : Nat → List Addr := fun k => (c.objs[k]?).elim [] Heap.Val.addrs
  let Llt := L.filter fun e => decide (e.2.2 < pc.objs.length)
  let Lge := L.filter fun e => ! decide (e.2.2 < pc.objs.length)
  have hB : (frameHandles (Γ.withGhosts gs.ids) ρhg (xs.filter P)).Perm
      (c.objs.flatMap Heap.Val.addrs ++ Lge.flatMap hfun) := by
    have h5 : (xs.filter P).Perm L.ids := by
      refine (List.perm_ext_iff_of_nodup (hc.1.filter _) (hX.gnd.sublist (hsubL.map _))).2 fun y =>
        ?_
      simp only [List.mem_filter, P, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hc.2 y (by rw [RcCtx.withGhosts_of_mem (hidsL y h)]; rfl), h⟩⟩
    have h6 : frameHandles (Γ.withGhosts gs.ids) ρhg L.ids = L.flatMap hfun := by
      unfold frameHandles Ghosts.ids
      rw [List.flatMap_map]
      refine List.flatMap_congr' fun e he => ?_
      have hg : e.1 ∈ gs.ids := hidsL _ (List.mem_map.2 ⟨e, he, rfl⟩)
      have hgw := RcCtx.withGhosts_of_mem (Γ := Γ) hg
      simp only [Ghosts.ids] at hgw
      simp only [varHandles, hgw, ghostInfo, hfun]
      cases ρhg e.1 with
      | none => rfl
      | some v => cases v <;> simp [Heap.Val.addrs]
    have h7 := List.filter_append_perm (fun e => decide (e.2.2 < pc.objs.length)) L
    have h8 : Llt.flatMap hfun = (Llt.map (·.2.2)).flatMap ffun := by
      rw [List.flatMap_map]
      refine List.flatMap_congr' fun e he => ?_
      obtain ⟨heL, hk⟩ := List.mem_filter.1 he
      simp only [hfun, ffun, (hgv e heL (by simpa using hk)).2]
    have h9 : (Llt.map (·.2.2)).Perm (List.range pc.objs.length) := by
      have hndl : (Llt.map (·.2)).Nodup := hX.gnd₂.sublist ((List.filter_sublist.trans hsubL).map _)
      have hmap : Llt.map (·.2) = (Llt.map (·.2.2)).map fun k => (t, k) := by
        rw [List.map_map]
        refine List.map_congr_left fun e he => ?_
        obtain ⟨heL, -⟩ := List.mem_filter.1 he
        have := ((hmemL e).1 heL).2
        simp [← this]
      rw [hmap] at hndl
      have hnd : (Llt.map (·.2.2)).Nodup :=
        List.Pairwise.of_map (fun k => (t, k)) (fun a b h e => h (by rw [e])) hndl
      refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun k => ?_
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩; simpa using (List.mem_filter.1 he).2
      · intro hk
        obtain ⟨g, hm, -⟩ := hgh k hk (by simp [hgar])
        exact ⟨(g, t, k), List.mem_filter.2 ⟨(hmemL _).2 ⟨hm, rfl⟩, by simpa using hk⟩, rfl⟩
    have h10 : (List.range pc.objs.length).flatMap ffun = c.objs.flatMap Heap.Val.addrs := by
      rw [← hlen]; exact List.flatMap_range_getElem? c.objs
    refine ((h5.flatMap_right _).trans ?_)
    change (L.ids.flatMap (varHandles (Γ.withGhosts gs.ids) ρhg)).Perm _
    have h6' : L.ids.flatMap (varHandles (Γ.withGhosts gs.ids) ρhg) = L.flatMap hfun := h6
    rw [h6']
    refine (h7.symm.flatMap_right _).trans ?_
    rw [List.flatMap_append]
    refine List.Perm.append_right _ ?_
    change (Llt.flatMap hfun).Perm _
    rw [h8, ← h10]
    exact h9.flatMap_right _
  have hC
      : frameHandles (Γ.withGhosts gs.ids) ρhg (xs.filter fun x => ! P x)
        = frameHandles (Γ.withGhosts gs'.ids) ρhg (xs.filter fun x => ! P x) :=
    frameHandles_congr fun y hy => by
      have hyL : y ∉ L.ids := by simpa [P] using (List.mem_filter.1 hy).2
      by_cases hyg : y ∈ gs.ids
      · rcases hsplit y hyg with h | h
        · exact absurd h hyL
        · simp only [varHandles, RcCtx.withGhosts_of_mem hyg, RcCtx.withGhosts_of_mem h]
      · have hyg' : y ∉ gs'.ids := fun h => hyg (hids' y h)
        simp only [varHandles, RcCtx.withGhosts_of_not_mem hyg, RcCtx.withGhosts_of_not_mem hyg']
  have hD : frameHandles (Γ.withGhosts gs'.ids) ρhg (xs.filter P) = [] := by
    unfold frameHandles
    refine List.flatMap_eq_nil_iff.2 fun y hy => varHandles_of_none ?_
    have hyL : y ∈ L.ids := by simpa [P] using (List.mem_filter.1 hy).2
    rw [RcCtx.withGhosts_of_not_mem (hdisj y hyL)]
    exact hX.ghost_none (hidsL y hyL)
  have hpermA : (frameHandles (Γ.withGhosts gs.ids) ρhg xs).Perm
      ((c.objs.flatMap Heap.Val.addrs ++ Lge.flatMap hfun)
        ++ frameHandles (Γ.withGhosts gs'.ids) ρhg xs) := by
    refine (frameHandles_perm_filter P).trans ?_
    rw [hC]
    refine List.Perm.append hB ?_
    refine List.Perm.symm ((frameHandles_perm_filter P).trans ?_)
    rw [hD, List.nil_append]
  have hok₁ : HeapOk S σ
      (E ++ frameHandles (Γ.withGhosts gs'.ids) ρhg xs ++ c.objs.flatMap Heap.Val.addrs) :=
    hok.weaken (M := Lge.flatMap hfun) (by
      rw [List.perm_iff_count] at hpermA ⊢
      intro z
      have := hpermA z
      simp only [List.count_append] at this ⊢
      omega)
  have hgfield
      : ∀ k (hk : k < c.objs.length), ∃ g,
        g ∈ gs.ids ∧ ρhg g = some c.objs[k]
          ∧ ∃ pv, ρpg g = some pv ∧ pc.objs[k]? = some pv := fun k hk => by
    obtain ⟨g, hm, h1, h2⟩ := hgh k (hlen ▸ hk) (by simp [hgar])
    refine ⟨g, List.mem_map.2 ⟨_, hm, rfl⟩, by rw [h2, List.getElem?_eq_getElem hk], ?_⟩
    obtain ⟨pv, hpv⟩ : ∃ pv, pc.objs[k]? = some pv :=
      ⟨pc.objs[k]'(hlen ▸ hk), List.getElem?_eq_getElem _⟩
    exact ⟨pv, by rw [h1, hpv], hpv⟩
  have hheldg
      : ∀ k (hk : k < c.objs.length) r,
        c.objs[k] = .ptr r → HeldBy (Γ.withGhosts gs.ids) ρhg E r := fun k hk r hr => by
    obtain ⟨g, hg, h1, -⟩ := hgfield k hk
    refine .inr ⟨g, ?_⟩
    have h1' : ρhg g = some (.ptr r) := h1.trans (congrArg some hr)
    simp [varHandles, RcCtx.withGhosts_of_mem hg, h1', ghostInfo]
  have hnl₁ : ¬ σ.LiveFrom
      (E ++ frameHandles (Γ.withGhosts gs'.ids) ρhg xs
        ++ (Heap.ObjData.ctor c).children.flatMap Heap.Val.addrs)
      a := by
    rintro ⟨r, hr, hra⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact hnl r
        (HeldBy.mono_ctx (fun y i hy => ⟨hΓs y i hy, rfl⟩) (HeldBy.of_mem_frameHandles hr)) hra
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (Heap.Val.mem_flatMap_addrs.1 hr)
      exact hnl r (hheldg k hk r hkv) hra
  have hobj : ∀ v ∈ (Heap.ObjData.ctor c).children, v.isObj = true := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨g, hg, h1, -⟩ := hgfield k hk
    obtain ⟨pv, hv', hf⟩ := hX.inv.frame.facts (RcCtx.withGhosts_of_mem hg) trivial
    have e := hf.hh
    rw [h1] at e
    cases e
    exact hf.hty
  have hself : Heap.Val.ptr a ∉ (Heap.ObjData.ctor c).children := fun h =>
    hnl₁ ⟨a, List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 h), .refl ha⟩
  have hok₂ := hok₁.adopt (d := .ctor c) ha hnl₁ hobj hself
  let it : VarInfo := ⟨.obj 1 true none, ti.ty, none⟩
  have htgs' : t ∉ gs'.ids := fun h => htg (hids' t h)
  have hρhgt : ρhg t = some (.ptr a) := by rw [(hX.ag t htg).2]; exact hta
  have hρpgt : ρpg t = some (.ctor pc) := by rw [(hX.ag t htg).1]; exact hpt
  have hvt : varHandles ((Γ.withGhosts gs'.ids).set t (some it)) ρhg t = [a] := by
    simp [varHandles, hρhgt, it]
  have hfh
      : frameHandles ((Γ.withGhosts gs'.ids).set t (some it)) ρhg xs
        = frameHandles (Γ.withGhosts gs'.ids) ρhg xs :=
    frameHandles_congr fun y hy => by
      have hyt : y ≠ t := fun h => htxs (h ▸ hy)
      simp only [varHandles, RcCtx.set_ne _ _ hyt]
  have hok₃
      : HeapOk S σ (E ++ frameHandles ((Γ.withGhosts gs'.ids).set t (some it)) ρhg (t :: xs)) := by
    rw [frameHandles_cons, hvt, hfh]
    refine hok₂.perm ?_
    rw [List.perm_iff_count]
    intro z
    simp only [List.count_append]
    omega
  have hnew
      : ∀ y i,
        y ≠ t → ((Γ.withGhosts gs'.ids).set t (some it)) y = some i
          → Γ.withGhosts gs.ids y = some i := fun y i hyt hy => by
    rw [RcCtx.set_ne _ _ hyt] at hy; exact hΓs y i hy
  have hnewg
      : ∀ y i,
        y ≠ t → ((Γ.withGhosts gs'.ids).set t (some it)) y = some i → i.mode ≠ .obj 1 false none
          → Γ y = some i := fun y i hyt hy hm => by
    have h := hnew y i hyt hy
    by_cases hyg : y ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hyg] at h; cases h; exact absurd rfl hm
    · rwa [RcCtx.withGhosts_of_not_mem hyg] at h
  have hcn : Covers ((Γ.withGhosts gs'.ids).set t (some it)) (t :: xs) := ⟨
    List.nodup_cons.2 ⟨htxs, hc.1⟩,
    fun y hy => by
      by_cases hyt : y = t
      · rw [hyt]; exact List.mem_cons_self ..
      · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hy
        exact List.mem_cons_of_mem _ (hc.2 y (by simp [hnew y i hyt hi]))
  ⟩
  have hobjs : ObjsRep σ pc.objs c.objs :=
    ObjsRep.of_getElem hlen.symm fun k hk hk' => by
      obtain ⟨g, hg, h1, pv, h2, h3⟩ := hgfield k hk'
      obtain ⟨pv', hv', hf⟩ := hX.inv.frame.facts (RcCtx.withGhosts_of_mem hg) trivial
      have e1 := hf.hp
      rw [h2] at e1
      cases e1
      have e2 := hf.hh
      rw [h1] at e2
      cases e2
      rw [List.getElem?_eq_getElem hk] at h3
      cases h3
      exact hf.rep.objRep hf.hty
  have hobj : ObjRep σ (.ctor pc) (.ptr a) := by
    simp only [ObjRep.ctor_def, hne, ↓ reduceIte]
    exact ⟨c, ⟨a, 1, rfl, ha⟩, htag, hobjs, hus, hsc⟩
  have hmt : it.mode ≠ .token := by simp [it]
  have hvf : VarFacts σ (Footprint σ₀ R) ρpg ρhg E t it (.ctor pc) (.ptr a) := {
    hp := hρpgt
    hh := hρhgt
    rep := .inr hobj
    ty := hty
    hty := Heap.Val.hasTy_ptr_of_ctor hty hne
    ign := fun h => absurd h (not_ignored_of_possibleRef hpr)
    shape := fun c h => (by cases h)
    fp := fun b hb => by cases hb; exact .inl hfa
    mode := ⟨
      fun _ => Nat.one_pos,
      fun _ => ⟨rfl, rfl, fun b hb => by cases hb; exact ⟨_, ha⟩⟩,
      fun ps b h => (by cases h)
    ⟩
  }
  have hF : FrameOk S σ (Footprint σ₀ R) ((Γ.withGhosts gs'.ids).set t (some it)) ρpg ρhg E := by
    refine FrameOk.of_covers hcn hok₃
      (fun y i hy => ?_)
      (fun x i n e ps b hx hm hxb p hp => ?_)
      ?_
      (fun x i b hx hex hxb y j hyx hy hjig => ?_)
    · by_cases hyt : y = t
      · rw [hyt, RcCtx.set_same, Option.some.injEq] at hy
        subst hy
        rw [hyt]
        exact (VarOk_ne hmt).2 ⟨_, _, hvf⟩
      · exact hX.inv.frame.vars y i (hnew y i hyt hy)
    · have hxt : x ≠ t := by rintro rfl; simp [it] at hx; subst hx; cases hm
      have hxΓ := hnewg x i hxt hx (by rw [hm]; simp)
      obtain ⟨j, hj, hl, hig⟩ := hX.inv.frame.wf x i n e ps b (hnew x i hxt hx) hm hxb p hp
      have hpV := hX.backV x i n e ps hxΓ hm p hp
      have hpg := hX.not_ghost hpV
      have hpt' : p ≠ t := by rintro rfl; rw [RcCtx.withGhosts_of_not_mem hpg, htΓ] at hj; cases hj
      refine ⟨j, ?_, hl, hig⟩
      rw [RcCtx.set_ne _ _ hpt', RcCtx.withGhosts_of_not_mem (fun h => hpg (hids' p h))]
      rwa [RcCtx.withGhosts_of_not_mem hpg] at hj
    · obtain ⟨rk, hrk⟩ := hX.inv.frame.ranked
      refine ⟨rk, fun x i n e ps b hx hm hxb p hp => ?_⟩
      have hxt : x ≠ t := by rintro rfl; simp [it] at hx; subst hx; cases hm
      exact hrk x i n e ps b (hnew x i hxt hx) hm hxb p hp
    · by_cases hxt : x = t
      · subst hxt
        rw [hρhgt, Option.some.injEq, Heap.Val.ptr.injEq] at hxb
        subst hxb
        exact hnv y j (hnew y j hyx hy)
      · by_cases hyt : y = t
        · subst hyt
          rw [hρhgt]
          intro hab
          cases hab
          exact hnv x i (hnew x i hxt hx) hxb
        · exact hX.inv.frame.noAlias x i b (hnew x i hxt hx) hex hxb y j hyx (hnew y j hyt hy) hjig
  rw [RcCtx.set_withGhosts htgs'] at hF
  let ρpg' := ghostEnv gs'.ids ρpg ρp
  let ρhg' := ghostEnv gs'.ids ρhg ρh
  have hagr
      : ∀ y, ((Γ.set t (some it)).withGhosts gs'.ids y).isSome → ρpg y = ρpg' y ∧ ρhg y = ρhg' y :=
    ghostEnv_agree (Γ := Γ.set t (some it)) (gs' := gs'.ids)
    (ρpg := ρpg) (ρpg' := ρpg) (ρp' := ρp) (ρhg := ρhg) (ρhg' := ρhg) (ρh' := ρh)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun y hy hyg => hX.ag y fun h => by
      rcases hsplit y h with h | h
      · have hyt : y ≠ t := fun e => htg (e ▸ hidsL y h)
        rw [RcCtx.set_ne _ _ hyt, hX.ghost_none (hidsL y h)] at hy
        cases hy
      · exact hyg h)
  have hF' := hF.congr_env hagr
  have hheldn
      : ∀ r,
        HeldBy ((Γ.set t (some it)).withGhosts gs'.ids) ρhg' E r
          → HeldBy (Γ.withGhosts gs.ids) ρhg E r ∨ r = a := by
    rintro r (hr | ⟨y, hy⟩)
    · exact .inl (.inl hr)
    · cases hyi : ((Γ.set t (some it)).withGhosts gs'.ids) y with
      | none => rw [varHandles_of_none hyi] at hy; cases hy
      | some i =>
        have hag := (hagr y (by simp [hyi])).2
        by_cases hyt : y = t
        · subst hyt
          rw [← RcCtx.set_withGhosts htgs', RcCtx.set_same] at hyi
          cases hyi
          simp [varHandles, ← RcCtx.set_withGhosts htgs', ← hag, hρhgt, it] at hy
          exact .inr hy
        · rw [← RcCtx.set_withGhosts htgs'] at hyi
          have hy' := hnew y i hyt hyi
          refine .inl (.inr ⟨y, ?_⟩)
          have he
              : varHandles ((Γ.set t (some it)).withGhosts gs'.ids) ρhg' y
                = varHandles (Γ.withGhosts gs.ids) ρhg y := by
            unfold varHandles
            rw [← hag, ← RcCtx.set_withGhosts htgs', hyi, hy']
          rw [← he]
          exact hy
  have hX'toks : ∀ q, (X.setTok t none).toks q = if q = t then none else X.toks q := fun q => by
    simp [TokCtx.setTok]
  have hX'tok
      : ∀ q tq, (X.setTok t none).toks q = some tq → q ≠ t ∧ X.toks q = some tq := fun q tq h => by
    rw [hX'toks] at h
    by_cases hqt : q = t
    · simp [hqt] at h
    · simp only [hqt, ↓ reduceIte] at h; exact ⟨hqt, h⟩
  have hX'some : ∀ q, ((X.setTok t none).toks q).isSome → q ≠ t ∧ (X.toks q).isSome := fun q h => by
    obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨h1, h2⟩ := hX'tok q tq htq
    exact ⟨h1, by simp [h2]⟩
  have hΓ'y : ∀ y, y ≠ t → (Γ.set t (some it)) y = Γ y := fun y hy => RcCtx.set_ne _ _ hy
  refine ⟨
    gs',
    ρpg',
    ρhg',
    ⟨
      hX.gnd.sublist (hsub'.map _),
      hX.gnd₂.sublist (hsub'.map _),
      fun g hg => hX.gV g (hids' g hg),
      fun y hy => by simp [ρpg', ρhg', ghostEnv, hy],
      ⟨hF', hX.inv.foot, hX.inv.glob, hX.inv.pres⟩,
      fun y hy => ?_,
      fun q hq => ?_,
      fun q tq hq => ?_,
      fun g q k hm => ?_,
      fun q q' b hqq hq hq' hqb => ?_,
      fun y q k hf => ?_,
      hX.bools,
      hX.ptrs,
      fun y i n e ps hy hm p hp => ?_
    ⟩
  ⟩
  · by_cases hyt : y = t
    · rw [hyt]; exact htV
    · rw [hΓ'y y hyt] at hy; exact hX.domV y hy
  · obtain ⟨hqt, hq'⟩ := hX'some q hq
    exact ⟨(hX.tokV q hq').1, by rw [hΓ'y q hqt]; exact (hX.tokV q hq').2⟩
  · obtain ⟨hqt, hq'⟩ := hX'tok q tq hq
    have htk := hX.toks q tq hq'
    refine htk.reghost_ghostEnv ⟨rfl, rfl, fun _ h => h⟩ rfl rfl
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun b hqb hnlb r hr => ?_)
      (fun b hqb y j hy hyb => ?_)
      (fun g k hm _ => (hmem' _).2 ⟨hm, hqt⟩)
    · have hba : b ≠ a := by
        rintro rfl; exact hX.dist q t b hqt (by simp [hq']) (by simp [hti]) hqb hta
      rcases hheldn r hr with h | rfl
      · exact hnlb r h
      · intro hrb
        cases hrb with
        | refl => exact hba rfl
        | @child _ o v _ hy hv hrest =>
          rw [ha] at hy
          cases hy
          obtain ⟨r', rfl⟩ := hrest.isPtr
          obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
          exact hnlb r' (hheldg k hk r' hkv) hrest
    · change ρhg' y = _ at hyb
      have hyt : y ≠ t := by
        intro hyt'
        rw [hyt'] at hyb
        have := (hagr t (by rw [← RcCtx.set_withGhosts htgs']; simp)).2
        rw [← this, hρhgt, Option.some.injEq, Heap.Val.ptr.injEq] at hyb
        subst hyb
        exact hX.dist q t a hqt (by simp [hq']) (by simp [hti]) hqb hta
      have hy₀ := hy
      rw [← RcCtx.set_withGhosts htgs'] at hy
      have := (hagr y (by rw [hy₀]; rfl)).2
      exact ⟨y, j, hnew y j hyt hy, by rw [this]; exact hyb⟩
  · obtain ⟨hm₀, hqt⟩ := (hmem' _).1 hm
    obtain ⟨tq, b, hq, hk, hb⟩ := hX.gh g q k hm₀
    exact ⟨tq, b, by rw [hX'toks]; simp [hqt, hq], hk, hb⟩
  · exact hX.dist q q' b hqq (hX'some q hq).2 (hX'some q' hq').2 hqb
  · obtain ⟨h1, h2, hptr, himp⟩ := hX.flds y q k hf
    refine ⟨h1, h2, fun ⟨i, hi⟩ => ?_, fun hcond b hqb => himp ?_ b hqb⟩
    · by_cases hqt : q = t
      · exact ⟨a, hqt ▸ hta⟩
      · exact hptr ⟨i, by rw [hΓ'y q hqt] at hi; exact hi⟩
    · rcases hcond with ⟨i, hi, hr⟩ | h
      · by_cases hqt : q = t
        · exact .inr (by rw [hqt]; simp [hti])
        · exact .inl ⟨i, by rw [hΓ'y q hqt] at hi; exact hi, hr⟩
      · exact .inr (hX'some q h).2
  · have hyt : y ≠ t := by rintro rfl; simp at hy; subst hy; cases hm
    rw [hΓ'y y hyt] at hy
    exact hX.backV y i n e ps hy hm p hp

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_coverTok
    {Γ Γ₁ : RcCtx} {X : TokCtx} {t y : FVarId} {ti : TokInfo} {j : Nat} {c : Code .impure}
    (hti : X.toks t = some ti) (hfl : ti.flag = none) (hfy : X.flds y = some (t, j))
    (hyo : Γ.ArgObj (.fvar y)) (hcons : Γ.consumeArg (.fvar y) = some Γ₁) (hwf₁ : Γ₁.WF)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ₁
      (((X.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) }))
      c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  obtain ⟨a, hxa, hp⟩ := hX.ptrTok hti hfl
  obtain ⟨c₀, pc, hpx, -, -, -, ha, -, hlen, -⟩ := hp
  obtain ⟨hpy₀, -, -, himp⟩ := hX.flds y t j hfy
  obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp (.inr (by simp [hti])) a hxa
  rw [ha] at hbc
  cases hbc
  obtain ⟨pvy, hpy⟩ := Option.isSome_iff_exists.1 hpy₀
  rw [hpx, hpy] at hpi
  simp only [Option.bind_some, Impure.Val.getObj?] at hpi
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  obtain ⟨vy, hvy, hW, hheap, hrep, hty, hkind, hfp, hna, hvar⟩ :=
    hX.consumeArgFacts hyo hcons hc (pvy := pvy) hpy
  have hjl : j < pc.objs.length := (List.getElem?_eq_some_iff.1 hpi).1
  obtain ⟨gs', ρpg', ρhg', hX'⟩ :=
    hX.osetCore hti hfl hW hwf₁ hc hxs hheap hrep hty hkind hfp hna hvar hpx hjl hxa ha
  have hcv : c₀.objs[j]? = some vy := hci.trans hvy
  rw [List.set_of_getElem? hcv, List.set_of_getElem? hpi, Impure.Ctor.eta, Heap.State.set_self ha,
      Impure.ValEnv.set_self hpx]
    at hX'
  exact ih ⟨gs', ρpg', ρhg', hX'⟩ hb hnd hn hfv hbV hj hr hwp

theorem sim_convertTok
    {Γ : RcCtx} {X : TokCtx} {t : FVarId} {ti : TokInfo} {c : Code .impure}
    (hti : X.toks t = some ti) (hfl : ti.flag = none) (hgar : ti.garbage = [])
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩))
      (X.setTok t none) c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  obtain ⟨gs', ρpg', ρhg', hX'⟩ := hX.convert hti hfl hgar
  exact ih ⟨gs', ρpg', ρhg', hX'⟩ hb hnd hn hfv hbV hj hr hwp

end

end Lean.Compiler.LCNF.Sem
