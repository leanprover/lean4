module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimAlloc
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of `reset` and `reuse`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll ReleaseFields)

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post}
  {K : Impure.Trace → Heap.Val → Heap.State → Prop}

/-- A step that keeps the objects with count one that the frame holds. -/
theorem FrameOk.step'
    {Fp : Addr → Prop} {σ' : Heap.State} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs) (hok' : HeapOk S σ' (E ++ frameHandles Γ ρh xs))
    (hpres : Preserve σ σ' (E ++ frameHandles Γ ρh xs))
    (hrc : ∀ b d, b ∈ E ++ frameHandles Γ ρh xs → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩)
    : FrameOk S σ' Fp Γ ρp ρh E :=
  hF.step hc hok' hpres fun z jz b d hz hex hb hbd =>
    hrc b d
      (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hz])) (hF.excl_obj hz hex hb).2))
      hbd

/-- After the only reference to `a` is taken out of the frame, nothing in it points to `a`. -/
theorem FrameOk.not_ptr_unheld
    {Fp : Addr → Prop} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs)
    {a : Addr} {d : Heap.ObjData}
    (hok : HeapOk S σ (E ++ frameHandles Γ ρh xs ++ [a])) (ha : σ.heap a = some ⟨1, d⟩)
    : ∀ z j, Γ z = some j → ρh z ≠ some (.ptr a) := by
  intro z j hz hza
  have hnm := hok.not_mem ha
  by_cases ht : j.mode = .token
  · exact hnm (List.mem_append_right _
      (mem_frameHandles (hc.2 z (by simp [hz])) (hF.excl_obj hz (.inr ht) hza).2))
  by_cases hn : j.mode = .nonref
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars z j hz)
    have := hf.mode
    rw [hn] at this
    rw [hf.hh] at hza
    cases hza
    exact this a rfl
  · exact hok.not_prot ha (hF.prot hc hz hn hza)

/-- An object with count one held by `L` is reachable from no other protected object. -/
theorem HeapOk.unreached
    {L : List Addr} (hok : HeapOk S σ L)
    {b c : Addr} {d : Heap.ObjData}
    (hb : b ∈ L) (hb1 : σ.heap b = some ⟨1, d⟩) (hc : σ.Prot L c) (hcb : c ≠ b)
    : ¬ σ.Reaches (.ptr c) b := by
  intro hr
  rcases hr.last' with h | ⟨b', o, hr', ho, hch⟩
  · cases h; exact hcb rfl
  · exact hok.not_child_of_prot (hc.reaches hok hr') ho hb hb1 hch

theorem Heap.State.Keeps.of_unreached
    {σ : Heap.State} {a : Addr} {o : Heap.Obj} {v : Heap.Val} (h : ∀ b, σ.Reaches v b → b ≠ a)
    : σ.Keeps (σ.set a o) v := fun b o' hr hb =>
  ⟨o', by simp [h b hr, hb], rfl⟩

/-- `let x := reset n y`. -/
theorem sim_reset
    {Δp : Impure.Env} {Δ : Heap.Env} {n : Nat} {y : FVarId} {h} {i : VarInfo} {m : Nat} {e : Bool}
    {b : Option (List FVarId)}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    (hpr : ty.isPossibleRef = true) (hy : Γ y = some i) (hm : i.mode = .obj (m + 1) e b)
    (hcons : Γ.consume y = some Γ₁) (hd : (Γ₁.bind x ty .token).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.reset n y h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.reset n y h) t σ K := by
  obtain ⟨pc, hyv, ⟨hne, hn⟩, hwp⟩ := Impure.LetValue.wp_reset.1 hwp
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy (by unfold VarInfo.IsLive; rw [hm]; trivial)
  have hig : ¬ IsIgnoredTy i.ty := fun hi => by have := hf.ign hi; rw [hm] at this; cases this
  rw [hf.hp] at hyv
  cases hyv
  have hobj : ObjRep σ (.ctor pc) hv := by
    rcases hf.rep with ⟨sv, h, -⟩ | h
    · cases h
    · exact h
  obtain ⟨a, rc, c, rfl, ha, htag, hobjs, hus, hss⟩ := hobj.ctor_ptr hne
  have hfpa : Footprint σ₀ R a ∨ σ.Persistent a := (hf.fp) a rfl
  simp only [Heap.LetValue.wp, hf.hh, ha, Option.Holds_bind, Option.Holds_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨by rw [← hobjs.length]; exact hn, ?_⟩
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  have hW₁ : Weak Γ Γ₁ := consumeN_weak hcons
  have hok₀ := hinv.frame.heap_of_covers hc
  have hperm := consumeN_handles hcons ρh hc.1 (hc.2 y (by simp [hy]))
  have hcH : consumedH Γ ρh y 1 = [a] := by
    unfold consumedH; rw [hy, hf.hh]; rcases i with ⟨mi, tyi, ci⟩; simp only at hm; subst hm; rfl
  rw [hcH] at hperm
  have hib : (Γ₁.bind x ty .token) = Γ₁.set x (some ⟨.token, ty, none⟩) := by
    rw [RcCtx.bind_eq]; simp [hpr]
  rw [hib] at hd
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hW₁ hd hwf
  have hc₂ := hW₂.covers hc
  have hok : HeapOk S σ (E ++ frameHandles (Γ''.set x none) ρh xs ++ [a]) := by
    rw [hfh₂ xs hxs]
    exact hok₀.perm (by rw [List.append_assoc]; exact List.Perm.append_left _ hperm)
  have hok₁ : HeapOk S σ E := hok.of_append.of_append
  by_cases hrc : rc = 1
  · subst hrc
    simp only [↓ reduceIte]
    refine ReleaseFields.of_spec hok ha (by rw [← hobjs.length]; exact Nat.le_of_eq hn)
      fun σ' c' hok' hpres hrc1 hch ha' h1 h2 h3 h4 => ?_
    have hF₂' := hF₂.step' hc₂ hok'.of_append hpres hrc1
    have hpres₀ : Preserve σ σ' E := hpres.mono fun _ h => List.mem_append_left _ h
    refine hK _ _ _ _ hwp (Heap.Val.hasTy_of_token (hKp _ _ hwp) rfl)
      (FieldsKept.of_preserve hF₂ hc₂ hpres) ⟨
      let_finish hF₂' hc₂ hxs hd hwf (by simpa [infoHandles] using hok') ?_
        (fun _ _ _ h => by cases h)
        ?_ ?_,
      hinv.foot.changes (fun b hb => hinv.foot.reaches hok₀ hfpa hb) hch,
      hinv.glob.preserve hok₁ hpres₀,
      hinv.pres.trans hpres₀
    ⟩
    · refine (VarOk_token rfl).2 ⟨pc, .ptr a, by simp, by simp, .inr ⟨c', ⟨a, 1, rfl, ha'⟩, ?_⟩, ?_⟩
      · exact ⟨
          h1.trans htag,
          h2.trans hobjs.length.symm,
          by rw [h3]; exact hus.1.symm,
          by rw [h4]; exact hss.1.symm
        ⟩
      · rintro _ ⟨⟩
        exact ⟨⟨_, ha'⟩, hfpa.resolve_right fun hp => hp.ne_rc_pos ha (by simp)⟩
    · intro _ a' ha' z j hz _
      cases ha'
      exact hF₂'.not_ptr_unheld hc₂ hok' ha' z j hz
    · intro _ a' ha' z j hz _
      cases ha'
      exact hF₂'.not_ptr_unheld hc₂ hok' ha' z j hz
  · simp only [hrc, ↓ reduceIte]
    obtain ⟨σ', hdec⟩ := DecRef.exists hok
    obtain ⟨hok', hpres, hrc1⟩ := DecRef.spec hok hdec
    have hF₂' := hF₂.step' hc₂ hok' hpres hrc1
    have hpres₀ : Preserve σ σ' E := hpres.mono fun _ h => List.mem_append_left _ h
    refine ⟨
      σ',
      hdec,
      hK _ _ _ _ hwp (Heap.Val.hasTy_of_token (hKp _ _ hwp) rfl)
        (FieldsKept.of_preserve hF₂ hc₂ hpres) ⟨
        let_finish hF₂' hc₂ hxs hd hwf (by simpa [infoHandles, Heap.Val.erased] using hok') ?_
          (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        hinv.foot.decRef hok₀ hfpa hdec,
        hinv.glob.preserve hok₁ hpres₀,
        hinv.pres.trans hpres₀
      ⟩
    ⟩
    exact (VarOk_token rfl).2 ⟨pc, .erased, by simp, by simp, .inl rfl, fun _ h => nomatch h⟩

/-- `let x := reuse y info upd as`. -/
theorem sim_reuse
    {Δp : Impure.Env} {Δ : Heap.Env} {y : FVarId} {info : CtorInfo} {upd : Bool}
    {as : Array (Arg .impure)} {h} {i : VarInfo}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : IsObjTy ty)
    (hy : Γ y = some i) (hm : i.mode = .token) (hisref : info.isRef = true)
    (hcidx : info.cidx ≤ maxCtorTag) (hsize : info.size ≤ maxCtorNumObjs)
    (hobj : ∀ a ∈ as.toList, Γ.ArgObj a)
    (hcons : (Γ.set y none).consumeArgs as.toList = some Γ₁)
    (hd : (Γ₁.bind x ty (.obj 1 true none)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.reuse y info upd as h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.reuse y info upd as h) t σ K := by
  obtain ⟨pc, pvs, r, hpc, hpv, hr, ⟨hsh, hupd⟩, hwp⟩ := Impure.LetValue.wp_reuse.1 hwp
  obtain ⟨pc', hv, hpy, hhy, hrep, hu⟩ := (VarOk_token hm).1 (hinv.frame.vars y i hy)
  rw [hpc] at hpy
  cases hpy
  unfold Impure.Val.mkCtor at hr
  split at hr
  case isFalse => cases hr
  rename_i hcond
  have hlen := hcond.1
  simp only [Option.some.injEq] at hr
  subst hr
  have hpt := hKp _ _ hwp
  -- the arguments
  have hWy : Weak Γ (Γ.set y none) := fun z j hz => by
    by_cases hzy : z = y
    · subst hzy; simp at hz
    · rw [RcCtx.set_ne _ _ hzy] at hz; exact ⟨j, hz, InfoLe.refl _⟩
  have hlive : ∀ z, Arg.fvar z ∈ as.toList → ∃ j, Γ z = some j ∧ j.IsLive := fun z hz => by
    obtain ⟨j, hj, hjl⟩ := consumeArgs_live hcons z hz
    have hzy : z ≠ y := by rintro rfl; simp at hj
    exact ⟨j, by rwa [RcCtx.set_ne _ _ hzy] at hj, hjl⟩
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame hlive hpv
  obtain ⟨hreps, hvobj, hvfp⟩ := hrel.objs hobj
  have hvlen : vs.length = pvs.length := by have := hrel.length; omega
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  have hok₀ := hinv.frame.heap_of_covers hc
  have hcy := hWy.covers hc
  have hoky : HeapOk S σ (E ++ frameHandles (Γ.set y none) ρh xs ++ varHandles Γ ρh y) := by
    have hu :=
      frameHandles_update (Γ := Γ) (Γ' := Γ.set y none) (ρh := ρh) (ρh' := ρh) (x := y)
        (fun z hz => by simp only [varHandles, RcCtx.set_ne _ _ hz])
        hc.1 (hc.2 y (by simp [hy]))
    rw [show varHandles (Γ.set y none) ρh y = [] by simp [varHandles]] at hu
    rw [List.append_nil] at hu
    exact hok₀.perm (by rw [List.append_assoc]; exact List.Perm.append_left _ hu)
  obtain ⟨hokc, hW₁⟩ :=
    consumeArgs_heap hcons (hinv.frame.valsOk.weak hWy) ((ArgsObjIn.of_argObj hobj).weak hWy) hvs
      hcy hoky
  have hW : Weak Γ Γ₁ := hWy.trans hW₁
  have hne : ¬(pvs = [] ∧ List.replicate info.usize (none : Option USizeVal) = []
      ∧ (ScalarArea.empty info.ssize).size = 0) := by
    rintro ⟨h1, h2, h3⟩
    simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq] at hisref
    have : info.size = 0 := by rw [← hlen, h1]; rfl
    simp at h2 h3
    omega
  have hev : ρh.evalArgs as = some vs := hvs
  simp only [Heap.LetValue.wp, hev, hhy, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  rcases hrep with rfl | ⟨c, ⟨a, rc, rfl, ha⟩, hfrom⟩
  · -- the token is `lean_box(0)`: allocate
    have hvy : varHandles Γ ρh y = [] := by
      rw [varHandles_of_eq hy hhy]; simp [infoHandles, Heap.Val.erased]
    rw [hvy, List.append_nil] at hokc
    refine ⟨by omega, List.all_eq_true.2 hvobj, by omega, hcidx, hinv.exists_free, fun a ha => ?_⟩
    have hrep : ValRep (σ.set a ⟨1, .ctor (.ofInfo info vs)⟩)
        (.ctor ⟨info.cidx, pvs, List.replicate info.usize none, .empty info.ssize⟩) (.ptr a) := by
      refine .inr ?_
      simp only [ObjRep, hne, ↓ reduceIte]
      refine ⟨
        Heap.Ctor.ofInfo info vs,
        ⟨a, 1, rfl, by simp⟩,
        rfl,
        ObjsRep.frame_fresh ha hreps,
        ⟨rfl, fun i u h => by simp [List.getElem?_replicate] at h⟩,
        rfl,
        fun _ _ _ h => ?_
      ⟩
      simp [ScalarArea.read?, ScalarArea.empty] at h
    have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) hrep
    refine hK _ _ _ _ hwp hhty (FieldsKept.alloc ha)
      (let_fresh (d := .ctor (.ofInfo info vs)) hinv hxΓ hW hd hwf ha
        (fun xs' hc' hxs' => ?_)
        (fun v hv => hvobj v hv)
        trivial
        (fun b hb => hvfp _ hb b rfl)
        hrep hpt hhty
        (fun c hc => by cases hc))
    have hu :=
      frameHandles_update (Γ := Γ) (Γ' := Γ.set y none) (ρh := ρh) (ρh' := ρh) (x := y)
        (fun z hz => by simp only [varHandles, RcCtx.set_ne _ _ hz])
        hc'.1 (hc'.2 y (by simp [hy]))
    rw [show varHandles (Γ.set y none) ρh y = [] by simp [varHandles], hvy] at hu
    simp only [List.append_nil] at hu
    have h0 : HeapOk S σ (E ++ frameHandles (Γ.set y none) ρh xs' ++ []) := by
      simpa using (hinv.frame.heap_of_covers hc').perm (List.Perm.append_left E hu)
    obtain ⟨hokc', -⟩ :=
      consumeArgs_heap hcons (hinv.frame.valsOk.weak hWy) ((ArgsObjIn.of_argObj hobj).weak hWy)
        hvs (hWy.covers hc') h0
    simpa [Heap.ObjData.children, Heap.Ctor.ofInfo] using hokc'
  · -- in place
    obtain ⟨⟨d, hd⟩, hfpa⟩ := hu a rfl
    rw [ha] at hd
    cases hd
    simp only [ha, Option.Holds_bind, Option.Holds_some, Option.some.injEq, exists_eq_left']
    obtain ⟨htag, hol, hul, hsl⟩ := hfrom
    obtain ⟨hs1, hs2, hs3⟩ := hsh
    have hvy : varHandles Γ ρh y = [a] := by rw [varHandles_of_eq hy hhy]; simp [infoHandles, hm]
    rw [hvy] at hokc
    obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hW hd hwf
    have hc₂ := hW₂.covers hc
    have hne_y : ∀ z, ((Γ''.set x none) z).isSome → z ≠ y := fun z hz => by
      obtain ⟨-, h₁⟩ := let_sub hd hz
      obtain ⟨j₁, hj₁⟩ := Option.isSome_iff_exists.1 h₁
      obtain ⟨j₂, hj₂, -⟩ := hW₁ z j₁ hj₁
      rintro rfl
      simp at hj₂
    have hokr : HeapOk S σ
        (E ++ frameHandles (Γ''.set x none) ρh xs ++ [a]
          ++ (Heap.ObjData.ctor { c with tag := info.cidx, objs := vs }).children.flatMap
            Heap.Val.addrs) := by
      rw [hfh₂ xs hxs]; exact hokc
    obtain ⟨hok', hpres⟩ := HeapOk.replace hokr ha (fun v hv => hvobj v hv) trivial
    have hanm := (hokr.of_append).not_mem ha
    have hF₂' :=
      hF₂.step' hc₂ hok'.of_append hpres fun b d hb hbd => by
        have hba : b ≠ a := by rintro rfl; exact hanm hb
        simp [hba, hbd]
    have hpres₀ : Preserve σ (σ.set a ⟨1, .ctor { c with tag := info.cidx, objs := vs }⟩) E :=
      hpres.mono fun _ h => List.mem_append_left _ h
    -- the arguments do not reach the token's object
    have hunr : ∀ v ∈ vs, ∀ b, σ.Reaches v b → b ≠ a := by
      intro v hv b hr hba
      rw [hba] at hr
      obtain ⟨arg, harg, p, hfa⟩ := hrel.exists_of_mem v hv
      cases arg with
      | erased => obtain ⟨-, rfl⟩ := hfa.1 rfl; obtain ⟨_, h⟩ := hr.isPtr; cases h
      | fvar w =>
        obtain ⟨j, hj, hfw⟩ := hfa.2 w rfl
        obtain ⟨j', hj', hjo⟩ := hobj _ harg
        rw [hj] at hj'
        cases hj'
        have hwy : w ≠ y := by
          obtain ⟨j₁, hj₁, -⟩ := consumeArgs_live hcons w harg
          rintro rfl
          simp at hj₁
        obtain ⟨b', rfl⟩ := hr.isPtr
        have hmode : j.mode ≠ .nonref := fun hn => by
          have := hfw.mode
          rw [hn] at this
          exact this b' rfl
        have hb'a : b' ≠ a := fun h => by
          subst h
          exact hinv.frame.noAlias y i b' hy (.inr hm) hhy w j hwy hj (hfw.not_ignored_of_ptr rfl)
            hfw.hh
        refine hok₀.unreached
          (List.mem_append_right _ (mem_frameHandles (hc.2 y (by simp [hy])) (by rw [hvy]; simp)))
          ha (hinv.frame.prot hc hj hmode hfw.hh) hb'a hr
      | type _ h => nomatch h
    refine ⟨
      by omega,
      List.all_eq_true.2 hvobj,
      hcidx,
      by omega,
      by omega,
      by omega,
      fun hu => by rw [htag]; exact hupd hu,
      ?_
    ⟩
    have hrep : ValRep (σ.set a ⟨1, .ctor { c with tag := info.cidx, objs := vs }⟩)
        (.ctor ⟨info.cidx, pvs, List.replicate info.usize none, .empty info.ssize⟩) (.ptr a) := by
      refine .inr ?_
      simp only [ObjRep, hne, ↓ reduceIte]
      refine ⟨
        { c with tag := info.cidx, objs := vs },
        ⟨a, 1, rfl, by simp⟩,
        rfl,
        ObjsRep.frame pvs vs hreps fun v hv => Heap.State.Keeps.of_unreached (hunr v hv),
        ⟨by simp; omega, fun i u h => by simp [List.getElem?_replicate] at h⟩,
        by simp; omega,
        fun _ _ _ h => ?_
      ⟩
      simp [ScalarArea.read?, ScalarArea.empty] at h
    have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) hrep
    refine hK _ _ _ _ hwp hhty
      (FieldsKept.of_preserve hF₂ hc₂ hpres) ⟨
      let_finish hF₂' hc₂ hxs hd hwf ?_ ?_ ?_ ?_ ?_,
      hinv.foot.of_set hfpa (fun b hb => hvfp _ hb b rfl),
      hinv.glob.preserve hok₀.of_append hpres₀,
      hinv.pres.trans hpres₀
    ⟩
    · by_cases hpr : ty.isPossibleRef = true <;> simp [infoHandles, hpr]
      · simpa [List.append_assoc] using hok'
      · exact hok'.of_append
    · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hpt hhty
        (fun c hc => by cases hc)
        (fun b hb => by cases hb; exact .inl hfpa)
        fun _ => ?_
      exact ⟨
        fun _ => by omega,
        fun _ => ⟨
          rfl,
          rfl,
          fun a' ha' => by
            cases ha'; exact ⟨.ctor { c with tag := info.cidx, objs := vs }, by simp⟩
        ⟩,
        fun _ _ h => by cases h
      ⟩
    · intro n e ps hm'; by_cases hpr : ty.isPossibleRef = true <;> simp [hpr] at hm'
    · intro _ a' ha' z j hz hj
      cases ha'
      obtain ⟨j₀, hj₀, hjt, -⟩ := hW₂ z j hz
      have hzy : z ≠ y := hne_y z (by simp [hz])
      exact hinv.frame.noAlias y i a hy (.inr hm) hhy z j₀ hzy hj₀ (hjt ▸ hj)
    · intro _ a' ha' z j hz hex hza
      cases ha'
      obtain ⟨j₀, hj₀, hle⟩ := hW₂ z j hz
      have hzy : z ≠ y := hne_y z (by simp [hz])
      have hex₀ : j₀.IsExcl ∨ j₀.mode = .token := hle.exclOrToken hex
      rcases hex₀ with hex₀ | ht₀
      · have hig : ¬ IsIgnoredTy j₀.ty := fun hi => by
          obtain ⟨n, b, hm₀⟩ := hex₀
          obtain ⟨pv', hv', hf'⟩ := (VarOk_ne (by rw [hm₀]; simp)).1 (hinv.frame.vars z j₀ hj₀)
          have := hf'.ign hi
          rw [hm₀] at this
          cases this
        exact hinv.frame.noAlias y i a hy (.inr hm) hhy z j₀ hzy hj₀ hig hza
      · have h2 :=
          frameHandles_count_two hzy (hinv.frame.excl_obj hj₀ (.inr ht₀) hza).2 (by rw [hvy]; simp)
            (hc.2 z (by simp [hj₀])) (hc.2 y (by simp [hy]))
        have h1 :=
          (hok₀.unique
            (List.mem_append_right _ (mem_frameHandles (hc.2 y (by simp [hy])) (by rw [hvy]; simp)))
            ha).1
        rw [List.count_append] at h1
        omega

end

end Lean.Compiler.LCNF.Sem
