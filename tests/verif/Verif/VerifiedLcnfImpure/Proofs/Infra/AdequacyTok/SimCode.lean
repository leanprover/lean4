module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimLet
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimUpdate
import all Lean.Compiler.LCNF.Basic

/-!
The simulation of the instructions of `RcTyped` other than `let`, `jp`, `jmp`, and `return`, for
`RcTypedTok` code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

theorem RcCtx.refine_withGhosts
    {Γ : RcCtx} {gs : List FVarId} {x : FVarId} (hx : x ∉ gs) (info : CtorInfo)
    : (Γ.withGhosts gs).refine x info = (Γ.refine x info).withGhosts gs := by
  unfold RcCtx.refine
  rw [RcCtx.withGhosts_of_not_mem hx]
  split
  · grind [RcCtx.set_withGhosts]
  · rfl

theorem RcCtx.refine_cases (Γ : RcCtx) (x : FVarId) (info : CtorInfo) (y : FVarId)
    : Γ.refine x info y = Γ y
      ∨ (y = x
        ∧ ∃ i : VarInfo,
          Γ x = some i
            ∧ Γ.refine x info y
              = some {
                i with
                mode := if info.isRef then i.mode else .nonref
                ctor? := i.ctor?.or (some info)
              }) := by
  unfold RcCtx.refine
  cases hx : Γ x with
  | none => exact .inl rfl
  | some i =>
    rcases i with ⟨m, ty, c⟩
    by_cases hyx : y = x
    · subst hyx
      cases m <;> simp [RcCtx.set, hx]
    · cases m <;> simp [RcCtx.set, hyx]

theorem Alts.fv_of_mem {k : Code .impure}
    : ∀ {alts : List (Alt .impure)},
      ((∃ info h, Alt.ctorAlt info k h ∈ alts) ∨ Alt.default k ∈ alts)
        → ∀ z, Code.fv k z → Alts.fv alts z
  | [], h => by simp at h
  | a :: alts, h => by
    intro z hz
    rcases h with ⟨info, hh, hm⟩ | hm
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exact .inl hz
      · have := Alts.fv_of_mem (alts := alts) (.inl ⟨info, hh, hm'⟩) z hz
        rcases a with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ <;> exact .inr this
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exact .inl hz
      · have := Alts.fv_of_mem (alts := alts) (.inr hm') z hz
        rcases a with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ <;> exact .inr this

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

variable
  {E : List Addr} {σ₀ : Heap.State} {R : List Heap.Val} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {x : FVarId} {pv : Impure.Val} {Γ : RcCtx} {X : TokCtx} {n : Nat} {k : Code .impure} {i ix : VarInfo}

theorem JOkTok.update
    {Jp : Impure.JEnv} {Jh : Heap.JEnv} (hj : JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh)
    (hJ : ∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
    : JOkTok S consts G Init J Jp Jh E σ₀ R V (ρp.set x pv) ρh := by
  intro j ji hji
  obtain ⟨hwf, hnd, hpV, ρp', ρh', hag, h⟩ := hj j ji hji
  refine ⟨hwf, hnd, hpV, ρp', ρh', fun y hy => ?_, h⟩
  have hyx : y ≠ x := by grind
  rw [Impure.ValEnv.set_ne _ _ hyx]
  exact hag y hy

theorem JOkTok.mono
    {J J' : RcJCtxTok} {Jp : Impure.JEnv} {Jh : Heap.JEnv}
    (hj : JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh)
    (h : ∀ j ji, J' j = some ji → J j = some ji)
    : JOkTok S consts G Init J' Jp Jh E σ₀ R V ρp ρh := fun j ji hji =>
  hj j ji (h j ji hji)

theorem sim_unreachTok {ty : Expr} : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.unreach ty) :=
  fun _ _ _ _ _ _ _ _ hwp => nomatch hwp

theorem sim_weakenJTok
    {J' : RcJCtxTok} {c : Code .impure} (h : ∀ j ji, J' j = some ji → J j = some ji)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J' Γ X c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := fun hX hb hnd hn hfv hbV hj hr hwp =>
  ih hX hb hnd hn hfv hbV (hj.mono h) hr hwp

theorem sim_rebackTok
    {z p : FVarId} {j n np : Nat} {e ep : Bool} {b : Option (List FVarId)} {ip : VarInfo}
    {c : Code .impure}
    (hf : X.flds z = some (p, j)) (hzp : z ≠ p) (hz : Γ z = some i) (hm : i.mode = .obj n e b)
    (hp : Γ p = some ip) (hpm : ip.mode = .obj np ep none) (hig : ¬ IsIgnoredTy ip.ty)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J
      (Γ.set z (some { i with mode := .obj n false (some [p]) })) X c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hzg := hX.ctx_not_ghost hz
  have hpg := hX.ctx_not_ghost hp
  let i' : VarInfo := { i with mode := .obj n false (some [p]) }
  let Γ' : RcCtx := Γ.set z (some i')
  have hΓ'g : Γ'.withGhosts gs.ids = (Γ.withGhosts gs.ids).set z (some i') :=
    (RcCtx.set_withGhosts hzg (some i')).symm
  have hinvR := hX.inv.rebase hxs
  have hc' : Covers (Γ'.withGhosts gs.ids) xs := ⟨hc.1, fun y hy => by
    rw [hΓ'g] at hy
    by_cases hyz : y = z
    · subst hyz; exact hc.2 y (by simp [hX.ctx_g hz])
    · rw [RcCtx.set_ne _ _ hyz] at hy; exact hc.2 y hy⟩
  have hvh : ∀ y, varHandles (Γ'.withGhosts gs.ids) ρhg y = varHandles (Γ.withGhosts gs.ids) ρhg y := by
    intro y
    rw [hΓ'g]
    by_cases hyz : y = z
    · subst hyz
      simp only [varHandles, RcCtx.set_same, hX.ctx_g hz]
      rcases i with ⟨im, ity, ic⟩
      simp only [i'] at hm ⊢
      subst hm
      cases ρhg y with
      | none => rfl
      | some v => cases v <;> rfl
    · simp only [varHandles, RcCtx.set_ne _ _ hyz]
  have hF' : FrameOk S σ (Footprint σ (frameVals ρhg xs)) (Γ'.withGhosts gs.ids) ρpg ρhg E := by
    refine FrameOk.of_covers hc'
      (by
        have hfh : frameHandles (Γ'.withGhosts gs.ids) ρhg xs
            = frameHandles (Γ.withGhosts gs.ids) ρhg xs :=
          frameHandles_congr fun y _ => hvh y
        rw [hfh]
        exact hinvR.frame.heap_of_covers hc)
      (fun y jy hy => ?_)
      (fun y jy ny ey ps a hy hmy hya q hq => ?_)
      ?_
      (fun y jy a hy hex hya w jw hwy hw hjw => ?_)
    · rw [hΓ'g] at hy
      by_cases hyz : y = z
      · subst hyz
        simp only [RcCtx.set_same, Option.some.injEq] at hy
        subst hy
        obtain ⟨pv, hv, hvf⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hinvR.frame.vars y i (hX.ctx_g hz))
        refine (VarOk_ne (by simp [i'])).2 ⟨pv, hv, ?_⟩
        refine {
          hp := hvf.hp, hh := hvf.hh, rep := hvf.rep, ty := hvf.ty, hty := hvf.hty,
          ign := fun h => absurd (hvf.ign h) (by rw [hm]; simp),
          shape := hvf.shape, fp := hvf.fp,
          mode := ⟨fun h => (by cases h), fun h => (by cases h), fun ps a hps ha => ?_⟩
        }
        cases hps
        right
        obtain ⟨-, -, hptr, himp⟩ := hX.flds y p j hf
        obtain ⟨pb, hpb⟩ := hptr ⟨ip, hp⟩
        obtain ⟨rc, ct, hbc, hcj, -⟩ :=
          himp (.inl ⟨ip, hp, by simp [VarInfo.IsRef, hpm]⟩) pb hpb
        have hhz : ρh y = some (.ptr a) := by rw [← (hX.ag y hzg).2, hvf.hh, ha]
        rw [hhz] at hcj
        have hal := hinvR.frame.allocated (hX.ctx_g hz) (ha ▸ hvf.hh)
        obtain ⟨oa, hoa⟩ := Option.isSome_iff_exists.1 hal
        exact ⟨p, List.mem_singleton_self p, pb, by rw [(hX.ag p hpg).2]; exact hpb,
          .child hbc (List.mem_of_getElem? hcj) (.refl hoa)⟩
      · rw [RcCtx.set_ne _ _ hyz] at hy; exact hinvR.frame.vars y jy hy
    · rw [hΓ'g] at hy
      by_cases hyz : y = z
      · subst hyz
        simp only [RcCtx.set_same, Option.some.injEq] at hy
        subst hy
        simp only [i', Mode.obj.injEq] at hmy
        obtain ⟨-, -, hps⟩ := hmy
        cases hps
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨ip, by rw [hΓ'g, RcCtx.set_ne _ _ (Ne.symm hzp)]; exact hX.ctx_g hp,
          by simp [VarInfo.IsLive, hpm], hig⟩
      · rw [RcCtx.set_ne _ _ hyz] at hy
        obtain ⟨jq, hjq, hql, hqi⟩ := hinvR.frame.wf y jy ny ey ps a hy hmy hya q hq
        by_cases hqz : q = z
        · subst hqz
          rw [hX.ctx_g hz] at hjq; cases hjq
          exact ⟨i', by rw [hΓ'g]; simp, by simp [VarInfo.IsLive, i'], hqi⟩
        · exact ⟨jq, by rw [hΓ'g, RcCtx.set_ne _ _ hqz]; exact hjq, hql, hqi⟩
    · obtain ⟨rk, hrk⟩ := hinvR.frame.ranked
      refine ⟨fun w => if w = p then 0 else rk w + 1, fun y jy ny ey ps a hy hmy hya q hq => ?_⟩
      rw [hΓ'g] at hy
      by_cases hyz : y = z
      · subst hyz
        simp only [RcCtx.set_same, Option.some.injEq] at hy
        subst hy
        simp only [i', Mode.obj.injEq] at hmy
        obtain ⟨-, -, hps⟩ := hmy
        cases hps
        simp only [List.mem_singleton] at hq
        subst hq
        simp [hzp]
      · rw [RcCtx.set_ne _ _ hyz] at hy
        have hyp : y ≠ p := by
          rintro rfl
          rw [hX.ctx_g hp] at hy; cases hy; rw [hpm] at hmy; cases hmy
        have hlt := hrk y jy ny ey ps a hy hmy hya q hq
        by_cases hqp : q = p <;> simp [hyp, hqp] <;> omega
    · rw [hΓ'g] at hy hw
      by_cases hyz : y = z
      · subst hyz
        simp only [RcCtx.set_same, Option.some.injEq] at hy
        subst hy
        rcases hex with ⟨_, _, h⟩ | h <;> simp [i'] at h
      · rw [RcCtx.set_ne _ _ hyz] at hy
        by_cases hwz : w = z
        · subst hwz
          simp only [RcCtx.set_same, Option.some.injEq] at hw
          subst hw
          exact hinvR.frame.noAlias y jy a hy hex hya w i hwy (hX.ctx_g hz) hjw
        · rw [RcCtx.set_ne _ _ hwz] at hw
          exact hinvR.frame.noAlias y jy a hy hex hya w jw hwy hw hjw
  refine ih
    ⟨gs, ρpg, ρhg,
      hX.liftSame hc hxs ⟨hF', hinvR.foot, hinvR.glob, hinvR.pres⟩
        (fun y hy => by
          by_cases hyz : y = z
          · subst hyz; simp [hz]
          · rwa [RcCtx.set_ne _ _ hyz] at hy)
        (fun y jy ny ey ps hy hmy q hq => by
          by_cases hyz : y = z
          · subst hyz
            simp only [RcCtx.set_same, Option.some.injEq] at hy
            subst hy
            simp only [Mode.obj.injEq] at hmy
            obtain ⟨-, -, hps⟩ := hmy
            cases hps
            simp only [List.mem_singleton] at hq
            subst hq
            exact hX.domV _ (by simp [hp])
          · rw [RcCtx.set_ne _ _ hyz] at hy
            exact hX.backV y jy ny ey ps hy hmy q hq)
        (fun q jq hq hr => by
          by_cases hqz : q = z
          · subst hqz; exact ⟨i, hz, .inl (by simp [VarInfo.IsRef, hm])⟩
          · rw [RcCtx.set_ne _ _ hqz] at hq; exact ⟨jq, hq, .inl hr⟩)
        (FieldsKept.refl _ _ _)⟩
    hb hnd hn hfv hbV hj hr hwp

theorem sim_incTok
    {check persistent : Bool} {h} {m : Mode}
    (hx : Γ x = some i)
    (hm : match i.mode with
      | .obj n' _ b => m = .obj (n' + n) false b
      | .persistent => m = .persistent
      | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
      | .token => False)
    (hpers : persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
    (hchk : check = false → i.IsPtr) (hobj : i.IsObj)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J (Γ.set x (some { i with mode := m })) X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.inc x n check persistent k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hxV := hX.domV x (by simp [hx])
  have hxg := hX.ctx_not_ghost hx
  rw [← (hX.val_g hxV).2]
  refine inc_step (hX.ctx_g hx) hm hpers hchk hobj (hX.inv.rebase hxs) fun σ' hinv' hkept => ?_
  rw [RcCtx.set_withGhosts hxg] at hinv' hkept
  have hmx : ∀ n' e ps, m = .obj n' e (some ps) → ∃ n₀ e₀, i.mode = .obj n₀ e₀ (some ps) := by grind
  have href : i.IsRef ∨ i.mode = .nonref := by grind [VarInfo.IsRef]
  refine ih
    ⟨
      gs,
      ρpg,
      ρhg,
      hX.liftSame hc hxs hinv'
        (fun y hy => ?_)
        (fun y j n' e ps hy hmj p hp => ?_)
        (fun q i' hq hr => ?_)
        hkept
    ⟩
    hb hnd hn
    (fun z hz => hfv z (.inr hz))
    hbV hj hr hwp
  · by_cases hyx : y = x
    · subst hyx; simp [hx]
    · rwa [RcCtx.set_ne _ _ hyx] at hy
  · by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      obtain ⟨n₀, e₀, hm₀⟩ := hmx n' e ps hmj
      exact hX.backV y i n₀ e₀ ps hx hm₀ p hp
    · rw [RcCtx.set_ne _ _ hyx] at hy; exact hX.backV y j n' e ps hy hmj p hp
  · grind [RcCtx.set_ne]

/--
A step of the context that weakens it to a well-formed one, with a heap step that keeps the
object fields.
-/
theorem SimInvTokG.liftWeak
    {σ σ' : Heap.State} {gs : Ghosts} {Γ' : RcCtx} {ρpg : Impure.ValEnv} {ρhg : Heap.ValEnv}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ x, ((Γ.withGhosts gs.ids) x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ'.withGhosts gs.ids) ρpg ρhg)
    (hW : Weak Γ Γ') (hwf : Γ'.WF) (hkept : FieldsKept (Γ'.withGhosts gs.ids) ρhg σ σ')
    : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ' Γ' X ρp ρh :=
  hX.liftSame hc hxs hinv'
    (fun y hy => hW.isSome hy)
    (fun y j n e ps hy hm p hp => by
      obtain ⟨jp, hjp, -⟩ := hwf y j n e ps hy hm p hp
      exact hX.domV p (hW.isSome (by simp [hjp])))
    (fun q i' hq hr => by
      obtain ⟨i, hi, hle⟩ := hW q i' hq
      exact ⟨i, hi, hle.isRef_or_nonref hr⟩)
    hkept

theorem sim_decTok
    {Γ₁ Γ₂ : RcCtx} {check persistent : Bool} {objs? : Option Nat} {h}
    (hx : Γ x = some i)
    (hm : match i.mode with
      | .token => n = 1 ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ.set x none
      | .nonref => i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN x n = some Γ₁)
    (hd : Γ₁.DropsTo Γ₂) (hwf : Γ₂.WF)
    (hpers : persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
    (hchk : check = false → i.IsPtr ∨ X.ptrs x = true) (hobj : i.mode ≠ .token → i.IsObj)
    (ho : ∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ₂ X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.dec x n check persistent objs? k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hxV := hX.domV x (by simp [hx])
  have hxg := hX.ctx_not_ghost hx
  have hm' : match i.mode with
      | .token =>
        n = 1 ∧ check = true ∧ objs? = none
          ∧ Γ₁.withGhosts gs.ids = (Γ.withGhosts gs.ids).set x none
      | .nonref =>
        i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁.withGhosts gs.ids = Γ.withGhosts gs.ids
      | _ => (Γ.withGhosts gs.ids).consumeN x n = some (Γ₁.withGhosts gs.ids) := by
    revert hm
    rcases i with ⟨mi, ty, c⟩
    cases mi <;> simp only <;> intro hm
    · obtain ⟨h1, h2, h3, rfl⟩ := hm; exact ⟨h1, h2, h3, rfl⟩
    · rw [RcCtx.consumeN_withGhosts hxg, hm]; rfl
    · rw [RcCtx.consumeN_withGhosts hxg, hm]; rfl
    · obtain ⟨h1, h2, h3, rfl⟩ := hm; exact ⟨h1, h2, h3, (RcCtx.set_withGhosts hxg none).symm⟩
  have hW₁ : Weak Γ Γ₁ := by
    revert hm
    rcases i with ⟨mi, ty, c⟩
    cases mi <;> simp only <;> intro hm
    · rw [hm.2.2.2]; exact Weak.refl Γ
    · exact consumeN_weak hm
    · exact consumeN_weak hm
    · rw [hm.2.2.2]; exact Weak.set_none Γ x
  rw [← (hX.val_g hxV).2]
  refine dec_step (Γ₁ := Γ₁.withGhosts gs.ids) (hX.ctx_g hx) hm' hd.withGhosts hwf.withGhosts hpers
    (fun hc => (hchk hc).imp id fun hp =>
      let ⟨a, ha⟩ := hX.ptrs x hp; ⟨a, by rw [(hX.val_g hxV).2]; exact ha⟩)
    hobj ho (hX.inv.rebase hxs) fun σ' hinv' hkept => ?_
  exact ih ⟨gs, ρpg, ρhg, hX.liftWeak hc hxs hinv' (hW₁.trans hd.weak) hwf hkept⟩ hb hnd hn
    (fun z hz => hfv z (.inr hz))
    hbV hj hr hwp

theorem Impure.Val.getObj?_of_setUSize?
    {pv' yv : Impure.Val} {i k : Nat} (h : pv.setUSize? i yv = some pv')
    : pv'.getObj? k = pv.getObj? k := by
  unfold Impure.Val.setUSize? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem Impure.Val.getObj?_of_setScalar?
    {pv' yv : Impure.Val} {off k : Nat} {t : ScalarTy} (h : pv.setScalar? n off t yv = some pv')
    : pv'.getObj? k = pv.getObj? k := by
  unfold Impure.Val.setScalar? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- The invariant after an update of the exclusive `x` that keeps the object fields of its value. -/
theorem SimInvTokG.update
    {σ σ' : Heap.State} {gs : Ghosts} {ρpg : Impure.ValEnv} {ρhg : Heap.ValEnv}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    {xs : List FVarId}
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ x, ((Γ.withGhosts gs.ids) x).isSome ↔ x ∈ xs)
    (hx : Γ x = some ix)
    {xv xv' : Impure.Val}
    (hpx : ρp x = some xv) (hxv : ∀ b, xv ≠ .bool b) (hobjs : ∀ k, xv'.getObj? k = xv.getObj? k)
    (hinv'
      : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ.withGhosts gs.ids) (ρpg.set x xv') ρhg)
    (hkept : FieldsKept (Γ.withGhosts gs.ids) ρhg σ σ')
    : SimInvTokG S consts G Init σ₀ R E V gs (ρpg.set x xv') ρhg σ' Γ (X.setFld x none)
      (ρp.set x xv') ρh := by
  have hxg := hX.ctx_not_ghost hx
  have hng : ∀ y i, Γ y = some i → y ∉ gs.ids := fun y i hy => hX.ctx_not_ghost hy
  have htx : ∀ t, (X.toks t).isSome → t ≠ x := fun t ht h => by
    subst h; rw [(hX.tokV t ht).2] at hx; cases hx
  have hbx : ∀ y b, FlagVal ρp ρh y b → y ≠ x := fun y b hf h => by
    subst h; exact hxv b (Option.some.inj (hpx.symm.trans hf.1))
  refine hX.lift hc hxs hinv'
    (fun y hy => ?_)
    (fun g hg => ?_)
    hX.domV hX.backV rfl
    (fun t ht => (hX.tokV t ht).2)
    (fun t ti hti => ?_)
    (fun t ti f hti hf => ?_)
    (fun y q k hf => ?_)
    (fun y b hyb => ?_)
    hX.ptrs
  · by_cases hyx : y = x
    · subst hyx; simp [(hX.ag y hy).2]
    · rw [Impure.ValEnv.set_ne _ _ hyx, Impure.ValEnv.set_ne _ _ hyx]; exact hX.ag y hy
  · have hgx : g ≠ x := fun h => hxg (h ▸ hg)
    exact ⟨Impure.ValEnv.set_ne _ _ hgx, rfl⟩
  · exact ⟨Impure.ValEnv.set_ne _ _ (htx t (by simp [hti])), rfl⟩
  · obtain ⟨b, hfb⟩ := (hX.toks t ti hti).flagVal hf
    exact ⟨Impure.ValEnv.set_ne _ _ (hbx f b hfb), rfl⟩
  · have hyx : y ≠ x := by rintro rfl; simp [TokCtx.setFld] at hf
    have hf' : X.flds y = some (q, k) := by simpa [TokCtx.setFld, hyx] using hf
    refine hX.carry hc hxs hinv' (hX.flds y q k hf') ⟨Impure.ValEnv.set_ne _ _ hyx, rfl⟩ ?_ ?_ rfl
      (fun i' hq => ⟨i', hq⟩)
      (fun i' hq hr => ⟨i', hq, .inl hr⟩)
      id
      fun i' b rc c hq hr hqb hbc =>
        FieldsKept.of_withGhosts hkept hng (fun y hy => (hX.ag y hy).2) hq hr hqb hbc
    · intro hq
      by_cases hqx : q = x
      · subst hqx; simp
      · rw [Impure.ValEnv.set_ne _ _ hqx]; exact hq
    · by_cases hqx : q = x
      · subst hqx; simp [hpx, hobjs]
      · rw [Impure.ValEnv.set_ne _ _ hqx]
  · have hf := hX.bools y b hyb
    exact ⟨by rw [Impure.ValEnv.set_ne _ _ (hbx y b hf)]; exact hf.1, hf.2⟩

/--
Transfers the binder freshness, nodup, nullary, and scope hypotheses from a `cases` alternative
list to a single selected alternative body `k`.
-/
theorem alt_simGoalTok_hyps
    {S : Sigs} {consts Init : Name → Prop} {V : List FVarId} {ρp : Impure.ValEnv}
    {alts : List (Alt .impure)}
    (hb : ∀ z ∈ Alts.binders alts, ρp z = none) (hnd : (Alts.binders alts).Nodup)
    (hn : Alts.NullaryIn (NullaryOk S consts Init) alts)
    (hfv : ∀ z, Alts.fv alts z → z ∈ V) (hbV : ∀ z ∈ Alts.binders alts, z ∈ V)
    (k : Code .impure)
    (hk : (∃ info h, Alt.ctorAlt info k h ∈ alts) ∨ Alt.default k ∈ alts)
    : (∀ z ∈ Code.binders k, ρp z = none) ∧ (Code.binders k).Nodup
      ∧ Code.NullaryIn (NullaryOk S consts Init) k ∧ (∀ z, Code.fv k z → z ∈ V)
      ∧ (∀ z ∈ Code.binders k, z ∈ V) := by
  obtain ⟨h1, h2⟩ := Alts.binders_of_mem (S := S) (consts := consts) (Init := Init) hk
  exact ⟨
    fun z hz => hb z (h1.subset hz),
    hnd.sublist h1,
    h2 hn,
    fun z hz => hfv z (Alts.fv_of_mem hk z hz),
    fun z hz => hbV z (h1.subset hz)
  ⟩

/--
Shared continuation for in-place constructor updates (`uset` / `sset`) on an exclusive variable `x`:
updates the `SimInvTokG` invariant and discharges the continuation `ih`.
-/
private theorem SimInvTokG.update_cont
    {σ₀ σ σ' : Heap.State} {R : List Heap.Val} {E : List Addr} {gs : Ghosts}
    {ρp ρpg : Impure.ValEnv} {ρh ρhg : Heap.ValEnv} {Jp : Impure.JEnv} {Jh : Heap.JEnv}
    {tr : Impure.Trace} {Qp : Impure.Post} {Qh : Heap.Post} {xs : List FVarId} {xv' : Impure.Val}
    (hX : SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh)
    (hc : Covers (Γ.withGhosts gs.ids) xs) (hxs : ∀ z, ((Γ.withGhosts gs.ids) z).isSome ↔ z ∈ xs)
    (hx : Γ x = some ix) (hJ : ∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
    (hb : ∀ z ∈ Code.binders k, ρp z = none) (hnd : (Code.binders k).Nodup)
    (hn : Code.NullaryIn (NullaryOk S consts Init) k)
    (hfv : ∀ z, Code.fv k z → z ∈ V) (hbV : ∀ z ∈ Code.binders k, z ∈ V)
    (hj : JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh)
    (hr : RetOk S consts G Init retTy rl? Qp Qh E σ₀ R)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ (X.setFld x none) k)
    (hupd : ∃ xv, ρpg x = some xv ∧ (∀ b, xv ≠ .bool b) ∧ ∀ k, xv'.getObj? k = xv.getObj? k)
    (hk : Impure.Code.Wp S Δp Jp (ρp.set x xv') tr Qp k)
    (hinv'
      : SimInv S consts G Init σ (frameVals ρhg xs) E σ' (Γ.withGhosts gs.ids) (ρpg.set x xv') ρhg)
    (hkept : FieldsKept (Γ.withGhosts gs.ids) ρhg σ σ')
    : Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh ρh tr Qh k σ' := by
  obtain ⟨xv, hpx, hxv, hobjs⟩ := hupd
  rw [(hX.val_g (hX.domV x (by simp [hx]))).1] at hpx
  refine ih ⟨gs, _, ρhg, hX.update hc hxs hx hpx hxv hobjs hinv' hkept⟩
    (fun z hz => by
      have hzx : z ≠ x := by rintro rfl; rw [hb z hz] at hpx; cases hpx
      rw [Impure.ValEnv.set_ne _ _ hzx]; exact hb z hz)
    hnd hn hfv hbV (hj.update hJ) hr hk

theorem sim_usetTok
    {i : Nat} {y : FVarId} {h} {iy : VarInfo}
    (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none) (hy : Γ y = some iy) (hly : iy.IsLive)
    (hty : ScalarTy.ofExpr? iy.ty = some .usize)
    (hJ : ∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ (X.setFld x none) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.uset x i y k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh ⟨gs, ρpg, ρhg, hX⟩ hb hnd hn hfv hbV hj hr hwp
  simp only [impureWp_unfold, heapWp_unfold, Code.binders] at hwp hb hnd hbV ⊢
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hgx := hX.val_g (hX.domV x (by simp [hx]))
  have hgy := hX.val_g (hX.domV y (by simp [hy]))
  rw [← hgx.1, ← hgy.1] at hwp; rw [← hgx.2, ← hgy.2]
  exact uset_step (hX.ctx_g hx) hm (hX.ctx_g hy) hly hty (hX.inv.rebase hxs) hwp
    fun _ _ => hX.update_cont hc hxs hx hJ hb hnd hn.2 (fun z hz => hfv z (.inr (.inr hz))) hbV hj hr ih

theorem sim_ssetTok
    {off : Nat} {y : FVarId} {ty : Expr} {h} {iy : VarInfo}
    (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none) (hy : Γ y = some iy) (hly : iy.IsLive)
    (hyt : iy.ty = ty) (hty : ¬ IsObjTy ty)
    (hJ : ∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
    (ih : SimGoalTok S consts G Init Δp retTy rl? V J Γ (X.setFld x none) k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.sset x n off y ty k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh ⟨gs, ρpg, ρhg, hX⟩ hb hnd hn hfv hbV hj hr hwp
  simp only [impureWp_unfold, heapWp_unfold, Code.binders] at hwp hb hnd hbV ⊢
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hgx := hX.val_g (hX.domV x (by simp [hx]))
  have hgy := hX.val_g (hX.domV y (by simp [hy]))
  rw [← hgx.1, ← hgy.1] at hwp; rw [← hgx.2, ← hgy.2]
  exact sset_step (hX.ctx_g hx) hm (hX.ctx_g hy) hly hyt hty (hX.inv.rebase hxs) hwp
    fun _ _ => hX.update_cont hc hxs hx hJ hb hnd hn.2 (fun z hz => hfv z (.inr (.inr hz))) hbV hj hr ih

theorem sim_casesTok
    {c : Cases .impure} (hx : Γ c.discr = some i)
    (hl : i.IsLive) (hig : ¬ IsIgnoredTy i.ty)
    (hwf : ∀ info k h,
      Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info → (Γ.refine c.discr info).WF)
    (ihc : ∀ info k h,
      Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info
        → SimGoalTok S consts G Init Δp retTy rl? V J (Γ.refine c.discr info) X k)
    (ihd : ∀ k, Alt.default k ∈ c.alts.toList → SimGoalTok S consts G Init Δp retTy rl? V J Γ X k)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.cases c) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
  change Γ discr = some i at hx
  simp only [Code.binders] at hb hnd hbV
  replace hn := hn.2
  let .cases (k := k) hpd hscr hsh hsel hw := hwp
  have hdV := hX.domV discr (by simp [hx])
  have hdg := hX.ctx_not_ghost hx
  obtain ⟨pv, hv, hf⟩ := hX.inv.frame.facts (hX.ctx_g hx) hl
  have hpv : ρp discr = some pv := by rw [← (hX.val_g hdV).1]; exact hf.hp
  have hhv : ρh discr = some hv := by rw [← (hX.val_g hdV).2]; exact hf.hh
  cases hpv.symm.trans hpd
  refine .cases hhv (hf.rep.tag hscr) hsel ?_
  have hsub := alt_simGoalTok_hyps hb hnd hn (fun z hz => hfv z (.inr hz)) hbV
  rcases hsh.select hsel with ⟨info, h, hm, -, hsh⟩ | hm
  · have hne := hf.not_excludes hsh
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inl ⟨info, h, hm⟩)
    obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
    have hinvR := hX.inv.rebase hxs
    have hF :=
      hinvR.frame.refine (hX.ctx_g hx) hl hig hf.hp hsh hscr
        (by rw [RcCtx.refine_withGhosts hdg]; exact (hwf info k h hm hne).withGhosts)
    rw [RcCtx.refine_withGhosts hdg] at hF
    have hX' :=
      hX.liftSame hc hxs ⟨hF, hinvR.foot, hinvR.glob, hinvR.pres⟩
        (fun y hy => by
          rcases RcCtx.refine_cases Γ discr info y with h' | ⟨rfl, -⟩
          · rwa [h'] at hy
          · simp [hx])
        (fun y j n e ps hy hm' p hp => by
          rcases RcCtx.refine_cases Γ discr info y with h' | ⟨rfl, i', hi', h'⟩
          · rw [h'] at hy; exact hX.backV y j n e ps hy hm' p hp
          · rw [h'] at hy
            cases hy
            simp only at hm'
            split at hm'
            · exact hX.backV _ i' n e ps hi' hm' p hp
            · cases hm')
        (fun q i' hq hr => by
          rcases RcCtx.refine_cases Γ discr info q with h' | ⟨rfl, i₀, hi₀, h'⟩
          · rw [h'] at hq; exact ⟨i', hq, .inl hr⟩
          · rw [h'] at hq
            cases hq
            refine ⟨i₀, hi₀, .inl ?_⟩
            by_cases hb : info.isRef = true
            · simpa [VarInfo.IsRef, hb] using hr
            · simp [VarInfo.IsRef, hb] at hr)
        (FieldsKept.refl _ _ _)
    exact ihc info k h hm hne ⟨gs, ρpg, ρhg, hX'⟩ h1 h2 h3 h4 h5 hj hr hw
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub k (.inr hm)
    exact ihd k hm ⟨gs, ρpg, ρhg, hX⟩ h1 h2 h3 h4 h5 hj hr hw

end

end Lean.Compiler.LCNF.Sem
