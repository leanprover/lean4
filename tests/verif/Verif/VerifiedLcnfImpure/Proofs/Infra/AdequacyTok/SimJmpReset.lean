module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimReuse
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The simulation of a jump to a join point with a token parameter, passing a token or nothing together
with its flag.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- The object of a token, seen as the object of another token variable. -/
theorem PtrTokOk.rename
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γg Γg' : RcCtx} {gs gs' : Ghosts}
    {ρp ρp' ρpg ρpg' : Impure.ValEnv} {ρhg ρhg' : Heap.ValEnv} {x t : FVarId} {ti ti' : TokInfo}
    {a : Addr} (h : PtrTokOk σ₀ R E σ Γg gs ρp ρpg ρhg x ti a) (hpt : ρp' t = ρp x)
    (hty : ∀ pv, ρp x = some pv → pv.HasTy ti'.ty) (hpr : ti'.ty.isPossibleRef = true)
    (hgar : ∀ k ∈ ti.garbage, k ∈ ti'.garbage)
    (hnl' : (∀ r, HeldBy Γg ρhg E r → ¬ σ.Reaches (.ptr r) a)
      → ∀ r, HeldBy Γg' ρhg' E r → ¬ σ.Reaches (.ptr r) a)
    (hvar : ∀ y j,
      Γg' y = some j → ρhg' y = some (.ptr a) → ∃ y' j', Γg y' = some j' ∧ ρhg y' = some (.ptr a))
    (hgh : ∀ g k,
      (g, x, k) ∈ gs → k ∉ ti'.garbage → ∃ g', (g', t, k) ∈ gs' ∧ ρpg' g' = ρpg g ∧ ρhg' g' = ρhg g)
    : PtrTokOk σ₀ R E σ Γg' gs' ρp' ρpg' ρhg' t ti' a := by
  obtain ⟨c, pc, hpv, hne, -, -, hb, htag, hlen, hus, hsc, hfa, hnl, hnv, hgh₀⟩ := h
  refine ⟨
    c,
    pc,
    by rw [hpt]; exact hpv,
    hne,
    hty _ hpv,
    hpr,
    hb,
    htag,
    hlen,
    hus,
    hsc,
    hfa,
    hnl' hnl,
    fun y j hy hya => ?_,
    fun k hk hkg => ?_
  ⟩
  · grind
  · grind

/-- The ghosts of the token `x` become ghosts of the token `t`. -/
def Ghosts.relabel (x t : FVarId) (gs : Ghosts) : Ghosts :=
  gs.map fun e => if e.2.1 = x then (e.1, t, e.2.2) else e

theorem Ghosts.relabel_ids (x t : FVarId) (gs : Ghosts) : (Ghosts.relabel x t gs).ids = gs.ids := by
  simp only [Ghosts.relabel, Ghosts.ids, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp]
  split <;> rfl

theorem Ghosts.mem_relabel {x t : FVarId} {gs : Ghosts} {e : FVarId × FVarId × Nat}
    : e ∈ Ghosts.relabel x t gs ↔ ∃ e' ∈ gs, e = if e'.2.1 = x then (e'.1, t, e'.2.2) else e' := by
  simp only [Ghosts.relabel, List.mem_map]
  exact ⟨fun ⟨e', h, he⟩ => ⟨e', h, he.symm⟩, fun ⟨e', h, he⟩ => ⟨e', h, he.symm⟩⟩

theorem List.nodup_map_of_eq_on
    {α β γ : Type} {f : α → β} {g : α → γ} {l : List α}
    (h : (l.map g).Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → g a = g b)
    : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    refine ⟨
      fun ⟨b, hb, hfb⟩ => h.1 ⟨b, hb, hinj b (by simp [hb]) a (by simp) hfb⟩,
      ih h.2 fun a' ha' b hb => hinj a' (by simp [ha']) b (by simp [hb])
    ⟩

theorem Ghosts.relabel_nodup₂
    {x t : FVarId} {gs : Ghosts} (h : (gs.map (·.2)).Nodup) (ht : ∀ e ∈ gs, e.2.1 ≠ t)
    : ((Ghosts.relabel x t gs).map (·.2)).Nodup := by
  simp only [Ghosts.relabel, List.map_map]
  refine List.nodup_map_of_eq_on h fun e he e' he' hf => ?_
  simp only [Function.comp] at hf ⊢
  by_cases h1 : e.2.1 = x <;> by_cases h2 : e'.2.1 = x <;> simp only [h1, h2, ↓ reduceIte] at hf
  · grind
  · exact absurd (congrArg Prod.fst hf).symm (ht e' he')
  · exact absurd (congrArg Prod.fst hf) (ht e he)
  · exact hf

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok}

theorem sim_jmpResetTok
    {Γ : RcCtx} {X : TokCtx} {j : FVarId} {ji : JInfoTok} {Gr : List Nat} {tp fp : Param .impure}
    {a : Arg .impure} {c : FVarId} {b : Bool} {ic : VarInfo}
    (hji : J j = some ji) (hkind : ji.kind = .reset Gr) (hps : ji.params.toList = [tp, fp])
    (_hc : Γ c = some ic) (hcb : X.bools c = some b)
    (hA : ∀ x,
      a = .fvar x
        → ∃ ti,
          X.toks x = some ti ∧ ti.flag = none ∧ b = false ∧ (∀ k ∈ ti.garbage, k ∈ Gr)
            ∧ (X.setTok x none).JumpsTo ji
            ∧ ∀ y k, ji.flds y = some (tp.fvarId, k) → X.flds y = some (x, k))
    (hB : a = .erased → b = true ∧ X.JumpsTo ji) (hd : Γ.DropsTo ji.ctx)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.jmp j #[a, .fvar c]) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs₀, ρpg₀, ρhg₀, hX₀⟩ := hX
  obtain ⟨hwfji, -, hpV, ρp', ρh', hag, hJX⟩ := hj j ji hji
  obtain ⟨hwfc, hpfresh, -, hko, htokw, hfldw, hfldp⟩ := hwfji
  have hko' := hko
  simp only [JInfoTok.KindOk, hkind] at hko'
  obtain ⟨t', f', hps', htf, -, -, htpr, hfty⟩ := hko'
  rw [hps] at hps'
  simp only [List.cons.injEq, and_true] at hps'
  obtain ⟨rfl, rfl⟩ := hps'
  have htfr := hpfresh tp (by rw [hps]; simp)
  have hffr := hpfresh fp (by rw [hps]; simp)
  have htV := hpV tp (by rw [hps]; simp)
  have hfV := hpV fp (by rw [hps]; simp)
  obtain ⟨hpc, hhc⟩ := hX₀.bools c b hcb
  have hWj : Weak Γ ji.ctx := hd.weak
  -- the argument
  obtain ⟨x, oti, pva, hva, hpa, hha, hjx, hXd, hcase⟩
      : ∃ (x : FVarId) (oti : Option TokInfo) (pva : Impure.Val) (hva : Heap.Val),
        ρp.evalArg a = some pva ∧ ρh.evalArg a = some hva ∧ ji.toks x = none
          ∧ X.DropsTo (TokCtx.mk
            (fun y => if y = x then oti else ji.toks y)
            (fun y =>
              match ji.flds y with
              | some (q, k) =>
                if q = tp.fvarId then
                  (if oti.isSome then some (x, k) else none)
                else
                  some (q, k)
              | none => none)
            (fun _ => none)
            (fun _ => false))
          ∧ ((∃ ti,
              oti = some { ti with garbage := Gr } ∧ X.toks x = some ti ∧ ti.flag = none ∧ b = false
                ∧ ρp x = some pva ∧ ρh x = some hva)
            ∨ (oti = none ∧ x = tp.fvarId ∧ b = true ∧ pva = .erased ∧ hva = .erased)) := by
    cases a with
    | fvar x =>
      obtain ⟨ti, hti, hfl, hbf, hG, hJT, hft⟩ := hA x rfl
      have hpx := (hX₀.toks x ti hti).valSome
      obtain ⟨pva, hpva⟩ := Option.isSome_iff_exists.1 hpx
      obtain ⟨a₀, hxa, -⟩ := hX₀.ptrTok hti hfl
      have hjx : ji.toks x = none := by
        cases h : ji.toks x with
        | none => rfl
        | some ti' => obtain ⟨_, h', -⟩ := hJT.1 x ti' h; simp [TokCtx.setTok] at h'
      refine ⟨
        x,
        some { ti with garbage := Gr },
        pva,
        _,
        hpva,
        hxa,
        hjx,
        ⟨fun t ti' ht => ?_, fun y f hf => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩,
        .inl ⟨ti, rfl, hti, hfl, hbf, hpva, hxa⟩
      ⟩
      · by_cases htx : t = x
        · subst htx
          simp only [↓ reduceIte, Option.some.injEq] at ht
          subst ht
          exact ⟨ti, hti, rfl, rfl, hG⟩
        · simp only [htx, ↓ reduceIte] at ht
          obtain ⟨ti₀, h₀, hle⟩ := hJT.1 t ti' ht
          exact ⟨ti₀, by simpa [TokCtx.setTok, htx] using h₀, hle⟩
      · obtain ⟨q, k⟩ := f
        simp only at hf
        cases hjf : ji.flds y with
        | none => rw [hjf] at hf; cases hf
        | some qk =>
          obtain ⟨q', k'⟩ := qk
          rw [hjf] at hf
          simp only at hf
          by_cases hq : q' = tp.fvarId
          · simp only [hq, ↓ reduceIte, Option.isSome_some, Option.some.injEq, Prod.mk.injEq] at hf
            rw [← hf.1, ← hf.2]
            exact hft y k' (by rw [hjf, hq])
          · simp only [hq, ↓ reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
            rw [← hf.1, ← hf.2]
            exact hJT.2 y q' k' hjf fun hm => by
              obtain ⟨G', t₀, f₀, hk, hps₀, rfl⟩ := hfldp y q' k' hjf hm
              rw [hps] at hps₀
              simp at hps₀
              exact hq (congrArg Param.fvarId hps₀.1.symm)
    | erased =>
      obtain ⟨hbt, hJT⟩ := hB rfl
      refine ⟨
        tp.fvarId,
        none,
        .erased,
        .erased,
        rfl,
        rfl,
        htfr.2,
        ⟨fun t ti' ht => ?_, fun y f hf => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩,
        .inr ⟨rfl, rfl, hbt, rfl, rfl⟩
      ⟩
      · by_cases htx : t = tp.fvarId
        · simp [htx] at ht
        · simp only [htx, ↓ reduceIte] at ht; exact hJT.1 t ti' ht
      · obtain ⟨q, k⟩ := f
        simp only at hf
        cases hjf : ji.flds y with
        | none => rw [hjf] at hf; cases hf
        | some qk =>
          obtain ⟨q', k'⟩ := qk
          rw [hjf] at hf
          simp only at hf
          by_cases hq : q' = tp.fvarId
          · simp [hq] at hf
          · simp only [hq, ↓ reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
            rw [← hf.1, ← hf.2]
            exact hJT.2 y q' k' hjf fun hm => by
              obtain ⟨G', t₀, f₀, hk, hps₀, rfl⟩ := hfldp y q' k' hjf hm
              rw [hps] at hps₀
              simp at hps₀
              exact hq (congrArg Param.fvarId hps₀.1.symm)
    | type _ h => nomatch h
  have hsize : ji.params.size = 2 := by rw [← Array.length_toList, hps]; rfl
  have hec : ρp.evalArg (.fvar c) = some (Impure.Val.bool b) := hpc
  have hech : ρh.evalArg (.fvar c) = some (Heap.Val.bool b) := hhc
  simp only [impureWp_unfold, Impure.ValEnv.evalArgs, List.mapM_cons, List.mapM_nil, hpa, hec,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    at hwp
  simp only [heapWp_unfold, Heap.ValEnv.evalArgs, List.mapM_cons, List.mapM_nil, hha, hech,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine hJX tr [pva, Impure.Val.bool b] [hva, Heap.Val.bool b] σ (by simp [hsize]) (by simp [hsize])
    hwp fun htys => ?_
  rw [hps] at htys
  obtain ⟨htyt, htyf, -⟩ := htys
  have hbody : ji.bodyCtx = ji.ctx.bind fp.fvarId fp.type .nonref := by
    simp only [JInfoTok.bodyCtx, hkind, hps]
  have hbodyTok
      : ji.bodyTokCtx
        = TokCtx.mk
          (fun y => if y = tp.fvarId then some ⟨tp.type, some fp.fvarId, Gr⟩ else ji.toks y)
          ji.flds
          (fun _ => none)
          (fun _ => false) := by
    simp only [JInfoTok.bodyTokCtx, hkind, hps]
  have hρp
      : ρp'.bindAll ji.params.toList [pva, Impure.Val.bool b]
        = (ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b) := by
    rw [hps]; rfl
  have hρh
      : ρh'.bindAll ji.params.toList [hva, Heap.Val.bool b]
        = (ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b) := by
    rw [hps]; rfl
  rw [hbody, hbodyTok, hρp, hρh]
  have hY := hX₀.weaken hWj hwfc hXd
  generalize Ghosts.keep _ gs₀ = gs at hY
  generalize ghostEnv gs.ids ρpg₀ ρp = ρpg at hY
  generalize ghostEnv gs.ids ρhg₀ ρh = ρhg at hY
  have hgf : fp.fvarId ∉ gs.ids := hY.not_ghost hfV
  have hgt : tp.fvarId ∉ gs.ids := hY.not_ghost htV
  have hjtp : ∀ y, ((ji.ctx y).isSome ∨ (ji.toks y).isSome) → y ≠ tp.fvarId ∧ y ≠ fp.fvarId := by
    intro y hy
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> rcases hy with hy | hy
    · rw [htfr.1] at hy; cases hy
    · rw [htfr.2] at hy; cases hy
    · rw [hffr.1] at hy; cases hy
    · rw [hffr.2] at hy; cases hy
  have hpB
      : ∀ y,
        ((ji.ctx y).isSome ∨ (ji.toks y).isSome)
          → ((ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b)) y = ρp y
            ∧ ((ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b)) y = ρh y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hjtp y hy
    obtain ⟨-, e1, e2⟩ := hag y hy
    simp only [Impure.ValEnv.set_ne _ _ h1, Impure.ValEnv.set_ne _ _ h2, Heap.ValEnv.set_ne _ _ h1,
      Heap.ValEnv.set_ne _ _ h2]
    exact ⟨e1.symm, e2.symm⟩
  have hpBt : ((ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b)) tp.fvarId = some pva := by
    simp [Impure.ValEnv.set_ne _ _ htf]
  have hhBt : ((ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b)) tp.fvarId = some hva := by
    simp [Heap.ValEnv.set_ne _ _ htf]
  have hpBf
      : ((ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b)) fp.fvarId
        = some (Impure.Val.bool b) := by
    simp []
  have hhBf
      : ((ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b)) fp.fvarId
        = some (Heap.Val.bool b) := by
    simp []
  -- the frame
  have hF₁ :=
    hY.inv.frame.bind_scalar (x := fp.fvarId)
      (by rw [RcCtx.withGhosts_of_not_mem hgf]; exact hffr.1) htyf
      (by first | exact not_isObjTy_of_scalar hfty | simp [IsObjTy, hfty])
  rw [RcCtx.bind_withGhosts hgf] at hF₁
  have hΓb
      : ∀ y, y ≠ fp.fvarId → (ji.ctx.bind fp.fvarId fp.type .nonref) y = ji.ctx y := fun y hy => by
    simp [RcCtx.bind, RcCtx.set_ne _ _ hy]
  have hΓbf
      : (ji.ctx.bind fp.fvarId fp.type .nonref) fp.fvarId = some ⟨.nonref, fp.type, none⟩ := by
    simp [RcCtx.bind]
  let gsb := Ghosts.relabel x tp.fvarId gs
  have hids : gsb.ids = gs.ids := Ghosts.relabel_ids _ _ _
  let ρpgB := ghostEnv gs.ids ρpg ((ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b))
  let ρhgB := ghostEnv gs.ids ρhg ((ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b))
  have hagB
      : ∀ y,
        (((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gs.ids) y).isSome
          → Impure.ValEnv.set ρpg fp.fvarId (Impure.Val.bool b) y = ρpgB y
            ∧ Heap.ValEnv.set ρhg fp.fvarId (Heap.Val.bool b) y = ρhgB y :=
    ghostEnv_agree (Γ := ji.ctx.bind fp.fvarId fp.type .nonref) (gs' := gs.ids)
    (ρpg := Impure.ValEnv.set ρpg fp.fvarId (Impure.Val.bool b)) (ρpg' := ρpg)
    (ρp' := (ρp'.set tp.fvarId pva).set fp.fvarId (Impure.Val.bool b))
    (ρhg := Heap.ValEnv.set ρhg fp.fvarId (Heap.Val.bool b)) (ρhg' := ρhg)
    (ρh' := (ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b))
    (fun y hyg => by
      have hyf : y ≠ fp.fvarId := fun h => hgf (h ▸ hyg)
      exact ⟨Impure.ValEnv.set_ne _ _ hyf, Heap.ValEnv.set_ne _ _ hyf⟩)
    (fun y hy hyg => by
      by_cases hyf : y = fp.fvarId
      · subst hyf; simp [Impure.Val.bool, Heap.Val.bool]
      · rw [hΓb y hyf] at hy
        obtain ⟨e1, e2⟩ := hpB y (.inl hy)
        exact ⟨by rw [Impure.ValEnv.set_ne _ _ hyf, (hY.ag y hyg).1, e1],
          by rw [Heap.ValEnv.set_ne _ _ hyf, (hY.ag y hyg).2, e2]⟩)
  have hF₃ := hF₁.congr_env hagB
  rw [← hids] at hF₃
  have hΓbg
      : ∀ y,
        y ≠ fp.fvarId
          → ((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gsb.ids) y
            = (ji.ctx.withGhosts gs.ids) y := fun y hy => by
    rw [hids]
    by_cases hyg : y ∈ gs.ids
    · rw [RcCtx.withGhosts_of_mem hyg, RcCtx.withGhosts_of_mem hyg]
    · rw [RcCtx.withGhosts_of_not_mem hyg, RcCtx.withGhosts_of_not_mem hyg, hΓb y hy]
  have hρhgB
      : ∀ y,
        y ≠ fp.fvarId → (((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gs.ids) y).isSome
          → ρhgB y = ρhg y := fun y hy h => by
    rw [← (hagB y h).2, Heap.ValEnv.set_ne _ _ hy]
  have hfpg
      : ((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gsb.ids) fp.fvarId
        = some ⟨.nonref, fp.type, none⟩ := by
    rw [hids, RcCtx.withGhosts_of_not_mem hgf, hΓbf]
  have hheldB
      : ∀ r,
        HeldBy ((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gsb.ids) ρhgB E r
          → HeldBy (ji.ctx.withGhosts gs.ids) ρhg E r := fun r =>
    HeldBy.of_handles fun y => by
      by_cases hyf : y = fp.fvarId
      · subst hyf; left; simp [varHandles, hfpg]
      · cases hy : ((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gsb.ids) y with
        | none => exact .inl (varHandles_of_none hy)
        | some iy =>
          refine .inr ⟨y, ?_⟩
          have hy' : (((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gs.ids) y).isSome := by
            rw [← hids, hy]; rfl
          unfold varHandles
          rw [hρhgB y hyf hy', hy, ← hΓbg y hyf, hy]
  have hvarB
      : ∀ y j b',
        ((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gsb.ids) y = some j
          → ρhgB y = some (.ptr b')
          → ∃ y' j', (ji.ctx.withGhosts gs.ids) y' = some j' ∧ ρhg y' = some (.ptr b') := by
    intro y j b' hy hyb
    by_cases hyf : y = fp.fvarId
    · subst hyf
      have := (hagB fp.fvarId (by rw [← hids, hfpg]; rfl)).2
      rw [← this] at hyb
      simp [Heap.Val.bool] at hyb
    · have hy' : (((ji.ctx.bind fp.fvarId fp.type .nonref).withGhosts gs.ids) y).isSome := by
        rw [← hids, hy]; rfl
      exact ⟨y, j, by rw [← hΓbg y hyf]; exact hy, by rw [← hρhgB y hyf hy']; exact hyb⟩
  have hX₁t : ∀ t, t ≠ x → (if t = x then oti else ji.toks t) = ji.toks t := fun t ht => by
    simp [ht]
  have hjtx : ∀ t, (ji.toks t).isSome → t ≠ x := fun t ht h => by rw [h, hjx] at ht; cases ht
  have hrel : ∀ g t k, (g, t, k) ∈ gs → t ≠ x → (g, t, k) ∈ gsb := fun g t k hm htx =>
    Ghosts.mem_relabel.2 ⟨_, hm, by simp [htx]⟩
  have hgB : ∀ g, g ∈ gs.ids → ρpgB g = ρpg g ∧ ρhgB g = ρhg g := fun g hg => by
    simp [ρpgB, ρhgB, ghostEnv, hg]
  have hgnd₂ : (gsb.map (·.2)).Nodup := by
    by_cases hxt : x = tp.fvarId
    · have : gsb = gs := by
        simp only [gsb, Ghosts.relabel]
        conv => rhs; rw [← List.map_id gs]
        refine List.map_congr_left fun e _ => ?_
        split
        · rename_i h; rw [← hxt, ← h]; rfl
        · rfl
      rw [this]
      exact hY.gnd₂
    · refine Ghosts.relabel_nodup₂ hY.gnd₂ fun e he het => ?_
      obtain ⟨ti₁, -, h₁, -⟩ := hY.gh e.1 e.2.1 e.2.2 he
      have h₁' : (if e.2.1 = x then oti else ji.toks e.2.1) = some ti₁ := h₁
      rw [het, ite_eq_right (Ne.symm hxt), htfr.2] at h₁'
      cases h₁'
  have hXbt
      : ∀ t,
        (if t = tp.fvarId then
           some (⟨tp.type, some fp.fvarId, Gr⟩ : TokInfo)
         else
           ji.toks t).isSome
          → t = tp.fvarId ∨ (t ≠ tp.fvarId ∧ (ji.toks t).isSome) := fun t ht => by
    by_cases htt : t = tp.fvarId
    · exact .inl htt
    · simp only [htt, ↓ reduceIte] at ht; exact .inr ⟨htt, ht⟩
  have hhvty : Heap.Val.HasTys ji.params.toList [hva, Heap.Val.bool b] := by
    rw [hps]
    refine ⟨?_, Heap.Val.hasTy_scalar hfty, trivial⟩
    rcases hcase with ⟨ti₀, hoti, -, hfl₀, -, hpx, hhx⟩ | ⟨-, -, -, rfl, rfl⟩
    · rcases hY.toks x { ti₀ with garbage := Gr } (by simp [hoti]) with ⟨a₀, hxa, -, hp⟩ | ⟨f, hf, -⟩
      · obtain ⟨_, pc, hpv, hne, -⟩ := hp
        rw [hpx] at hpv; cases hpv
        rw [hhx] at hxa; cases hxa
        exact Heap.Val.hasTy_ptr_of_ctor htyt hne
      · simp only at hf; rw [hfl₀] at hf; cases hf
    · exact Heap.Val.hasTy_of_valRep (σ := σ) htyt
        (KindOk.of_obj rfl (isObjTy_of_possibleRef htpr)) (.inr rfl)
  refine ⟨
    hhvty,
    gsb,
    ρpgB,
    ρhgB,
    ⟨
      by rw [hids]; exact hY.gnd,
      hgnd₂,
      fun g hg => hY.gV g (hids ▸ hg),
      fun y hy => by rw [hids] at hy; simp [ρpgB, ρhgB, ghostEnv, hy],
      ⟨hF₃, hY.inv.foot, hY.inv.glob, hY.inv.pres⟩,
      fun y hy => ?_,
      fun t ht => ?_,
      fun t ti hti => ?_,
      fun g t k hm => ?_,
      fun t t' b' htt' ht ht' htb => ?_,
      fun y q k hf => ?_,
      fun _ _ h => (by cases h),
      fun _ h => (by cases h),
      fun y iy n e ps hy hm p hp => ?_
    ⟩
  ⟩
  · by_cases hyf : y = fp.fvarId
    · rw [hyf]; exact hfV
    · rw [hΓb y hyf] at hy; exact hX₀.domV y (hWj.isSome hy)
  · rcases hXbt t ht with rfl | ⟨htt, ht'⟩
    · exact ⟨htV, by rw [hΓb _ htf, htfr.1]⟩
    · obtain ⟨ti₁, hti₁⟩ := Option.isSome_iff_exists.1 ht'
      refine ⟨
        (hY.tokV t (by
          show (if t = x then oti else ji.toks t).isSome
          rw [hX₁t t (hjtx t ht')]
          exact ht')).1,
        ?_
      ⟩
      rw [hΓb t (hjtp t (.inr ht')).2, (htokw t ti₁ hti₁).1]
  · by_cases htt : t = tp.fvarId
    · subst htt
      simp only [↓ reduceIte, Option.some.injEq] at hti
      subst hti
      rcases hcase with ⟨ti₀, hoti, hti₀, hfl₀, hbf, hpx, hhx⟩ | ⟨hoti, hxt, hbt, hpe, hhe⟩
      · have hY₀ := hY.toks x { ti₀ with garbage := Gr } (by simp [hoti])
        rcases hY₀ with ⟨a₀, hxa, -, hp⟩ | ⟨f, hf, -⟩
        · refine .inl ⟨
            a₀,
            by rw [hhBt, ← hhx, hxa],
            fun f hf => ?_,
            hp.rename (t := tp.fvarId) (by rw [hpBt, hpx])
              (fun pv h => by rw [hpx] at h; cases h; exact htyt)
              htpr
              (fun _ h => h)
              (fun hnl r hr => hnl r (hheldB r hr))
              (fun y j hy hya => hvarB y j a₀ hy hya)
              (fun g k hm _ => ⟨
                g,
                Ghosts.mem_relabel.2 ⟨_, hm, by simp⟩,
                (hgB g (List.mem_map.2 ⟨_, hm, rfl⟩)).1,
                (hgB g (List.mem_map.2 ⟨_, hm, rfl⟩)).2
              ⟩)
          ⟩
          simp only [Option.some.injEq] at hf
          subst hf
          subst hbf
          exact ⟨hpBf, hhBf⟩
        · simp only at hf; rw [hfl₀] at hf; cases hf
      · subst hbt
        exact .inr ⟨fp.fvarId, rfl, by rw [hhBt, hhe], by rw [hpBt, hpe], hpBf, hhBf⟩
    · simp only [htt, ↓ reduceIte] at hti
      have htx := hjtx t (by simp [hti])
      have htk :=
        hY.toks t ti (by show (if t = x then oti else ji.toks t) = some ti; rw [hX₁t t htx, hti])
      obtain ⟨e1, e2⟩ := hpB t (.inr (by simp [hti]))
      simpa only [ρpgB, ρhgB, ← hids] using
        htk.reghost_ghostEnv ⟨rfl, rfl, fun _ h => h⟩ e1 e2
          (fun f hf => hpB f (.inl ((htokw t ti hti).2 f hf)))
          (fun b _ hnl r hr => hnl r (hheldB r (by simpa only [ρhgB, ← hids] using hr)))
          (fun b _ y j hy hyb => hvarB y j b hy (by simpa only [ρhgB, ← hids] using hyb))
          (fun g k hm _ => hrel g t k hm htx)
  · obtain ⟨e', he', he⟩ := Ghosts.mem_relabel.1 hm
    obtain ⟨g', t'', k'⟩ := e'
    simp only at he
    by_cases hx' : t'' = x
    · simp only [hx', ↓ reduceIte, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      subst hx'
      obtain ⟨ti₁, b₁, h₁, hk, hb₁⟩ := hY.gh g t'' k he'
      have h₁' : (if t'' = t'' then oti else ji.toks t'') = some ti₁ := h₁
      simp only [↓ reduceIte] at h₁'
      rcases hcase with ⟨ti₀, hoti, -, -, -, -, hhx⟩ | ⟨hoti, -⟩
      · rw [hoti] at h₁'
        cases h₁'
        exact ⟨⟨tp.type, some fp.fvarId, Gr⟩, b₁, by simp, hk, by rw [hhBt, ← hhx, hb₁]⟩
      · rw [hoti] at h₁'; cases h₁'
    · simp only [hx', ↓ reduceIte, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨ti₁, b₁, h₁, hk, hb₁⟩ := hY.gh g t k he'
      have h₁' : (if t = x then oti else ji.toks t) = some ti₁ := h₁
      rw [hX₁t t hx'] at h₁'
      have htt : t ≠ tp.fvarId := (hjtp t (.inr (by simp [h₁']))).1
      exact ⟨ti₁, b₁, by simp [htt, h₁'], hk, by rw [(hpB t (.inr (by simp [h₁']))).2]; exact hb₁⟩
  · have hφ
        : ∀ u,
          (if u = tp.fvarId then
             some (⟨tp.type, some fp.fvarId, Gr⟩ : TokInfo)
           else
             ji.toks u).isSome
            → ∀ b'',
              ((ρh'.set tp.fvarId hva).set fp.fvarId (Heap.Val.bool b)) u = some (.ptr b'')
                → ((if (if u = tp.fvarId then x else u) = x then
                      oti
                    else
                      ji.toks (if u = tp.fvarId then x else u)).isSome
                  ∧ ρh (if u = tp.fvarId then x else u) = some (.ptr b'')) := by
      intro u hu b'' hub
      rcases hXbt u hu with rfl | ⟨hut, hu'⟩
      · simp only [↓ reduceIte]
        rcases hcase with ⟨ti₀, hoti, -, -, -, -, hhx⟩ | ⟨-, -, -, -, hhe⟩
        · rw [hhBt] at hub; exact ⟨by simp [hoti], by rw [hhx, hub]⟩
        · rw [hhBt, hhe] at hub; simp [Heap.Val.erased] at hub
      · simp only [hut, ↓ reduceIte, hjtx u hu']
        exact ⟨hu', by rw [← (hpB u (.inr hu')).2, hub]⟩
    intro ht'b
    obtain ⟨h1, h2⟩ := hφ t ht b' htb
    obtain ⟨h1', h2'⟩ := hφ t' ht' b' ht'b
    have hne : (if t = tp.fvarId then x else t) ≠ (if t' = tp.fvarId then x else t') := by
      by_cases h₁ : t = tp.fvarId <;> by_cases h₂ : t' = tp.fvarId
        <;> simp only [h₁, h₂, ↓ reduceIte]
      · exact absurd (h₁.trans h₂.symm) htt'
      · rcases hXbt t' ht' with h | ⟨-, h⟩
        · exact absurd h h₂
        · exact Ne.symm (hjtx t' h)
      · rcases hXbt t ht with h | ⟨-, h⟩
        · exact absurd h h₁
        · exact hjtx t h
      · exact htt'
    exact hY.dist _ _ b' hne h1 h1' h2 h2'
  · have hf' : ji.flds y = some (q, k) := hf
    obtain ⟨hyc, hqc⟩ := hfldw y q k hf'
    obtain ⟨hpy₁, -⟩ := hag y (.inl hyc)
    obtain ⟨ey1, ey2⟩ := hpB y (.inl hyc)
    by_cases hq : q = tp.fvarId
    · subst hq
      rcases hcase with ⟨ti₀, hoti, hti₀, -, -, hpx, hhx⟩ | ⟨hoti, -, -, hpe, hhe⟩
      · have hX₁f
            : (match ji.flds y with
                | some (q, k) =>
                  if q = tp.fvarId then
                    (if oti.isSome then some (x, k) else none)
                  else
                    some (q, k)
                | none => none)
              = some (x, k) := by
          rw [hf']; simp [hoti]
        obtain ⟨h1, h2, -, himp⟩ := hY.flds y x k hX₁f
        refine ⟨by rw [ey1]; exact h1, by rw [hpBt]; simp,
          (fun ⟨i, hi⟩ => by rw [hΓb _ htf, htfr.1] at hi; cases hi), fun _ b' hb' => ?_⟩
        rw [hhBt, ← hhx] at hb'
        obtain ⟨rc, c₁, hbc, hci, hpi⟩ := himp (.inr (by simp [hoti])) b' hb'
        refine ⟨rc, c₁, hbc, by rw [ey2]; exact hci, ?_⟩
        rw [hpBt, ← hpx, ey1]
        exact hpi
      · refine ⟨by rw [ey1]; exact hpy₁, by rw [hpBt, hpe]; rfl,
          (fun ⟨i, hi⟩ => by rw [hΓb _ htf, htfr.1] at hi; cases hi), fun _ b' hb' => ?_⟩
        rw [hhBt, hhe] at hb'
        simp [Heap.Val.erased] at hb'
    · have hqc' : (ji.ctx q).isSome ∨ (ji.toks q).isSome := by
        rcases hqc with h | h | h
        · exact .inl h
        · exact .inr h
        · obtain ⟨G', t₀, f₀, hk, hps₀, rfl⟩ := hfldp y q k hf' h
          rw [hps] at hps₀
          simp at hps₀
          exact absurd (congrArg Param.fvarId hps₀.1.symm) hq
      obtain ⟨eq1, eq2⟩ := hpB q hqc'
      have hX₁f
          : (match ji.flds y with
              | some (q, k) =>
                if q = tp.fvarId then
                  (if oti.isSome then some (x, k) else none)
                else
                  some (q, k)
              | none => none)
            = some (q, k) := by
        rw [hf']; simp [hq]
      obtain ⟨h1, h2, hptr, himp⟩ := hY.flds y q k hX₁f
      refine ⟨by rw [ey1]; exact h1, by rw [eq1]; exact h2,
        fun ⟨i, hi⟩ => by
          have hqf := (hjtp q hqc').2
          rw [hΓb q hqf] at hi
          obtain ⟨b', hb'⟩ := hptr ⟨i, hi⟩
          exact ⟨b', by rw [eq2]; exact hb'⟩,
        fun hcond b' hb' => ?_⟩
      rw [eq2] at hb'
      rw [ey2, eq1, ey1]
      refine himp ?_ b' hb'
      rcases hcond with ⟨i, hi, hir⟩ | h
      · have hqf := (hjtp q hqc').2
        rw [hΓb q hqf] at hi
        exact .inl ⟨i, hi, hir⟩
      · rcases hXbt q h with h' | ⟨-, h'⟩
        · exact absurd h' hq
        · exact .inr (by
            show (if q = x then oti else ji.toks q).isSome
            rw [hX₁t q (hjtx q h')]
            exact h')
  · have hyf : y ≠ fp.fvarId := by rintro rfl; rw [hΓbf] at hy; cases hy; cases hm
    rw [hΓb y hyf] at hy
    obtain ⟨jp, hjp, -⟩ := hwfc y iy n e ps hy hm p hp
    exact hX₀.domV p (hWj.isSome (by simp [hjp]))

end

end Lean.Compiler.LCNF.Sem
