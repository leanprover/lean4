module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimCases
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The frame of a join point at a jump: the context of the join point with its parameters bound to the
arguments.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Heap.ValEnv.bindAll_apply_of_not_mem
    {ρ : Heap.ValEnv} {ps : List (Param .impure)} {x : FVarId} (h : x ∉ ps.map (·.fvarId))
    (vs : List Heap.Val)
    : ρ.bindAll ps vs x = ρ x := by
  induction ps generalizing ρ vs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [ih h.2, Heap.ValEnv.set_ne _ _ h.1]

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/-- The frame only depends on the environments on the variables of the context. -/
theorem FrameOk.congr_env
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {ρp' : Impure.ValEnv} {ρh' : Heap.ValEnv} (hag : ∀ x, (Γ x).isSome → ρp x = ρp' x ∧ ρh x = ρh' x)
    : FrameOk S σ Fp Γ ρp' ρh' E := by
  obtain ⟨xs, hc, -⟩ := hF.covers
  have hρ
      : ∀ y j a,
        Γ y = some j → ρh' y = some (.ptr a) → ρh y = some (.ptr a) := fun y j a hy ha => by
    rw [(hag y (by simp [hy])).2]; exact ha
  obtain ⟨rk, hrk⟩ := hF.ranked
  refine FrameOk.of_covers hc ?_
    (fun y j hy => ?_)
    (fun y j n e ps a hy hm ha => hF.wf y j n e ps a hy hm (hρ y j a hy ha))
    ⟨rk, fun y j n e ps a hy hm ha => hrk y j n e ps a hy hm (hρ y j a hy ha)⟩ ?_
  · rw [frameHandles_congr (Γ' := Γ) (ρh' := ρh) fun y _ => ?_]
    · exact hF.heap_of_covers hc
    · cases hy : Γ y with
      | none => simp [varHandles, hy]
      | some _ => simp only [varHandles, (hag y (by simp [hy])).2]
  · obtain ⟨h1, h2⟩ := hag y (by simp [hy])
    refine (hF.vars y j hy).congr h1.symm h2.symm fun n e ps a hm ha p hp => ?_
    obtain ⟨k, hk, -⟩ := hF.wf y j n e ps a hy hm ha p hp
    exact (hag p (by simp [hk])).2.symm
  · intro y j a hy hex hya z k hzy hz hki
    rw [← (hag y (by simp [hy])).2] at hya
    rw [← (hag z (by simp [hz])).2]
    exact hF.noAlias y j a hy hex hya z k hzy hz hki

/-- A value kept alive by the parents `ps`, by the backing relation. -/
theorem BackedBy.prot
    {Γ₁ : RcCtx}
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hW : Weak Γ Γ₁)
    {xs : List FVarId} (hc : Covers Γ xs)
    {ps : List FVarId} (hps : ∀ q ∈ ps, ∃ j, Γ q = some j)
    {w : FVarId} (hb : Γ₁.BackedBy ps w)
    : ∀ a,
      ρh w = some (.ptr a) → (∀ j, Γ w = some j → ¬ IsIgnoredTy j.ty)
        → σ.Prot E a ∨ ∃ p ∈ ps, ∃ pb, ρh p = some (.ptr pb) ∧ σ.Reaches (.ptr pb) a := by
  have hok := hF.heap_of_covers hc
  induction hb with
  | mem hm =>
    rename_i x
    intro a ha hig
    obtain ⟨j, hj⟩ := hps x hm
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hF.allocated hj ha)
    exact .inr ⟨_, hm, a, ha, .refl ho⟩
  | nonref hx hm =>
    intro a ha hig
    rename_i x i
    obtain ⟨i₀, hi₀, hty, -, hle⟩ := hW x i hx
    have hn₀ : i₀.mode = .nonref := by grind
    obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hn₀]; simp)).1 (hF.vars x i₀ hi₀)
    have := hf.mode
    rw [hn₀] at this
    rw [hf.hh] at ha
    cases ha
    exact absurd rfl ((this) a)
  | persistent hx hm =>
    intro a ha hig
    rename_i x i
    obtain ⟨i₀, hi₀, -, -, hle⟩ := hW x i hx
    by_cases hn₀ : i₀.mode = .nonref
    · exact absurd ha (hF.nonref_noptr' (Weak.refl _) hi₀ hn₀ a)
    have hp₀ : i₀.mode = .persistent := by grind
    obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hp₀]; simp)).1 (hF.vars x i₀ hi₀)
    have := hf.mode
    rw [hp₀] at this
    rw [hf.hh] at ha
    cases ha
    exact .inl (.inl (this a rfl))
  | obj hx hm hqs ih =>
    intro a ha hig
    rename_i x i n e qs
    obtain ⟨i₀, hi₀, -, -, hle⟩ := hW x i hx
    by_cases hn₀ : i₀.mode = .nonref
    · exact absurd ha (hF.nonref_noptr' (Weak.refl _) hi₀ hn₀ a)
    obtain ⟨n₀, e₀, hm₀⟩ : ∃ n₀ e₀, i₀.mode = .obj n₀ e₀ (some qs) := by grind
    obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hm₀]; simp)).1 (hF.vars x i₀ hi₀)
    have := hf.mode
    rw [hm₀] at this
    rw [hf.hh] at ha
    cases ha
    rcases this.2.2 qs a rfl rfl with h | ⟨q, hq, qb, hqb, hr⟩
    · exact .inl h
    · obtain ⟨k, hk, -, hki⟩ := hF.wf x i₀ n₀ e₀ qs a hi₀ hm₀ hf.hh q hq
      rcases ih q hq qb hqb (fun j hj => by rw [hk] at hj; cases hj; exact hki) with
        h | ⟨p, hp, pb, hpb, hr'⟩
      · exact .inl (h.reaches hok.of_append hr)
      · exact .inr ⟨p, hp, pb, hpb, hr'.trans hr⟩

theorem bindParams_cons
    (Δ : RcCtx) (backs : FVarId → List FVarId) (p : Param .impure) (ps : List (Param .impure))
    : Δ.bindParams backs (p :: ps)
      = (Δ.bind p.fvarId p.type (RcCtx.paramMode backs p)).bindParams backs ps :=
  rfl

theorem infoHandles_param (backs : FVarId → List FVarId) (p : Param .impure) (v : Heap.Val)
    : infoHandles (RcCtx.paramInfo backs p) v
      = (if p.borrow || !p.type.isPossibleRef then [] else v.addrs) := by
  unfold RcCtx.paramInfo RcCtx.paramMode
  cases hb : p.borrow <;> cases hpr : p.type.isPossibleRef <;> cases v
    <;> simp [infoHandles, Heap.Val.addrs]

/-- Binding the parameters of a join point to the arguments of a jump. -/
theorem FrameOk.bindParams
    {Γ₁ : RcCtx} {backs : FVarId → List FVarId}
    (hF₀ : FrameOk S σ Fp Γ ρp ρh E) (hW₁ : Weak Γ Γ₁)
    {xs₀ : List FVarId} (hc₀ : Covers Γ xs₀)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {pvs : List Impure.Val}
        {vs : List Heap.Val} {Δ : RcCtx} {ρp' : Impure.ValEnv} {ρh' : Heap.ValEnv} {xs : List FVarId},
      ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs → ArgsFit Γ ps as
        → BorrowArgsBacked Γ₁ backs ps as → Impure.Val.HasTys ps pvs → (ps.map (·.fvarId)).Nodup
        → FrameOk S σ Fp Δ ρp' ρh' E → Covers Δ xs → (∀ p ∈ ps, p.fvarId ∉ xs)
        → HeapOk S σ (E ++ frameHandles Δ ρh' xs ++ ownedArgs ps vs)
        → (∀ p ∈ ps,
          p.borrow
            → ∀ q ∈ backs p.fvarId, ∃ j,
              Δ q = some j ∧ j.IsRef ∧ ¬j.IsExcl ∧ ρh' q = ρh q ∧ (Γ q).isSome)
        → (∀ z j,
          Δ z = some j → (j.IsExcl ∨ j.mode = .token)
            → ∃ j₀, Γ z = some j₀ ∧ (j₀.IsExcl ∨ j₀.mode = .token) ∧ ρh' z = ρh z)
        → FrameOk S σ Fp (Δ.bindParams backs ps) (ρp'.bindAll ps pvs) (ρh'.bindAll ps vs) E
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hF, _, _, _, _, _ => hF
  | p :: ps, [], pvs, vs, _, _, _, _, hrel, _, _, hty, _, _, _, _, _, _, _ => by
    cases pvs <;> cases vs <;> simp_all [ArgsRel, Impure.Val.HasTys]
  | p :: ps, a :: as, [], vs, _, _, _, _, hrel, _, _, hty, _, _, _, _, _, _, _ => by
    cases vs <;> exact hrel.elim
  | p :: ps, a :: as, pv :: pvs, [], _, _, _, _, hrel, _, _, _, _, _, _, _, _, _, _ =>
    hrel.elim
  | p :: ps, a :: as, pv :: pvs, v :: vs, Δ, ρp', ρh', xs, ⟨hfa, hrel⟩, ⟨hfit, hfits⟩, ⟨hbb, hbbs⟩,
      ⟨hty, htys⟩, hnd, hF, hc, hfresh, hok, hbacks, hΔ => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpx : p.fvarId ∉ xs := hfresh p (by simp)
    have hpΔ : Δ p.fvarId = none := by
      cases h : Δ p.fvarId with
      | none => rfl
      | some _ => exact absurd (hc.2 _ (by simp [h])) hpx
    have hrest : HeapOk S σ
        (E ++ frameHandles Δ ρh' xs
          ++ ((if p.borrow || !p.type.isPossibleRef then [] else v.addrs) ++ ownedArgs ps vs)) :=
      hok
    have hhead : HeapOk S σ
        (E ++ frameHandles Δ ρh' xs
          ++ (if p.borrow || !p.type.isPossibleRef then [] else v.addrs)) := by
      rw [← List.append_assoc] at hrest; exact hrest.of_append
    -- facts about the argument
    have harg
        : (a = .erased ∧ pv = .erased ∧ v = .erased ∧ IsObjTy p.type)
          ∨ ∃ w j,
            a = .fvar w ∧ Γ w = some j ∧ VarFacts σ Fp ρp ρh E w j pv v
              ∧ (IsObjTy j.ty ↔ IsObjTy p.type) := by
      cases a with
      | erased => obtain ⟨h1, h2⟩ := hfa.1 rfl; exact .inl ⟨rfl, h1, h2, hfit⟩
      | fvar w =>
        obtain ⟨j, hj, hf⟩ := hfa.2 w rfl
        obtain ⟨i, hi, hk, -⟩ := hfit
        rw [hj] at hi
        cases hi
        exact .inr ⟨w, j, rfl, hj, hf, hk⟩
      | type _ h => nomatch h
    have hrep : ValRep σ pv v := by
      rcases harg with ⟨-, rfl, rfl, -⟩ | ⟨w, j, -, -, hf, -⟩
      · exact .inr rfl
      · exact hf.rep
    have hhty : v.HasTy p.type := by
      rcases harg with ⟨-, rfl, rfl, hobj⟩ | ⟨w, j, -, -, hf, hk⟩
      · exact Heap.Val.hasTy_of_valRep (σ := σ) hty (KindOk.of_obj rfl hobj) (.inr rfl)
      · exact Heap.Val.hasTy_of_valRep hty (hf.hty.kindOk.trans hk) hf.rep
    have hbind
        : Δ.bind p.fvarId p.type (RcCtx.paramMode backs p)
          = Δ.set p.fvarId (some (RcCtx.paramInfo backs p)) :=
      rfl
    have hset
        : ∀ y,
          y ≠ p.fvarId
            → (Δ.bind p.fvarId p.type (RcCtx.paramMode backs p)) y = Δ y := fun y hy => by
      rw [hbind, RcCtx.set_ne _ _ hy]
    have hneΔ : ∀ y, (Δ y).isSome → y ≠ p.fvarId := fun y hy h => by subst h; simp [hpΔ] at hy
    have hF' : FrameOk S σ Fp (Δ.bind p.fvarId p.type (RcCtx.paramMode backs p))
        (ρp'.set p.fvarId pv) (ρh'.set p.fvarId v) E := by
      rw [hbind]
      refine hF.bind hc hpx ?_ ?_ ?_ ?_ ?_ ?_
      · rw [varHandles_set_same, infoHandles_param]; exact hhead
      · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
          (fun _ h => by cases h)
          ?_
          (fun hpr => ?_)
        · rcases harg with ⟨-, -, rfl, -⟩ | ⟨w, j, -, -, hf, -⟩
          · exact fun a h => by cases h
          · exact hf.fp
        · unfold RcCtx.paramMode
          by_cases hb : p.borrow = true
          · simp only [hb, ↓ reduceIte]
            refine ⟨(fun h => by cases h), (fun h => by cases h), fun ps' a hps' ha => ?_⟩
            cases hps'
            rcases harg with ⟨rfl, -, rfl, -⟩ | ⟨w, j, rfl, hj, hf, -⟩
            · cases ha
            · have hbw : Γ₁.BackedBy (backs p.fvarId) w := hbb hb
              have hps : ∀ q ∈ backs p.fvarId, ∃ j, Γ q = some j := fun q hq => by
                obtain ⟨_, _, _, _, _, h⟩ := hbacks p (by simp) hb q hq
                exact Option.isSome_iff_exists.1 h
              rcases BackedBy.prot hF₀ hW₁ hc₀ hps hbw a (ha ▸ hf.hh) (fun j' hj' => by
                  rw [hj] at hj'
                  cases hj'
                  exact hf.not_ignored_of_ptr ha)
                with h | ⟨q, hq, qb, hqb, hr⟩
              · exact .inl h
              · obtain ⟨jq, hjq, -, -, hρq, -⟩ := hbacks p (by simp) hb q hq
                refine .inr ⟨q, hq, qb, ?_, hr⟩
                rw [Heap.ValEnv.set_ne _ _ (hneΔ q (by simp [hjq])), hρq, hqb]
          · simp only [hb, Bool.false_eq_true, ↓ reduceIte]
            exact ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
      · intro y j n e ps' a hy hm ha q hq
        by_cases hyp : y = p.fvarId
        · subst hyp
          simp only [RcCtx.set_same, Option.some.injEq] at hy
          subst hy
          simp only [RcCtx.paramInfo] at hm
          unfold RcCtx.paramMode at hm
          split at hm
          · rename_i hpr
            split at hm
            · rename_i hb
              cases hm
              obtain ⟨jq, hjq, hjr, -, -, -⟩ := hbacks p (by simp) hb q hq
              obtain ⟨pvq, hvq, hfq⟩ := hF.facts hjq hjr.isLive
              exact ⟨
                jq,
                by rw [RcCtx.set_ne _ _ (hneΔ q (by simp [hjq]))]; exact hjq,
                hjr.isLive,
                hfq.not_ignored_of_ref hjr
              ⟩
            · cases hm
          · cases hm
        · rw [RcCtx.set_ne _ _ hyp] at hy
          rw [Heap.ValEnv.set_ne _ _ hyp] at ha
          obtain ⟨k, hk, hkl, hki⟩ := hF.wf y j n e ps' a hy hm ha q hq
          exact ⟨k, by rw [RcCtx.set_ne _ _ (hneΔ q (by simp [hk]))]; exact hk, hkl, hki⟩
      · intro n e ps' _ hm _ q hq
        simp only [RcCtx.paramInfo] at hm
        unfold RcCtx.paramMode at hm
        split at hm
        · grind
        · cases hm
      · intro hex
        exfalso
        rcases hex with ⟨n, b, hm⟩ | hm <;> simp only [RcCtx.paramInfo] at hm
          <;> unfold RcCtx.paramMode at hm <;> (split at hm <;> (try split at hm) <;> cases hm)
      · intro hig a ha z jz hz hex hza
        obtain ⟨j₀, hj₀, hex₀, hρ⟩ := hΔ z jz hz hex
        have hza₀ : ρh z = some (.ptr a) := hρ ▸ hza
        by_cases hb : p.borrow = true
        · rcases harg with ⟨-, -, rfl, -⟩ | ⟨w, j, rfl, hj, hf, -⟩
          · cases ha
          · subst ha
            by_cases hwz : w = z
            · subst hwz
              have hjj : j₀ = j := Option.some.inj (hj₀.symm.trans hj)
              rw [hjj] at hex₀
              have hbw : Γ₁.BackedBy (backs p.fvarId) w := hbb hb
              cases hbw with
              | @mem _ hm =>
                obtain ⟨jq, hjq, hjr, hjx, -, -⟩ := hbacks p (by simp) hb w hm
                rw [hz] at hjq
                cases hjq
                rcases hex with hex | ht
                · exact hjx hex
                · unfold VarInfo.IsRef at hjr; rw [ht] at hjr; exact hjr
              | @nonref _ i hx hm | @persistent _ i hx hm =>
                obtain ⟨i₀, hi₀, -, -, hle⟩ := hW₁ w i hx
                have hji : j = i₀ := by rw [hj] at hi₀; exact Option.some.inj hi₀
                subst hji
                rcases j with ⟨mj, _, _⟩
                rcases i with ⟨mi, _, _⟩
                simp only [VarInfo.IsExcl] at hm hle hex₀
                subst hm
                rcases hex₀ with ⟨_, _, h⟩ | h <;> subst h <;> exact hle.elim
              | @obj _ i n' e' qs hx hm _ =>
                obtain ⟨i₀, hi₀, -, -, hle⟩ := hW₁ w i hx
                have hji : j = i₀ := by rw [hj] at hi₀; exact Option.some.inj hi₀
                subst hji
                rcases hex₀ with ⟨n₀, b₀, hm₀⟩ | ht
                · rw [hm₀, hm] at hle
                  obtain ⟨-, -, hb', -⟩ := hle
                  have := hf.mode
                  rw [hm₀] at this
                  obtain ⟨-, hbn, -⟩ := this.2.1 rfl
                  subst hbn
                  rcases hb' with h | h <;> cases h
                · rw [ht, hm] at hle; exact hle.elim
            · exact hF₀.noAlias z j₀ a hj₀ hex₀ hza₀ w j hwz hj (hf.not_ignored_of_ptr rfl) hf.hh
        · by_cases hpr : p.type.isPossibleRef = true
          · subst ha
            have hhd
                : (if p.borrow || !p.type.isPossibleRef then [] else Heap.Val.addrs (.ptr a))
                  = [a] := by
              simp [hb, hpr, Heap.Val.addrs]
            rw [hhd] at hhead
            obtain ⟨⟨d, had⟩, hah⟩ := hF.excl_obj hz hex hza
            exact hhead.not_mem had
              (List.mem_append_right E (mem_frameHandles (hc.2 z (by simp [hz])) hah))
          · exact hhty.not_ptr_of_not_possibleRef (by simpa using hpr) a ha
    -- the remaining parameters
    rw [bindParams_cons, Impure.ValEnv.bindAll_cons, Heap.ValEnv.bindAll_cons]
    refine FrameOk.bindParams hF₀ hW₁ hc₀ hrel hfits hbbs htys hnd.2 hF' (xs := p.fvarId :: xs)
      ⟨
        List.nodup_cons.2 ⟨hpx, hc.1⟩,
        fun y hy => by
          by_cases hyp : y = p.fvarId
          · subst hyp; simp
          · rw [hset y hyp] at hy; exact List.mem_cons_of_mem _ (hc.2 y hy)
      ⟩
      (fun q hq h => by
        rcases List.mem_cons.1 h with h | h
        · exact hnd.1 (h ▸ List.mem_map_of_mem hq)
        · exact hfresh q (by simp [hq]) h)
      ?_ ?_ ?_
    · rw [frameHandles_cons,
        frameHandles_congr (Γ' := Δ) (ρh' := ρh') fun y hy => by
          have hyp : y ≠ p.fvarId := fun h => hpx (h ▸ hy)
          simp only [varHandles, hset y hyp, Heap.ValEnv.set_ne _ _ hyp]]
      rw [hbind, varHandles_set_same, infoHandles_param]
      exact hrest.perm (List.perm_iff_count.2 fun c => by simp only [List.count_append]; omega)
    · intro q hq hb r hr
      obtain ⟨jr, hjr, h1, h2, h3, h4⟩ := hbacks q (by simp [hq]) hb r hr
      have hrp := hneΔ r (by simp [hjr])
      exact ⟨
        jr,
        by rw [hset r hrp]; exact hjr,
        h1,
        h2,
        by rw [Heap.ValEnv.set_ne _ _ hrp]; exact h3,
        h4
      ⟩
    · intro z jz hz hex
      by_cases hzp : z = p.fvarId
      · subst hzp
        rw [hbind, RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        exfalso
        rcases hex with ⟨n, b, hm⟩ | hm <;> simp only [RcCtx.paramInfo] at hm
          <;> unfold RcCtx.paramMode at hm <;> (split at hm <;> (try split at hm) <;> cases hm)
      · rw [hset z hzp] at hz
        obtain ⟨j₀, h1, h2, h3⟩ := hΔ z jz hz hex
        exact ⟨j₀, h1, h2, by rw [Heap.ValEnv.set_ne _ _ hzp]; exact h3⟩

end

end Lean.Compiler.LCNF.Sem
