module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Binding parameters, for the bodies of join points and functions. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

def paramVI (ctx : Context) (p : Param .impure) : VarInfo where
  isPossibleRef := p.type.isPossibleRef
  isDefiniteRef := p.type.isDefiniteRef
  persistent := false
  idx := ctx.idx
  ctorInfo := none

theorem addDerivedValue_fields (ctx : Context) (ps : Array FVarId) (c : FVarId)
    : (ctx.addDerivedValue ps c).varMap = ctx.varMap
      ∧ (ctx.addDerivedValue ps c).unconditionalBorrows = ctx.unconditionalBorrows
      ∧ (ctx.addDerivedValue ps c).jpLiveVarMap = ctx.jpLiveVarMap
      ∧ (ctx.addDerivedValue ps c).resetTargets = ctx.resetTargets := by
  unfold Context.addDerivedValue; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- What binding a parameter does to the reader context, besides preserving `CtxInv`. -/
structure ParamFacts (ctx ctx' : Context) (p : Param .impure) : Prop where
  uc_mono' : p.borrow = true → p.type.isPossibleRef = true → p.fvarId ∈ ctx'.unconditionalBorrows
  uc
    : ∀ z,
      z ∈ ctx'.unconditionalBorrows
        → z ∈ ctx.unconditionalBorrows
          ∨ (z = p.fvarId ∧ p.borrow = true ∧ p.type.isPossibleRef = true)
  uc_mono : ∀ z, z ∈ ctx.unconditionalBorrows → z ∈ ctx'.unconditionalBorrows
  parents : ∀ z, z ≠ p.fvarId → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z
  parents_self : parentsOf ctx'.derivedValMap p.fvarId = #[]
  children : ∀ z y, y ∈ childrenOf ctx'.derivedValMap z ↔ y ∈ childrenOf ctx.derivedValMap z
  jp : ctx'.jpLiveVarMap = ctx.jpLiveVarMap
  reset : ctx'.resetTargets = ctx.resetTargets

theorem CtxInv.bindParam
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none)
    : CtxInv R (paramCtx ctx p) (K.bind p.fvarId p.type .obj none p.borrow)
      ∧ ParamFacts ctx (paramCtx ctx p) p := by
  have hxD := h.not_key hp
  let ctx₁ : Context := {
    ctx with
    idx := ctx.idx + 1
    varMap := ctx.varMap.insert p.fvarId (paramVI ctx p)
  }
  obtain ⟨hmem, hpx, hpz, hcx, hcz⟩ := addDerivedValue_derived ctx₁ #[] p.fvarId hxD (by simp)
  have hpc
      : paramCtx ctx p
        = if p.borrow && p.type.isPossibleRef then
            (ctx₁.addDerivedValue #[] p.fvarId).addUnconditionalBorrow p.fvarId
          else
            ctx₁.addDerivedValue #[] p.fvarId :=
    rfl
  have hD : (paramCtx ctx p).derivedValMap = (ctx₁.addDerivedValue #[] p.fvarId).derivedValMap := by
    rw [hpc]; split <;> rfl
  obtain ⟨hf1, hf2, hf3, hf4⟩ := addDerivedValue_fields ctx₁ #[] p.fvarId
  have huc
      : ∀ z,
        z ∈ (paramCtx ctx p).unconditionalBorrows
          ↔ z ∈ ctx.unconditionalBorrows
            ∨ (z = p.fvarId ∧ (p.borrow = true ∧ p.type.isPossibleRef = true)) := by
    intro z
    rw [hpc]
    split
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      simp only [Context.addUnconditionalBorrow, List.mem_cons, hf2]
      exact ⟨fun h => h.elim (fun h => .inr ⟨h, hb⟩) .inl, fun h => h.elim .inr (fun h => .inl h.1)⟩
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      rw [hf2]
      exact ⟨.inl, fun h => h.elim id (fun h => absurd h.2 hb)⟩
  have hctxD : ctx₁.derivedValMap = ctx.derivedValMap := rfl
  refine ⟨
    ?_,
    ⟨
      fun hb hp' => (huc _).2 (.inr ⟨rfl, hb, hp'⟩),
      fun z hz => (huc z).1 hz,
      fun z hz => (huc z).2 (.inl hz),
      fun z hz => by rw [hD, hpz z hz],
      by rw [hD, hpx],
      fun z y => ?_,
      ?_,
      ?_
    ⟩
  ⟩
  · refine CtxInv.extend (ctx' := paramCtx ctx p) (hasEntry := True)
      (isRoot := p.borrow = true ∧ p.type.isPossibleRef = true) (qs := #[]) (vi := paramVI ctx p) h
      hK hp ?_ ?_ huc ?_ ?_ ?_ ?_ ?_ (by simp)
      (fun _ => by split <;> simp)
      (by simp)
      (fun hr => ⟨hr.1, rfl, fun _ => trivial⟩)
      (fun _ hu => .inl ⟨hu, ‹_›⟩)
      (fun hp' => by split at hp' <;> cases hp')
      ?_
    · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf4] <;> rfl
    · intro z
      rw [hpc]
      split <;> simp only [Context.addUnconditionalBorrow, hf1] <;> exact varMap_get?_insert _ _ _ _
    · intro z; rw [hD, hmem, hctxD]; simp
    · rw [hD]; exact hpx
    · intro z hz; rw [hD]; exact hpz z hz
    · rw [hD]; exact hcx
    · intro z hz y; rw [hD, hcz z hz y, hctxD]; simp
    · refine ⟨
        ?_,
        fun hd => .inl (isDefiniteRef_object hd),
        fun hn => ?_,
        fun h' => (by cases h'),
        fun c hc => (by cases hc),
        fun ht => ?_
      ⟩
      · simp only [paramVI]; cases hpr : p.type.isPossibleRef <;> simp
      · simp only [paramVI]
        cases hd : p.type.isDefiniteRef
        · rfl
        · have := isPossibleRef_of_def hd; simp_all
      · simp only at ht; split at ht <;> cases ht
  · by_cases hz : z = p.fvarId
    · subst hz
      rw [hD, hcx]
      simp only [List.not_mem_nil, false_iff]
      intro hy
      rw [childrenOf_eq,
          show ctx.derivedValMap.get? p.fvarId = none from
            Option.not_isSome_iff_eq_none.1 (fun h' => hxD ((dm_mem_iff _ _).2 h'))]
        at hy
      simp at hy
    · rw [hD, hcz z hz y, hctxD]; simp
  · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf3] <;> rfl
  · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf4] <;> rfl

theorem KOk.bindParam {K : KCtx} (hK : KOk K) (x : FVarId) (ty : Expr) (u : Prop)
    : KOk (K.bind x ty .obj none u) where
  possRef z i hz hk := by
    by_cases hzx : z = x
    · grind [KCtx.bind_self]
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.possRef z i hz hk
  token z i hz hk := by
    by_cases hzx : z = x
    · subst hzx; rw [KCtx.bind_self] at hz; cases hz; simp only at hk; split at hk <;> cases hk
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.token z i hz hk
  unowned z i hz hu := by
    by_cases hzx : z = x
    · subst hzx; rw [KCtx.bind_self] at hz; cases hz; simp only; split <;> simp
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.unowned z i hz hu

structure ParamsFacts (ctx ctx' : Context) (ps : List (Param .impure)) : Prop where
  uc
    : ∀ z,
      z ∈ ctx'.unconditionalBorrows
        → z ∈ ctx.unconditionalBorrows
          ∨ ∃ q ∈ ps, q.fvarId = z ∧ q.borrow = true ∧ q.type.isPossibleRef = true
  uc_mono : ∀ z, z ∈ ctx.unconditionalBorrows → z ∈ ctx'.unconditionalBorrows
  uc_ps
    : ∀ q ∈ ps, q.borrow = true → q.type.isPossibleRef = true → q.fvarId ∈ ctx'.unconditionalBorrows
  parents
    : ∀ z, z ∉ ps.map (·.fvarId) → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z
  parents_ps : ∀ z, z ∈ ps.map (·.fvarId) → parentsOf ctx'.derivedValMap z = #[]
  children : ∀ z y, y ∈ childrenOf ctx'.derivedValMap z ↔ y ∈ childrenOf ctx.derivedValMap z
  jp : ctx'.jpLiveVarMap = ctx.jpLiveVarMap
  reset : ctx'.resetTargets = ctx.resetTargets

theorem CtxInv.bindParams {R : FVarId → Prop}
    : ∀ (ps : List (Param .impure)) (ctx : Context) (K : KCtx),
      (ps.map (·.fvarId)).Nodup → (∀ p ∈ ps, K p.fvarId = none) → CtxInv R ctx K → KOk K
        → CtxInv R (ps.foldl ExplicitRcModel.paramCtx ctx) (K.bindParams ps)
          ∧ ParamsFacts ctx (ps.foldl ExplicitRcModel.paramCtx ctx) ps ∧ KOk (K.bindParams ps)
  | [], ctx, K, _, _, h, hK => ⟨
    h,
    ⟨
      fun z hz => .inl hz,
      fun _ h => h,
      fun _ h => by simp at h,
      fun _ _ => rfl,
      fun _ h => by simp at h,
      fun _ _ => Iff.rfl,
      rfl,
      rfl
    ⟩,
    hK
  ⟩
  | p :: ps, ctx, K, hnd, hps, h, hK => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, hf1⟩ := h.bindParam hK (hps p (.head _))
    have hps'
        : ∀ q ∈ ps, K.bind p.fvarId p.type .obj none p.borrow q.fvarId = none := fun q hq => by
      grind [KCtx.bind_ne]
    obtain ⟨h2, hf2, hK2⟩ := CtxInv.bindParams ps _ _ hnd.2 hps' h1 (hK.bindParam _ _ _)
    rw [List.foldl_cons, KCtx.bindParams]
    refine ⟨
      h2,
      ⟨
        fun z hz => ?_,
        fun z hz => hf2.uc_mono z (hf1.uc_mono z hz),
        fun q hq hb hp => ?_,
        fun z hz => ?_,
        fun z hz => ?_,
        fun z y => (hf2.children z y).trans (hf1.children z y),
        hf2.jp.trans hf1.jp,
        hf2.reset.trans hf1.reset
      ⟩,
      hK2
    ⟩
    · rcases hf2.uc z hz with hz | ⟨q, hq, hqz⟩
      · rcases hf1.uc z hz with hz | ⟨rfl, hb, hp⟩
        · exact .inl hz
        · exact .inr ⟨p, .head _, rfl, hb, hp⟩
      · exact .inr ⟨q, .tail _ hq, hqz⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hf2.uc_mono _ (hf1.uc_mono' hb hp)
      · exact hf2.uc_ps q hq hb hp
    · simp only [List.map_cons, List.mem_cons, not_or] at hz
      rw [hf2.parents z hz.2, hf1.parents z hz.1]
    · simp only [List.map_cons, List.mem_cons] at hz
      by_cases hz' : z ∈ ps.map (·.fvarId)
      · exact hf2.parents_ps z hz'
      · rcases hz with rfl | hz
        · rw [hf2.parents _ hz', hf1.parents_self]
        · exact absurd hz hz'

/-! ## Decrements of dead parameters -/

def deadStep (ctx : Context) (r : Code .impure × LiveVars) (p : Param .impure)
    : Code .impure × LiveVars :=
  (addDecIfNeededF ctx r.2 p.fvarId r.1, r.2.erase p.fvarId)

theorem addDecForDeadParamsF_eq
    (ctx : Context) (ps : Array (Param .impure)) (k : Code .impure) (L : LiveVars)
    : addDecForDeadParamsF ctx ps k L = ps.toList.foldl (deadStep ctx) (k, L) := by
  unfold addDecForDeadParamsF
  rw [← Array.foldl_toList]
  rfl

def eraseAll (L : LiveVars) (l : List (Param .impure)) : LiveVars :=
  l.foldl (fun L p => L.erase p.fvarId) L

def addVars (L : LiveVars) (l : List (Param .impure)) : LiveVars :=
  l.foldl (fun L p => L.addVar p.fvarId) L

theorem deadSteps_snd (ctx : Context)
    : ∀ (l : List (Param .impure)) (k : Code .impure) (L : LiveVars),
      (l.foldl (deadStep ctx) (k, L)).2 = eraseAll L l
  | [], _, _ => rfl
  | _p :: l, _k, _L => deadSteps_snd ctx l _ _

theorem eraseAll_vars
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (eraseAll L l).vars.contains z = true ↔ L.vars.contains z = true ∧ z ∉ l.map (·.fvarId)
  | [], L, z => by simp [eraseAll]
  | p :: l, L, z => by
    simp only [eraseAll, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.erase p.fvarId) (L.erase p.fvarId) l
          = eraseAll (L.erase p.fvarId) l from
        rfl,
      eraseAll_vars l, erase_vars]
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem eraseAll_borrows
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (eraseAll L l).borrows.contains z = true ↔ L.borrows.contains z = true ∧ z ∉ l.map (·.fvarId)
  | [], L, z => by simp [eraseAll]
  | p :: l, L, z => by
    simp only [eraseAll, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.erase p.fvarId) (L.erase p.fvarId) l
          = eraseAll (L.erase p.fvarId) l from
        rfl,
      eraseAll_borrows l, erase_borrows]
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem addVars_vars
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (addVars L l).vars.contains z = true ↔ L.vars.contains z = true ∨ z ∈ l.map (·.fvarId)
  | [], L, z => by simp [addVars]
  | p :: l, L, z => by
    simp only [addVars, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.addVar p.fvarId) (L.addVar p.fvarId) l
          = addVars (L.addVar p.fvarId) l from
        rfl,
      addVars_vars l, addVar_vars]
    simp only [List.map_cons, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    exact ⟨
      fun h => by rcases h with (h | h) | h <;> simp_all,
      fun h => by rcases h with h | h | h <;> simp_all
    ⟩

theorem addVars_borrows
    : ∀ (l : List (Param .impure)) (L : LiveVars), (addVars L l).borrows = L.borrows
  | [], _ => rfl
  | p :: l, L => (addVars_borrows l (L.addVar p.fvarId)).trans (addVar_borrows L p.fvarId)

theorem addDecIfNeededF_congr
    {ctx : Context} {L L' : LiveVars} {x : FVarId} (hv : L.vars.contains x = L'.vars.contains x)
    (hb : L.borrows.contains x = L'.borrows.contains x)
    (k : Code .impure)
    : addDecIfNeededF ctx L x k = addDecIfNeededF ctx L' x k := by
  simp only [addDecIfNeededF, hv, hb]

theorem deadSteps_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {E : FVarId → Prop}
    : ∀ (l : List (Param .impure)) (k : Code .impure) (L₀ Lc : LiveVars),
      (l.map (·.fvarId)).Nodup
        → (∀ p ∈ l,
          Lc.vars.contains p.fvarId = L₀.vars.contains p.fvarId
            ∧ Lc.borrows.contains p.fvarId = L₀.borrows.contains p.fvarId)
        → (∀ p ∈ l, (K p.fvarId).isSome)
        → (∀ z, L₀.borrows.contains z = true → ∀ q ∈ parentsOf ctx.derivedValMap z, L₀.Mem q)
        → (∀ z ∈ ctx.unconditionalBorrows, L₀.borrows.contains z = true)
        → RcTyped S retTy rl? J (canon K E L₀ ctx.derivedValMap) k
        → RcTyped S retTy rl? J (canon K E (addVars L₀ l) ctx.derivedValMap)
          (l.foldl (deadStep ctx) (k, Lc)).1
  | [], _, _, _, _, _, _, _, _, hk => hk
  | p :: l, k, L₀, Lc, hnd, hc, hs, hcl, huc, hk => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hs p (.head _))
    have h1 := rc_decIfNeeded h hK hcl huc h.pers hi hk
    rw [← addDecIfNeededF_congr (hc p (.head _)).1 (hc p (.head _)).2] at h1
    refine deadSteps_typed h hK l _ (L₀.addVar p.fvarId) _ hnd.2
      (fun q hq => ?_)
      (fun q hq => hs q (.tail _ hq))
      (fun z hz q hq => mem_addVar _ (hcl z (by rwa [addVar_borrows] at hz) q hq))
      (fun z hz => by rw [addVar_borrows]; exact huc z hz)
      h1
    have hqp : q.fvarId ≠ p.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hq)
    obtain ⟨h1, h2⟩ := hc q (.tail _ hq)
    have hb : (p.fvarId == q.fvarId) = false := by simp [Ne.symm hqp]
    refine ⟨?_, ?_⟩
    · simp only [LiveVars.erase, Std.HashSet.contains_erase, addVar_vars, h1, hb]; simp
    · simp only [LiveVars.erase, Std.HashSet.contains_erase, addVar_borrows, h2, hb]; simp

/-! ## The body of a join point or function -/

theorem bindParams_ctxOf {B' : FVarId → Prop} {n' : FVarId → Nat} {pa' : FVarId → List FVarId}
    : ∀ (l : List (Param .impure)) (K' : KCtx) (B : FVarId → Prop) (n : FVarId → Nat)
        (pa : FVarId → List FVarId),
      (l.map (·.fvarId)).Nodup → (∀ p ∈ l, K' p.fvarId = none)
        → (∀ z, z ∉ l.map (·.fvarId) → (B z ↔ B' z) ∧ n z = n' z ∧ pa z = pa' z)
        → (∀ p ∈ l,
          p.type.isPossibleRef = true
            → ModeMatch (if p.borrow then .obj 0 false (some []) else .obj 1 false none) .obj False
              (B' p.fvarId) (n' p.fvarId) (pa' p.fvarId))
        → (ctxOf K' (fun _ => False) B n pa).bindParams (fun _ => []) l
          = ctxOf (K'.bindParams l) (fun _ => False) B' n' pa'
  | [], K', B, n, pa, _, _, hoff, _ => by
    simp only [RcCtx.bindParams, KCtx.bindParams]
    refine ctxOf_congr fun z i _ => ?_
    obtain ⟨h1, h2, h3⟩ := hoff z (by simp)
    exact ⟨fun _ => ⟨h1, h2, fun _ => h3, fun _ _ => Iff.rfl⟩, fun _ => h2⟩
  | p :: l, K', B, n, pa, hnd, hfr, hoff, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [RcCtx.bindParams, KCtx.bindParams]
    rw [ctxOf_bind
      (X' := fun _ => False)
      (B' := upd B p.fvarId (B' p.fvarId)) (n' := upd n p.fvarId (n' p.fvarId))
      (pa' := upd pa p.fvarId (pa' p.fvarId)) (kind := .obj) (c := none) (u := p.borrow = true)
      (hfr p (.head _)) (by simpa [upd] using hm p (.head _))
      (fun z hz => by simp [upd_ne _ _ hz])]
    refine bindParams_ctxOf l _ _ _ _ hnd.2
      (fun q hq => ?_)
      (fun z hz => ?_)
      (fun q hq => hm q (.tail _ hq))
    · have hqp : q.fvarId ≠ p.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hq)
      rw [KCtx.bind_ne _ _ _ _ _ hqp]
      exact hfr q (.tail _ hq)
    · by_cases hzp : z = p.fvarId
      · subst hzp; simp [upd]
      · simp only [upd_ne _ _ hzp]
        exact hoff z (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hzp, hz⟩)

theorem bindParams_isSome
    : ∀ (l : List (Param .impure)) (K : KCtx) (z : FVarId),
      (K z).isSome ∨ z ∈ l.map (·.fvarId) → (K.bindParams l z).isSome
  | [], K, z, h => by simpa [KCtx.bindParams] using h
  | p :: l, K, z, h => by
    rw [KCtx.bindParams]
    refine bindParams_isSome l _ z ?_
    simp only [List.map_cons, List.mem_cons] at h
    by_cases hz : z = p.fvarId
    · subst hz; left; simp [KCtx.bind_self]
    · grind [KCtx.bind_ne]

theorem body_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    (ps : Array (Param .impure))
    (hnd : (ps.toList.map (·.fvarId)).Nodup) (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    {Lb : LiveVars} {b' : Code .impure} (hLb : LOk (paramsCtx ctx ps) (K.bindParams ps.toList) Lb)
    (hb : RcTyped S retTy rl? J
      (canon (K.bindParams ps.toList) (fun _ => False) Lb (paramsCtx ctx ps).derivedValMap) b')
    : RcTyped S retTy rl? J
      ((canon K
        (fun _ => False)
        (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).2
        ctx.derivedValMap).bindParams (fun _ => []) ps.toList)
      (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).1 := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, hKb⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  rw [addDecForDeadParamsF_eq, deadSteps_snd]
  have hsome : ∀ p ∈ ps.toList, (K.bindParams ps.toList p.fvarId).isSome := by
    intro p hp
    exact bindParams_isSome _ _ _ (.inr (List.mem_map_of_mem hp))
  have ht :=
    deadSteps_typed hb' hKb ps.toList b' Lb Lb hnd
      (fun _ _ => ⟨rfl, rfl⟩)
      hsome hLb.closed hLb.uc hb
  unfold canon at ht ⊢
  rw [bindParams_ctxOf ps.toList K _ _ _ hnd hfr (fun z hz => ?_) (fun p hp hpr => ?_)]
  · exact ht
  · refine ⟨
      by rw [eraseAll_borrows, addVars_borrows]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩,
      ownCount_congr ?_
        (by rw [eraseAll_borrows, addVars_borrows]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩),
      ?_
    ⟩
    · rw [eraseAll_vars, addVars_vars]; exact ⟨fun h => .inl h.1, fun h => ⟨h.resolve_right hz, hz⟩⟩
    · simp only [paOf, hpf.parents z hz]
  · have hpm := List.mem_map_of_mem (f := (·.fvarId)) hp
    have hpa : paOf (paramsCtx ctx ps).derivedValMap p.fvarId = [] := by
      simp [paOf, hpf.parents_ps _ hpm]
    split
    · rename_i hbor
      have hb2 : (addVars Lb ps.toList).borrows.contains p.fvarId = true := by
        rw [addVars_borrows]; exact hLb.uc _ (hpf.uc_ps p hp hbor hpr)
      exact ⟨rfl, hb2, (ownCount_of_borrows hb2).symm, rfl, hpa⟩
    · rename_i hbor
      have hnb : Lb.borrows.contains p.fvarId = false := by
        rcases Bool.eq_false_or_eq_true (Lb.borrows.contains p.fvarId) with hb3 | hb3
        · exfalso
          rcases hLb.borrowable _ hb3 with hu | ⟨q, hq⟩
          · rcases hpf.uc _ hu with hu | ⟨q, hq, hqe, hqb, -⟩
            · obtain ⟨-, -, i, hi, -⟩ := h.uc _ hu; rw [hfr p hp] at hi; cases hi
            · rw [List.eq_of_nodup_map hnd hq hp hqe] at hqb; exact hbor hqb
          · have := (hb'.dm_child q _ hq).2.1
            rw [hpf.parents_ps _ hpm] at this
            simp at this
        · exact hb3
      refine ⟨rfl, by rw [addVars_borrows, hnb]; simp, by omega, ?_, by simp⟩
      exact ownCount_eq ((addVars_vars _ _ _).2 (.inr hpm)) (by rw [addVars_borrows, hnb])

/-! ## Join point parent borrowing -/

/-- Every alternative of `alts` is `let d := oproj _ parent; jmp j #[d]` with `d` not a reset target. -/
def JoinAltsOk (ctx : Context) (j parent : FVarId) (alts : List (Alt .impure)) : Prop :=
  ∀ alt ∈ alts,
    ∃ (d : LetDecl .impure) (idx : Nat) (h : _),
      alt.getCode = .let d (.jmp j #[.fvar d.fvarId])
        ∧ d.value = .oproj idx parent h
        ∧ ctx.resetTargets.contains d.fvarId = false

private theorem addJoinParent_loop (ctx : Context) (j : FVarId)
    (f : Alt .impure → Option Context × Option FVarId → Id (ForInStep (Option Context × Option FVarId)))
    (hf : ∀ alt acc,
      (f alt (none, acc) : ForInStep (Option Context × Option FVarId))
          = ForInStep.done (some ctx, acc)
        ∨ ∃ parent,
            (f alt (none, acc) : ForInStep (Option Context × Option FVarId))
              = ForInStep.yield (none, some parent)
            ∧ (∀ prev, acc = some prev → prev = parent)
            ∧ ∃ (d : LetDecl .impure) (idx : Nat) (h : _),
                alt.getCode = .let d (.jmp j #[.fvar d.fvarId])
                  ∧ d.value = .oproj idx parent h
                  ∧ ctx.resetTargets.contains d.fvarId = false)
    (alts : List (Alt .impure)) (acc : Option FVarId)
    : let res : Option Context × Option FVarId := forIn (m := Id) alts (none, acc) f
      res.1 = some ctx
        ∨ (res.1 = none ∧ res.2 = none ∧ alts = [] ∧ acc = none)
        ∨ (res.1 = none ∧ ∃ parent, res.2 = some parent
            ∧ (∀ prev, acc = some prev → prev = parent)
            ∧ (acc = none → alts ≠ [])
            ∧ JoinAltsOk ctx j parent alts) := by
  induction alts generalizing acc with
  | nil =>
    cases acc with
    | none => exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | some prev =>
      exact Or.inr (Or.inr ⟨rfl, prev, rfl, (fun _ h => (Option.some.inj h).symm),
        (fun h => by cases h), (fun _ h => by cases h)⟩)
  | cons alt alts ih =>
    intro res
    have hcons : res =
        match (f alt (none, acc) : ForInStep (Option Context × Option FVarId)) with
        | ForInStep.done b => b
        | ForInStep.yield b => forIn (m := Id) alts b f := by
      show forIn (m := Id) (alt :: alts) (none, acc) f = _
      rw [List.forIn_cons]
      dsimp only [bind, pure, Id.run]
      cases (f alt (none, acc) : ForInStep (Option Context × Option FVarId)) <;> rfl
    rcases hf alt acc with hstep | ⟨parent, hstep, hacc, halt⟩
    · rw [hcons, hstep]; exact Or.inl rfl
    · rw [hcons, hstep]
      dsimp only
      rcases ih (some parent) with h | h | ⟨h1, p', h2, h3, -, h4⟩
      · exact Or.inl h
      · cases h.2.2.2
      · have hpp := h3 parent rfl
        subst hpp
        refine Or.inr (Or.inr ⟨h1, parent, h2, hacc, (fun _ => List.cons_ne_nil _ _), fun a ha => ?_⟩)
        rcases List.mem_cons.1 ha with rfl | ha
        · exact halt
        · exact h4 a ha

private theorem forIn_id_congr {α β : Type} (l : List α) (init : β)
    (f g : α → β → Id (ForInStep β)) (h : ∀ a b, f a b = g a b)
    : forIn (m := Id) l init f = forIn (m := Id) l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons, h a init]
    dsimp only [bind, pure]
    cases (g a init : ForInStep β) with
    | done _ => rfl
    | yield b => exact ih b

private def joinStepClean (ctx : Context) (j : FVarId) (alt : Alt .impure)
    (s : Option Context × Option FVarId) : Id (ForInStep (Option Context × Option FVarId)) :=
  match alt.getCode with
  | .let d (.jmp jp args) =>
    match args.toList with
    | [.fvar arg] =>
      match d.value with
      | .oproj _ parent _ =>
        if jp != j || arg != d.fvarId || ctx.resetTargets.contains arg then
          pure (ForInStep.done (some ctx, s.2))
        else
          match s.2 with
          | some prev =>
            if prev != parent then pure (ForInStep.done (some ctx, s.2))
            else pure (ForInStep.yield (none, some parent))
          | none => pure (ForInStep.yield (none, some parent))
      | _ => pure (ForInStep.done (some ctx, s.2))
    | _ => pure (ForInStep.done (some ctx, s.2))
  | _ => pure (ForInStep.done (some ctx, s.2))

private theorem joinStepClean_spec (ctx : Context) (j : FVarId) (alt : Alt .impure)
    (acc : Option FVarId)
    : (joinStepClean ctx j alt (none, acc) : ForInStep (Option Context × Option FVarId))
          = ForInStep.done (some ctx, acc)
        ∨ ∃ parent,
            (joinStepClean ctx j alt (none, acc) : ForInStep (Option Context × Option FVarId))
              = ForInStep.yield (none, some parent)
            ∧ (∀ prev, acc = some prev → prev = parent)
            ∧ ∃ (d : LetDecl .impure) (idx : Nat) (h : _),
                alt.getCode = .let d (.jmp j #[.fvar d.fvarId])
                  ∧ d.value = .oproj idx parent h
                  ∧ ctx.resetTargets.contains d.fvarId = false := by
  unfold joinStepClean
  cases hc : alt.getCode with
  | «let» d k' =>
    dsimp only
    cases hk' : k' with
    | jmp jp args =>
      dsimp only
      cases hargs : args with
      | mk al =>
        cases al with
        | nil => exact Or.inl rfl
        | cons a al =>
          cases al with
          | cons _ _ => cases a <;> exact Or.inl rfl
          | nil =>
            cases ha : a with
            | fvar arg =>
              dsimp only
              cases hv : d.value with
              | oproj idx parent hh =>
                dsimp only
                by_cases hcond : (jp != j || arg != d.fvarId || ctx.resetTargets.contains arg) = true
                · rw [ite_eq_left hcond]; exact Or.inl rfl
                · rw [ite_eq_right hcond]
                  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not,
                    Bool.not_eq_true] at hcond
                  obtain ⟨⟨rfl, rfl⟩, hrt'⟩ := hcond
                  cases acc with
                  | none =>
                    exact Or.inr ⟨parent, rfl, (fun _ h => by cases h), d, idx, hh,
                      rfl, hv, hrt'⟩
                  | some prev =>
                    dsimp only
                    by_cases hne : (prev != parent) = true
                    · rw [ite_eq_left hne]; exact Or.inl rfl
                    · rw [ite_eq_right hne]
                      have hpe : prev = parent := by simpa [bne_iff_ne] using hne
                      exact Or.inr ⟨parent, rfl,
                        (fun _ h => Option.some.inj h ▸ hpe), d, idx, hh,
                        rfl, hv, hrt'⟩
              | _ => exact Or.inl rfl
            | _ => dsimp only; exact Or.inl rfl
    | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

private theorem addJoinParent_single (ctx : Context) (decl : FunDecl .impure) (k : Code .impure)
    (p : Param .impure) (hps : decl.params = #[p])
    : ctx.addJoinParent decl k =
      if p.borrow || !p.type.isPossibleRef || ctx.resetTargets.contains p.fvarId then
        ctx
      else
        match k with
        | .cases c =>
          let res : Option Context × Option FVarId :=
            forIn (m := Id) c.alts.toList (none, none) (joinStepClean ctx decl.fvarId)
          match res.1 with
          | some r => r
          | none =>
            match res.2 with
            | some parent =>
              if ctx.derivedValMap.contains parent then
                ctx.addDerivedValue #[parent] p.fvarId
              else ctx
            | none => ctx
        | _ => ctx := by
  rcases decl with ⟨j, bn, ps, ty, b⟩
  dsimp only at hps ⊢
  subst hps
  unfold Context.addJoinParent
  change Id.run (if (p.borrow || !p.type.isPossibleRef || ctx.resetTargets.contains p.fvarId) = true then
      (pure ctx : Id Context)
    else _) = _
  split
  · rfl
  · cases k with
    | cases c =>
      rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
      have hstep : ∀ (r₁ r₂ : Id (Option Context × Option FVarId))
          (k₁ k₂ : Option Context × Option FVarId → Id Context),
          r₁ = r₂ → (∀ x, Id.run (k₁ x) = Id.run (k₂ x)) →
          Id.run (r₁ >>= k₁) = Id.run (r₂ >>= k₂) := by
        rintro _ _ k₁ k₂ rfl hk; exact hk _
      refine hstep _ (forIn (m := Id) alts (none, none) (joinStepClean ctx j)) _
        (fun res => pure (match res.1 with
          | some r => r
          | none =>
            match res.2 with
            | some parent =>
              if ctx.derivedValMap.contains parent then ctx.addDerivedValue #[parent] p.fvarId
              else ctx
            | none => ctx)) ?_ ?_
      · rw [show (Cases.mk tn rt discr { toList := alts }).alts = Array.mk alts from rfl,
          List.forIn_toArray]
        refine forIn_id_congr alts (none, none) _ (joinStepClean ctx j) fun alt s => ?_
        unfold joinStepClean
        cases hc : alt.getCode with
        | «let» d k' =>
          cases hk' : k' with
          | jmp jp args =>
            cases hargs : args with
            | mk al =>
              cases al with
              | nil => rfl
              | cons a al =>
                cases al with
                | cons b al =>
                  unfold Context.addJoinParent.match_6
                  dsimp only [Context.addJoinParent._sparseCasesOn_6,
                    Context.addJoinParent._sparseCasesOn_7]
                  split
                  · rename_i hsz
                    simp at hsz
                  · cases a <;> rfl
                | nil =>
                  cases ha : a with
                  | fvar arg =>
                    rcases d with ⟨dfv, dbn, dty, dv⟩
                    cases dv <;> cases s.2 <;> rfl
                  | _ => rfl
          | _ => rfl
        | _ => rfl
      · rintro ⟨r1, r2⟩; cases r1 <;> cases r2 <;> rfl
    | _ => rfl

theorem addJoinParent_cases (ctx : Context) (decl : FunDecl .impure) (k : Code .impure)
    : ctx.addJoinParent decl k = ctx
      ∨ ∃ (p : Param .impure) (c : Cases .impure) (parent : FVarId),
          decl.params = #[p]
            ∧ p.borrow = false
            ∧ p.type.isPossibleRef = true
            ∧ ctx.resetTargets.contains p.fvarId = false
            ∧ k = .cases c
            ∧ c.alts.toList ≠ []
            ∧ JoinAltsOk ctx decl.fvarId parent c.alts.toList
            ∧ parent ∈ ctx.derivedValMap
            ∧ ctx.addJoinParent decl k = ctx.addDerivedValue #[parent] p.fvarId := by
  cases hps : decl.params with
  | mk l =>
    cases l with
    | nil =>
      left
      unfold Context.addJoinParent
      rw [hps]
      rfl
    | cons p l =>
      cases l with
      | cons q l =>
        left
        unfold Context.addJoinParent
        rw [hps]
        rfl
      | nil =>
        rw [addJoinParent_single ctx decl k p hps]
        by_cases hbad : (p.borrow || !p.type.isPossibleRef || ctx.resetTargets.contains p.fvarId) = true
        · rw [ite_eq_left hbad]; exact Or.inl rfl
        · rw [ite_eq_right hbad]
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
            Bool.not_eq_false] at hbad
          obtain ⟨⟨hpb, hpr⟩, hrt⟩ := hbad
          cases hk : k with
          | cases c =>
            dsimp only
            have hloop := addJoinParent_loop ctx decl.fvarId (joinStepClean ctx decl.fvarId)
              (joinStepClean_spec ctx decl.fvarId) c.alts.toList none
            generalize (forIn (m := Id) c.alts.toList (none, none) (joinStepClean ctx decl.fvarId)) = res at hloop ⊢
            rcases res with ⟨r1, r2⟩
            dsimp only at hloop ⊢
            rcases hloop with rfl | ⟨rfl, rfl, -, -⟩ | ⟨rfl, parent, rfl, -, hne, hok⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · dsimp only
              by_cases hmem : ctx.derivedValMap.contains parent = true
              · rw [ite_eq_left hmem]
                have hmem' : parent ∈ ctx.derivedValMap := by
                  rwa [Std.TreeMap.contains_iff_mem] at hmem
                exact Or.inr ⟨p, c, parent, rfl, hpb, hpr, hrt, rfl, hne rfl, hok, hmem', rfl⟩
              · rw [ite_eq_right hmem]; exact Or.inl rfl
          | _ => exact Or.inl rfl

theorem addJoinParent_fields (ctx : Context) (decl : FunDecl .impure) (k : Code .impure)
    : (ctx.addJoinParent decl k).varMap = ctx.varMap
      ∧ (ctx.addJoinParent decl k).unconditionalBorrows = ctx.unconditionalBorrows
      ∧ (ctx.addJoinParent decl k).jpLiveVarMap = ctx.jpLiveVarMap
      ∧ (ctx.addJoinParent decl k).resetTargets = ctx.resetTargets := by
  rcases addJoinParent_cases ctx decl k with h | ⟨p, c, parent, -, -, -, -, -, -, -, -, h⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h]; exact addDerivedValue_fields ctx #[parent] p.fvarId

theorem jpBodyCtx_fields (ctx : Context) (decl : FunDecl .impure) (k : Code .impure)
    : (jpBodyCtx ctx decl k).varMap = (paramsCtx ctx decl.params).varMap
      ∧ (jpBodyCtx ctx decl k).unconditionalBorrows = (paramsCtx ctx decl.params).unconditionalBorrows
      ∧ (jpBodyCtx ctx decl k).jpLiveVarMap = (paramsCtx ctx decl.params).jpLiveVarMap
      ∧ (jpBodyCtx ctx decl k).resetTargets = (paramsCtx ctx decl.params).resetTargets :=
  addJoinParent_fields (paramsCtx ctx decl.params) decl k

theorem addDecForDeadParamsF_jpParamsF
    (ctx : Context) (ps : Array (Param .impure)) (k : Code .impure) (L : LiveVars)
    : addDecForDeadParamsF ctx (jpParamsF ps L) k L = addDecForDeadParamsF ctx ps k L := by
  unfold jpParamsF
  cases ps with
  | mk l =>
    cases l with
    | nil => rfl
    | cons p l =>
      cases l with
      | nil =>
        dsimp only
        split <;> rfl
      | cons _ _ => rfl

/--
Binding a single non-borrowed reference parameter `p` with a join parent `parent` preserves
`CtxInv`, and adds `p` as a child of `parent` in the derived value tree.
-/
theorem CtxInv.jpBodyCtx_parent
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none) (hpb : p.borrow = false)
    (hpr : p.type.isPossibleRef = true) (hR : ¬ R p.fvarId)
    {parent : FVarId} (hparK : ∃ ip, K parent = some ip ∧ ¬ IsIgnoredTy ip.ty ∧ ip.kind ≠ .token)
    (hparD : parent ∈ ctx.derivedValMap)
    : let ctxb := (paramCtx ctx p).addDerivedValue #[parent] p.fvarId
      CtxInv R ctxb (K.bindParams [p])
        ∧ (∀ z, z ∈ ctxb.derivedValMap ↔ z = p.fvarId ∨ z ∈ ctx.derivedValMap)
        ∧ parentsOf ctxb.derivedValMap p.fvarId = #[parent]
        ∧ (∀ z, z ≠ p.fvarId → parentsOf ctxb.derivedValMap z = parentsOf ctx.derivedValMap z)
        ∧ childrenOf ctxb.derivedValMap p.fvarId = []
        ∧ (∀ z y,
          y ∈ childrenOf ctxb.derivedValMap z
            ↔ y ∈ childrenOf ctx.derivedValMap z ∨ (y = p.fvarId ∧ z = parent))
        ∧ ctxb.unconditionalBorrows = ctx.unconditionalBorrows
        ∧ ctxb.jpLiveVarMap = ctx.jpLiveVarMap
        ∧ ctxb.resetTargets = ctx.resetTargets := by
  intro ctxb
  obtain ⟨ip, hip, hni, hnt⟩ := hparK
  have hne : parent ≠ p.fvarId := ne_of_some hp hip
  have hxD := h.not_key hp
  have hrt : ctx.resetTargets.contains p.fvarId = false := by
    cases hr : ctx.resetTargets.contains p.fvarId
    · rfl
    · exact absurd ((h.resetTargets p.fvarId).1 hr) hR
  have hpc : paramCtx ctx p =
      ({ ctx with idx := ctx.idx + 1, varMap := ctx.varMap.insert p.fvarId (paramVI ctx p) }
        : Context).addDerivedValue #[] p.fvarId := by
    unfold paramCtx; simp [hpb, paramVI]
  obtain ⟨hmem1, hpx1, hpz1, hcx1, hcz1⟩ :=
    addDerivedValue_derived
      { ctx with idx := ctx.idx + 1, varMap := ctx.varMap.insert p.fvarId (paramVI ctx p) }
      #[] p.fvarId hxD (by simp)
  have hf1 := addDerivedValue_fields
    { ctx with idx := ctx.idx + 1, varMap := ctx.varMap.insert p.fvarId (paramVI ctx p) }
    #[] p.fvarId
  obtain ⟨hmem2, hpx2, hpz2, hcx2, hcz2⟩ :=
    addDerivedValue_derived_any (paramCtx ctx p) #[parent] p.fvarId
      (by simp [Ne.symm hne])
  have hf2 := addDerivedValue_fields (paramCtx ctx p) #[parent] p.fvarId
  have hR' : ctxb.resetTargets = ctx.resetTargets := by rw [hf2.2.2.2, hpc, hf1.2.2.2]
  have hvm' : ctxb.varMap = ctx.varMap.insert p.fvarId (paramVI ctx p) := by
    rw [hf2.1, hpc, hf1.1]
  have huc' : ctxb.unconditionalBorrows = ctx.unconditionalBorrows := by
    rw [hf2.2.1, hpc, hf1.2.1]
  have hjp' : ctxb.jpLiveVarMap = ctx.jpLiveVarMap := by
    rw [hf2.2.2.1, hpc, hf1.2.2.1]
  have hmem : ∀ z, z ∈ ctxb.derivedValMap ↔ z = p.fvarId ∨ z ∈ ctx.derivedValMap := by
    intro z; rw [hmem2, hpc, hmem1]; grind
  have hpz : ∀ z, z ≠ p.fvarId → parentsOf ctxb.derivedValMap z = parentsOf ctx.derivedValMap z := by
    intro z hz; rw [hpz2 z hz, hpc, hpz1 z hz]
  have hcz : ∀ z, z ≠ p.fvarId → ∀ y,
      y ∈ childrenOf ctxb.derivedValMap z
        ↔ y ∈ childrenOf ctx.derivedValMap z ∨ (y = p.fvarId ∧ z = parent) := by
    intro z hz y
    rw [show ctxb.derivedValMap = ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId).derivedValMap from rfl]
    rw [hcz2 z hz y, hpc, hcz1 z hz y, hf1.2.2.2]
    simp only [Array.not_mem_empty, false_and, and_false, or_false, hrt, hmem1]
    constructor
    · rintro (hy | ⟨rfl, -, hzp, -⟩)
      · exact .inl hy
      · simp only [Array.mem_def, List.mem_singleton] at hzp
        exact .inr ⟨rfl, hzp⟩
    · rintro (hy | ⟨rfl, rfl⟩)
      · exact .inl hy
      · exact .inr ⟨rfl, trivial, by simp, .inr hparD⟩
  have hcz_all : ∀ z y,
      y ∈ childrenOf ctxb.derivedValMap z
        ↔ y ∈ childrenOf ctx.derivedValMap z ∨ (y = p.fvarId ∧ z = parent) := by
    intro z y
    by_cases hz : z = p.fvarId
    · subst hz
      rw [hcx2]
      have hnone : ctx.derivedValMap.get? p.fvarId = none :=
        Option.not_isSome_iff_eq_none.1 fun h' => hxD ((dm_mem_iff _ _).2 h')
      rw [childrenOf_eq, hnone]
      simp [Ne.symm hne]
    · exact hcz z hz y
  have hinv : CtxInv R ctxb (K.bindParams [p]) := by
    simp only [KCtx.bindParams]
    refine CtxInv.extend (ctx' := ctxb) (hasEntry := True) (isRoot := False)
      (qs := #[parent]) (vi := paramVI ctx p) h hK hp hR'
      (fun z => by rw [hvm']; exact varMap_get?_insert _ _ _ _)
      (fun z => by rw [huc']; simp)
      (fun z => by rw [hmem]; simp)
      hpx2 hpz hcx2
      (fun z hz y => by
        rw [hcz z hz y]
        constructor
        · rintro (hy | ⟨rfl, rfl⟩)
          · exact .inl hy
          · exact .inr ⟨rfl, trivial, hR, by simp, hparD⟩
        · rintro (hy | ⟨rfl, -, -, hzp, -⟩)
          · exact .inl hy
          · simp only [Array.mem_def, List.mem_singleton] at hzp
            exact .inr ⟨rfl, hzp⟩)
      (fun q hq => by
        simp only [Array.mem_def, List.mem_singleton] at hq
        exact hq ▸ ⟨ip, hip, hni, hnt⟩)
      (fun _ => by simp [hpr])
      (fun _ _ _ => hpr)
      (fun h => h.elim)
      (fun _ hu => by simp [hpb] at hu)
      (fun h' => by simp [hpr] at h')
      ⟨(by simp [paramVI, hpr]), (fun hd => .inl (isDefiniteRef_object hd)),
        (fun hn => by simp [hpr] at hn), (fun h' => by cases h'), (fun _ hc => by cases hc),
        (fun ht => by simp [hpr] at ht)⟩
  exact ⟨hinv, hmem, hpx2, hpz, hcx2, hcz_all, huc', hjp', hR'⟩

theorem body_typed_jp_parent
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none) (hpb : p.borrow = false)
    (hpr : p.type.isPossibleRef = true) (hR : ¬ R p.fvarId)
    {parent : FVarId} (hparK : ∃ ip, K parent = some ip ∧ ¬ IsIgnoredTy ip.ty ∧ ip.kind ≠ .token)
    (hparD : parent ∈ ctx.derivedValMap)
    {Lb : LiveVars} {b' : Code .impure}
    (hLb : LOk ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId) (K.bindParams [p]) Lb)
    (hb : RcTyped S retTy rl? J
      (canon (K.bindParams [p]) (fun _ => False) Lb
        ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId).derivedValMap) b')
    : let ctxb := (paramCtx ctx p).addDerivedValue #[parent] p.fvarId
      let ps' := jpParamsF #[p] Lb
      let backs : FVarId → List FVarId :=
        fun x => if x = p.fvarId && Lb.borrows.contains p.fvarId then [parent] else []
      RcTyped S retTy rl? J
        ((canon K (fun _ => False) (addDecForDeadParamsF ctxb ps' b' Lb).2
          ctx.derivedValMap).bindParams backs ps'.toList)
        (addDecForDeadParamsF ctxb ps' b' Lb).1 := by
  intro ctxb ps' backs
  obtain ⟨hinv, -, hpx, hpz, -, -, -, -, -⟩ :=
    CtxInv.jpBodyCtx_parent h hK hp hpb hpr hR hparK hparD
  have hKb : KOk (K.bindParams [p]) := by
    simp only [KCtx.bindParams]; exact hK.bindParam _ _ _
  rw [addDecForDeadParamsF_jpParamsF ctxb #[p] b' Lb, addDecForDeadParamsF_eq, deadSteps_snd]
  have hsome : ∀ q ∈ [p], (K.bindParams [p] q.fvarId).isSome := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    simp [KCtx.bindParams, KCtx.bind_self]
  have ht :=
    deadSteps_typed hinv hKb [p] b' Lb Lb (by simp)
      (fun _ _ => ⟨rfl, rfl⟩) hsome hLb.closed hLb.uc hb
  unfold canon at ht ⊢
  cases hbor : Lb.borrows.contains p.fvarId with
  | false =>
    have hps' : ps' = #[p] := by simp [ps', jpParamsF, hpb, hbor]
    rw [hps']
    have hctx :
        (ctxOf K (fun _ => False) (fun x => (eraseAll Lb [p]).borrows.contains x = true)
            (ownCount (eraseAll Lb [p])) (paOf ctx.derivedValMap)).bindParams backs [p]
          = ctxOf (K.bindParams [p]) (fun _ => False)
            (fun x => (addVars Lb [p]).borrows.contains x = true)
            (ownCount (addVars Lb [p])) (paOf ctxb.derivedValMap) := by
      simp only [RcCtx.bindParams, KCtx.bindParams]
      rw [ctxOf_bind
        (X' := fun _ => False)
        (B' := fun x => (addVars Lb [p]).borrows.contains x = true)
        (n' := ownCount (addVars Lb [p]))
        (pa' := paOf ctxb.derivedValMap) (kind := .obj) (c := none) (u := p.borrow = true)
        hp
        (fun _ => by
          simp only [hpb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, by rw [addVars_borrows, hbor]; simp, by omega, ?_, by simp⟩
          exact ownCount_eq ((addVars_vars _ _ _).2 (by simp)) (by rw [addVars_borrows, hbor]))
        (fun z hz => by
          refine ⟨
            Iff.rfl,
            by rw [addVars_borrows, eraseAll_borrows]; simp [hz],
            ownCount_congr
              (by rw [addVars_vars, eraseAll_vars]; simp [hz])
              (by rw [addVars_borrows, eraseAll_borrows]; simp [hz]),
            by simp only [paOf, ctxb, hpz z hz]
          ⟩)]
    rw [hctx]; exact ht
  | true =>
    let p' : Param .impure := { p with borrow := true }
    have hps' : ps' = #[p'] := by simp [ps', jpParamsF, hpb, hbor, p']
    rw [hps']
    have hctx :
        (ctxOf K (fun _ => False) (fun x => (eraseAll Lb [p]).borrows.contains x = true)
            (ownCount (eraseAll Lb [p])) (paOf ctx.derivedValMap)).bindParams backs [p']
          = ctxOf (K.bindParams [p]) (fun _ => False)
            (fun x => (addVars Lb [p]).borrows.contains x = true)
            (ownCount (addVars Lb [p])) (paOf ctxb.derivedValMap) := by
      simp only [RcCtx.bindParams, KCtx.bindParams, p']
      rw [ctxOf_bind
        (X' := fun _ => False)
        (B' := fun x => (addVars Lb [p]).borrows.contains x = true)
        (n' := ownCount (addVars Lb [p]))
        (pa' := paOf ctxb.derivedValMap) (kind := .obj) (c := none) (u := p.borrow = true)
        hp
        (fun _ => by
          have hb2 : (addVars Lb [p]).borrows.contains p.fvarId = true := by
            rw [addVars_borrows]; exact hbor
          exact ⟨rfl, hb2, (ownCount_of_borrows hb2).symm, rfl, by
            simp [paOf, ctxb, hpx, backs, hbor]⟩)
        (fun z hz => by
          refine ⟨
            Iff.rfl,
            by rw [addVars_borrows, eraseAll_borrows]; simp [hz],
            ownCount_congr
              (by rw [addVars_vars, eraseAll_vars]; simp [hz])
              (by rw [addVars_borrows, eraseAll_borrows]; simp [hz]),
            by simp only [paOf, ctxb, hpz z hz]
          ⟩)]
    rw [hctx]; exact ht

theorem jpParamsF_eq_of_paramsCtx
    {R : FVarId → Prop} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {ps : Array (Param .impure)} (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    {Lb : LiveVars} (hLb : LOk (paramsCtx ctx ps) (K.bindParams ps.toList) Lb)
    : jpParamsF ps Lb = ps := by
  unfold jpParamsF
  cases ps with
  | mk l =>
    cases l with
    | nil => rfl
    | cons p l =>
      cases l with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        cases hpb : p.borrow with
        | true => simp
        | false =>
          have hnb : Lb.borrows.contains p.fvarId = false := by
            cases hbor : Lb.borrows.contains p.fvarId
            · rfl
            · exfalso
              have hpc : paramsCtx ctx #[p] = [p].foldl ExplicitRcModel.paramCtx ctx := rfl
              obtain ⟨-, hpf, -⟩ := CtxInv.bindParams [p] ctx K hnd hfr h hK
              rw [← hpc] at hpf
              have hpnone : K p.fvarId = none := hfr p (by simp)
              rcases hLb.borrowable p.fvarId hbor with hu | ⟨q, hq⟩
              · rcases hpf.uc p.fvarId hu with hu | ⟨q, hqm, hqe, hqb⟩
                · obtain ⟨j, hj, -⟩ := h.borrowable_ok hK (.inl hu)
                  rw [hpnone] at hj; cases hj
                · simp only [List.mem_singleton] at hqm
                  subst hqm; rw [hpb] at hqb; cases hqb.1
              · obtain ⟨j, hj, -⟩ := h.borrowable_ok hK (.inr ⟨q, (hpf.children q p.fvarId).1 hq⟩)
                rw [hpnone] at hj; cases hj
          simp [hnb]

end Lean.Compiler.LCNF.ExplicitRcModel
