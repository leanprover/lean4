module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jmp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.QSort
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jmp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.QSort
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `cases` case of the typing proof of `explicitRc`: the prolog of each alternative. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

theorem union_vars (L₁ L₂ : LiveVars) (z : FVarId)
    : (L₁.union L₂).vars.contains z = (L₁.vars.contains z || L₂.vars.contains z) := by
  simp [LiveVars.union, Std.HashSet.contains_union]

theorem union_borrows (L₁ L₂ : LiveVars) (z : FVarId)
    : (L₁.union L₂).borrows.contains z = (L₁.borrows.contains z || L₂.borrows.contains z) := by
  simp [LiveVars.union, Std.HashSet.contains_union]

theorem foldl_union {α : Type} (g : α → LiveVars) (z : FVarId)
    : ∀ (l : List α) (L : LiveVars),
      ((l.foldl (fun acc p => acc.union (g p)) L).vars.contains z = true
          ↔ L.vars.contains z = true ∨ ∃ p ∈ l, (g p).vars.contains z = true)
        ∧ ((l.foldl (fun acc p => acc.union (g p)) L).borrows.contains z = true
          ↔ L.borrows.contains z = true ∨ ∃ p ∈ l, (g p).borrows.contains z = true)
  | [], L => by simp
  | a :: l, L => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_union g z l (L.union (g a))
    rw [h1, h2, union_vars, union_borrows]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    exact ⟨
      ⟨
        fun h => by rcases h with (h | h) | h <;> simp_all,
        fun h => by rcases h with h | h | h <;> simp_all
      ⟩,
      ⟨
        fun h => by rcases h with (h | h) | h <;> simp_all,
        fun h => by rcases h with h | h | h <;> simp_all
      ⟩
    ⟩

section

variable {K : KCtx} {d : FVarId} {c : CtorInfo}

theorem refine_self {i : KInfo} (hd : K d = some i)
    : K.refine d c d
      = some
        (if i.kind = .nonref then
           i
         else {
           i with
           kind := if c.isRef then i.kind else .nonref
           ctor? := i.ctor?.or (some c)
         }) := by
  unfold KCtx.refine
  rw [hd]
  dsimp only
  cases hk : i.kind <;> simp [KCtx.set, hd]

theorem refine_none (hd : K d = none) : K.refine d c = K := by unfold KCtx.refine; rw [hd]

theorem refine_some {z : FVarId} {i : KInfo} (hz : K z = some i)
    : ∃ i',
      K.refine d c z = some i' ∧ i'.ty = i.ty ∧ i'.unowned = i.unowned
        ∧ (i'.kind = i.kind ∨ (i'.kind = .nonref ∧ z = d)) ∧ (z ≠ d → i' = i) := by
  by_cases hzd : z = d
  · subst hzd
    rw [refine_self hz]
    split
    · exact ⟨i, rfl, rfl, rfl, .inl rfl, fun h => absurd rfl h⟩
    · grind
  · exact ⟨i, by rw [KCtx.refine_ne _ hzd, hz], rfl, rfl, .inl rfl, fun _ => rfl⟩

theorem refine_some' {z : FVarId} {i' : KInfo} (hz : K.refine d c z = some i')
    : ∃ i,
      K z = some i ∧ i'.ty = i.ty ∧ i'.unowned = i.unowned
        ∧ (i'.kind = i.kind ∨ (i'.kind = .nonref ∧ z = d)) := by
  cases hk : K z with
  | none =>
    by_cases hzd : z = d
    · subst hzd; rw [refine_none hk, hk] at hz; cases hz
    · rw [KCtx.refine_ne _ hzd, hk] at hz; cases hz
  | some i =>
    obtain ⟨i'', h1, h2, h3, h4, -⟩ := refine_some (d := d) (c := c) hk
    rw [hz] at h1
    cases h1
    exact ⟨i, rfl, h2, h3, h4⟩

theorem refine_isSome {z : FVarId} : (K.refine d c z).isSome = (K z).isSome := by
  cases hk : K z with
  | none =>
    by_cases hzd : z = d
    · subst hzd; rw [refine_none hk, hk]
    · rw [KCtx.refine_ne _ hzd, hk]
  | some i =>
    obtain ⟨i', h1, -⟩ := refine_some (d := d) (c := c) hk
    rw [h1]
    rfl

theorem KOk.refine (hK : KOk K) : KOk (K.refine d c) where
  possRef z i hz hk := by
    obtain ⟨i₀, h0, hty, -, hkind⟩ := refine_some' hz
    rcases hkind with hkind | ⟨hkind, -⟩
    · rw [hty]; exact hK.possRef z i₀ h0 (hkind ▸ hk)
    · exact absurd hkind hk
  token z i hz hk := by
    obtain ⟨i₀, h0, hty, -, hkind⟩ := refine_some' hz
    rcases hkind with hkind | ⟨hkind, -⟩
    · rw [hty]; exact hK.token z i₀ h0 (hkind ▸ hk)
    · rw [hk] at hkind; cases hkind
  unowned z i hz hu := by
    obtain ⟨i₀, h0, -, hun, hkind⟩ := refine_some' hz
    rcases hkind with hkind | ⟨hkind, -⟩
    · rw [hkind]; exact hK.unowned z i₀ h0 (hun ▸ hu)
    · rw [hkind]; simp

def altVI (c : CtorInfo) (idx : Nat) (info : VarInfo) : VarInfo := {
  info with
  isPossibleRef := c.isRef
  isDefiniteRef := c.isRef
  idx
  ctorInfo := some c
}

theorem ctorAltCtx_get? (ctx : Context) (d z : FVarId) (c : CtorInfo)
    : (ctorAltCtx ctx d c).varMap.get? z
      = if z = d then (ctx.varMap.get? d).map (altVI c (ctx.idx + 1)) else ctx.varMap.get? z := by
  cases hd : ctx.varMap.get? d with
  | none =>
    simp only [ctorAltCtx, hd]
    split
    · subst_vars; simp [hd]
    · rfl
  | some info =>
    simp only [ctorAltCtx, hd, varMap_get?_insert]
    split <;> simp_all [altVI]

theorem CtxInv.refine
    {R : FVarId → Prop} {ctx : Context} (h : CtxInv R ctx K)
    {i : KInfo}
    (hd : K d = some i) (hnt : i.kind ≠ .token) (hc : i.kind = .nonref → c.isRef = false)
    (hsh : ∀ c₀, i.ctor? = some c₀ → (c₀.size, c₀.usize, c₀.ssize) = (c.size, c.usize, c.ssize))
    : CtxInv R (ctorAltCtx ctx d c) (K.refine d c) where
  resetTargets := h.resetTargets
  vm z i' hz := by
    rw [ctorAltCtx_get?]
    by_cases hzd : z = d
    · subst hzd
      rw [refine_self hd] at hz
      obtain ⟨vi, hvi, hok⟩ := h.vm z i hd
      rw [ite_eq_left rfl, hvi]
      refine ⟨_, rfl, ?_⟩
      unfold altVI
      split at hz
      · rename_i hk
        cases hz
        have hc' := hc hk
        exact ⟨
          by simp [hc', hk],
          fun h' => by simp [hc'] at h',
          fun _ => by simp [hc'],
          fun hp => hok.persistent hp,
          fun c' _ h' => by simp [hc'] at h',
          fun ht => by rw [hk] at ht; cases ht
        ⟩
      · rename_i hk
        cases hz
        obtain ⟨c₀, hc₀, hr₀, hs₀⟩
            : ∃ c₀, i.ctor?.or (some c) = some c₀ ∧ c₀.isRef = c.isRef ∧ c₀.size = c.size := by
          cases e : i.ctor? with
          | none => exact ⟨c, rfl, rfl, rfl⟩
          | some c₀ =>
            have := hsh c₀ e
            simp only [Prod.mk.injEq] at this
            exact ⟨c₀, rfl, by simp [CtorInfo.isRef, this], this.1⟩
        simp only [hc₀]
        refine ⟨
          ?_,
          fun h' => .inr ⟨c₀, rfl, hr₀.trans h'⟩,
          fun hk' => ?_,
          fun hp => ?_,
          fun c' hc' hp => ?_,
          fun ht => ?_
        ⟩
        · cases hr : c.isRef <;> simp [hk]
        · cases hr : c.isRef <;> simp_all
        · rcases hok.persistent hp with hp' | hp'
          · grind
          · exact absurd hp' hk
        · grind
        · grind
    · rw [ite_eq_right hzd]
      rw [KCtx.refine_ne _ hzd] at hz
      exact h.vm z i' hz
  vm_dom z hz := by
    rw [refine_isSome]
    rw [ctorAltCtx_get?] at hz
    split at hz
    · grind
    · exact h.vm_dom z hz
  dm_keys z hz := by
    obtain ⟨i₀, h0, hnt0⟩ := h.dm_keys z hz
    obtain ⟨i', h1, -, -, hk, -⟩ := refine_some (d := d) (c := c) h0
    exact ⟨i', h1, by rcases hk with hk | ⟨hk, -⟩ <;> rw [hk] <;> simp [hnt0]⟩
  dm_parents z p hz hp := by
    obtain ⟨i₀, h0, hpr, hnt0⟩ := h.dm_parents z p hz hp
    obtain ⟨i', h1, hty, -, hk, -⟩ := refine_some (d := d) (c := c) h0
    exact ⟨i', h1, hty ▸ hpr, by rcases hk with hk | ⟨hk, -⟩ <;> rw [hk] <;> simp [hnt0]⟩
  dm_child := h.dm_child
  dm_child_ref p c' hc' := by
    obtain ⟨i₀, h0, hr⟩ := h.dm_child_ref p c' hc'
    obtain ⟨i', h1, hty, -⟩ := refine_some (d := d) (c := c) h0
    exact ⟨i', h1, hty ▸ hr⟩
  dm_par_child := h.dm_par_child
  ranked := h.ranked
  uc r hr := by
    obtain ⟨h1, h2, i₀, h0, hu⟩ := h.uc r hr
    obtain ⟨i', h1', hty, hun, -⟩ := refine_some (d := d) (c := c) h0
    refine ⟨fun ⟨j, hj, hp⟩ => h1 ?_, h2, i', h1', hun ▸ hu⟩
    obtain ⟨j₀, hj0, hty', -⟩ := refine_some' hj
    exact ⟨j₀, hj0, hty' ▸ hp⟩
  pers z i' hz hk := by
    obtain ⟨i₀, h0, -, -, hkind⟩ := refine_some' hz
    rcases hkind with hkind | ⟨hkind, -⟩
    · exact h.pers z i₀ h0 (hkind ▸ hk)
    · rw [hk] at hkind; cases hkind
  unowned z i' hz hu hp := by
    obtain ⟨i₀, h0, hty, hun, -⟩ := refine_some' hz
    rcases h.unowned z i₀ h0 (hun ▸ hu) (hty ▸ hp) with h1 | ⟨h1, h2, h3, h4⟩
    · exact .inl h1
    · refine .inr ⟨h1, h2, h3, fun p hp' => ?_⟩
      obtain ⟨⟨j, hj, hju, hpj⟩, hc'⟩ := h4 p hp'
      obtain ⟨j', hj', hty', hun', -⟩ := refine_some (d := d) (c := c) hj
      exact ⟨⟨j', hj', hun' ▸ hju, hty' ▸ hpj⟩, hc'⟩

theorem JInv.refine
    {ctx : Context} {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx}
    {jpp : FVarId → Array (Param .impure)} (hJ : JInv ctx K E JK J jpp)
    {i : KInfo} (hd : K d = some i) (hnt : i.kind ≠ .token)
    : JInv (ctorAltCtx ctx d c) (K.refine d c) E JK J jpp := by
  intro j
  have := hJ j
  split
  · rename_i hj; simp only [hj] at this; exact this
  · rename_i jp hj
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := this
    refine ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, fun z ij hz => ?_, h7, h8, h9, h10, h11⟩
    obtain ⟨i', hi', hty, hun, hkind, hc⟩ := h6 z ij hz
    by_cases hzd : z = d
    · subst hzd
      rw [hd] at hi'
      cases hi'
      rw [refine_self hd]
      split
      · exact ⟨i, rfl, hty, hun, hkind, hc⟩
      · rename_i hkn
        refine ⟨_, rfl, hty, hun, ?_, ?_⟩
        · simp only
          split
          · exact hkind
          · right
            refine ⟨rfl, ?_⟩
            rcases hkind with hk | ⟨hk, -⟩
            · rw [← hk]
              cases h' : i.kind with
              | nonref => exact absurd h' hkn
              | token => exact absurd h' hnt
              | obj => exact .inl rfl
              | persistent => exact .inr rfl
            · exact absurd hk hkn
        · rcases hc with hc | hc
          · exact .inl hc
          · cases e : i.ctor? with
            | none => exact .inl (hc.symm.trans e)
            | some c₀ => exact .inr (by simp [← hc, e])
    · exact ⟨i', by rw [KCtx.refine_ne _ hzd]; exact hi', hty, hun, hkind, hc⟩

theorem EInv.refine {ctx : Context} {E : FVarId → Prop} (hE : EInv ctx K E)
    : EInv (ctorAltCtx ctx d c) (K.refine d c) E := fun z hz => by
  obtain ⟨h1, h2, h3, h4⟩ := hE z hz
  exact ⟨by rw [refine_isSome]; exact h1, h2, h3, h4⟩

theorem ctxOf_congrK
    {K₁ K₂ : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {z : FVarId}
    (h : K₁ z = K₂ z)
    : ctxOf K₁ X B n pa z = ctxOf K₂ X B n pa z := by
  unfold ctxOf; rw [h]

theorem refine_ctxOf
    {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId}
    (hd : ∀ i, K d = some i → i.kind ≠ .token ∧ (i.kind = .obj → B d ∨ 0 < n d))
    : (ctxOf K X B n pa).refine d c = ctxOf (K.refine d c) X B n pa := by
  cases hK : K d with
  | none =>
    rw [refine_none hK]
    unfold RcCtx.refine
    rw [ctxOf_none hK]
  | some i =>
    obtain ⟨hnt, hlive⟩ := hd i hK
    have hext
        : ∀ v : Option Sem.VarInfo,
          ctxOf (K.refine d c) X B n pa d = v
            → (ctxOf K X B n pa).set d v = ctxOf (K.refine d c) X B n pa := by
      intro v hv
      funext z
      simp only [RcCtx.set]
      by_cases hzd : z = d
      · rw [ite_eq_left hzd, hzd, hv]
      · rw [ite_eq_right hzd]; exact (ctxOf_congrK (KCtx.refine_ne _ hzd)).symm
    unfold RcCtx.refine
    cases hk : i.kind with
    | token => exact absurd hk hnt
    | nonref =>
      rw [ctxOf_nonref hK hk]
      dsimp only
      have : K.refine d c = K := by unfold KCtx.refine; rw [hK]; dsimp only; rw [hk]
      rw [this]
    | persistent =>
      rw [ctxOf_persistent hK hk]
      dsimp only
      refine hext _ ?_
      have hd'
          : K.refine d c d
            = some {
              i with
              kind := if c.isRef then i.kind else .nonref
              ctor? := i.ctor?.or (some c)
            } := by
        rw [refine_self hK, ite_eq_right (by rw [hk]; simp)]
      split
      · rename_i hr; rw [ctxOf_persistent hd' (by simp [hr, hk])]
      · rename_i hr; rw [ctxOf_nonref hd' (by simp [hr])]
    | obj =>
      have hd'
          : K.refine d c d
            = some {
              i with
              kind := if c.isRef then i.kind else .nonref
              ctor? := i.ctor?.or (some c)
            } := by
        rw [refine_self hK, ite_eq_right (by rw [hk]; simp)]
      by_cases hB : B d
      · rw [ctxOf_borrowed hK hk hB]
        dsimp only
        refine hext _ ?_
        split
        · rename_i hr; rw [ctxOf_borrowed hd' (by simp [hr, hk]) hB]
        · rename_i hr; rw [ctxOf_nonref hd' (by simp [hr])]
      · have hn := (hlive hk).resolve_left hB
        rw [ctxOf_owned hK hk hB hn]
        dsimp only
        refine hext _ ?_
        split
        · rename_i hr; rw [ctxOf_owned hd' (by simp [hr, hk]) hB hn]
        · rename_i hr; rw [ctxOf_nonref hd' (by simp [hr])]

theorem LOk.ofRefine
    {ctx : Context} {L : LiveVars} (hL : LOk (ctorAltCtx ctx d c) (K.refine d c) L)
    (hd : ∀ i, K d = some i → i.kind ≠ .token)
    : LOk ctx K L where
  scope z hz := by rw [← refine_isSome (d := d) (c := c)]; exact hL.scope z hz
  closed := hL.closed
  borrowable := hL.borrowable
  uc := hL.uc
  unowned z i hz hu hp := by
    obtain ⟨i', h1, hty, hun, -⟩ := refine_some (d := d) (c := c) hz
    exact hL.unowned z i' h1 (hun ▸ hu) (hty ▸ hp)
  noToken z i hb hz hk := by
    obtain ⟨i', h1, -, -, hkind, -⟩ := refine_some (d := d) (c := c) hz
    rcases hkind with hkind | ⟨-, rfl⟩
    · exact hL.noToken z i' hb h1 (hkind.trans hk)
    · exact hd i hz hk

theorem LOk.ofCover
    {ctx : Context} {α : Type} {l : List α} {g : α → LiveVars} {L : LiveVars}
    (hne : l ≠ []) (hl : ∀ p ∈ l, LOk ctx K (g p))
    (hv : ∀ z, L.vars.contains z = true ↔ ∃ p ∈ l, (g p).vars.contains z = true)
    (hb : ∀ z, L.borrows.contains z = true ↔ ∃ p ∈ l, (g p).borrows.contains z = true)
    : LOk ctx K L := by
  have hmem : ∀ z, L.Mem z ↔ ∃ p ∈ l, (g p).Mem z := fun z => by grind [LiveVars.Mem]
  refine ⟨
    fun z hz => ?_,
    fun z hz q hq => ?_,
    fun z hz => ?_,
    fun z hz => ?_,
    fun z i hz hu hpr => ?_,
    fun z i hz hkz => ?_
  ⟩
  · obtain ⟨p, hp, h⟩ := (hmem z).1 hz; exact (hl p hp).scope z h
  · obtain ⟨p, hp, h⟩ := (hb z).1 hz; exact (hmem q).2 ⟨p, hp, (hl p hp).closed z h q hq⟩
  · obtain ⟨p, hp, h⟩ := (hb z).1 hz; exact (hl p hp).borrowable z h
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hne
    exact (hb z).2 ⟨p, hp, (hl p hp).uc z hz⟩
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hne
    exact (hb z).2 ⟨p, hp, (hl p hp).unowned z i hz hu hpr⟩
  · obtain ⟨p, hp, h⟩ := (hb z).1 hz; exact (hl p hp).noToken z i h hkz

theorem rc_incList
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {ctx : Context} (h : InfoOk ctx K)
    (hK : KOk K)
    {B : FVarId → Prop} {pa : FVarId → List FVarId}
    : ∀ (l : List (FVarId × Nat)),
      (l.map Prod.fst).Nodup
        → ∀ (X : FVarId → Prop) (n : FVarId → Nat) (k : Code .impure),
          (∀ a ∈ l, ∃ i,
              K a.1 = some i ∧ i.kind ≠ .token ∧ (i.kind = .obj → B a.1 ∨ 0 < n a.1) ∧ i.IsObj)
            → RcTyped S retTy rl? J
              (ctxOf K
                (fun z => X z ∧ z ∉ l.map Prod.fst)
                B
                (fun z => n z + if z ∈ l.map Prod.fst then 1 else 0)
                pa)
              k
            → RcTyped S retTy rl? J (ctxOf K X B n pa) (l.foldl (fun k p => addIncF ctx p.1 k) k)
  | [], _, X, n, k, _, hk => by simpa using hk
  | a :: l, hnd, X, n, k, ha, hk => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine rc_incList h hK l hnd.2 X n _ (fun b hb => ha b (.tail _ hb)) ?_
    obtain ⟨i, hi, hnt, hobj, hio⟩ := ha a (.head _)
    refine rc_addIncF h hK hi hnt (fun hk' => ?_) hio ?_
    · grind
    · refine (ctxOf_congr fun z j _ => ?_) ▸ hk
      by_cases hz : z = a.1
      · subst hz
        refine ⟨fun _ => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => ?_⟩, fun _ => ?_⟩
        · simp [upd, hnd.1]
        · simp [hnd.1]
        · simp [upd, hnd.1]
      · refine ⟨fun _ => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => ?_⟩, fun _ => ?_⟩
        · simp [upd_ne _ _ hz, hz]
        · simp [hz]
        · simp [upd_ne _ _ hz, hz]

theorem rc_decList
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {ctx : Context} (h : CtxInv R ctx K)
    (hK : KOk K)
    {B : FVarId → Prop} {pa : FVarId → List FVarId} {n : FVarId → Nat} {T : FVarId → Prop}
    (hwf : ∀ (X S : FVarId → Prop) [DecidablePred S],
      (∀ z, S z → T z) → (ctxOf K X B (fun z => if S z then 0 else n z) pa).WF)
    : ∀ (l : List (FVarId × Nat)),
      (l.map Prod.fst).Nodup
        → ∀ (X : FVarId → Prop) (k : Code .impure),
          (∀ a ∈ l, T a.1)
            → (∀ a ∈ l, ∃ i,
              K a.1 = some i ∧ (ctx.varMap.get! a.1).isPossibleRef = true ∧ i.kind ≠ .persistent
                ∧ ¬ B a.1 ∧ n a.1 = 1)
            → RcTyped S retTy rl? J
              (ctxOf K
                (fun z => X z ∧ z ∉ l.map Prod.fst)
                B
                (fun z => if z ∈ l.map Prod.fst then 0 else n z)
                pa)
              k
            → RcTyped S retTy rl? J (ctxOf K X B n pa) (l.foldl (fun k p => addDecF ctx p.1 k) k)
  | [], _, X, k, _, _, hk => by simpa using hk
  | a :: l, hnd, X, k, hT, ha, hk => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine rc_decList h hK hwf l hnd.2 X _
      (fun b hb => hT b (.tail _ hb))
      (fun b hb => ha b (.tail _ hb))
      ?_
    obtain ⟨i, hi, hp, hkp, hB, hn⟩ := ha a (.head _)
    have hcongr
        : ctxOf K (upd (fun z => X z ∧ z ∉ l.map Prod.fst) a.1 False) B
            (upd (fun z => if z ∈ l.map Prod.fst then 0 else n z) a.1 0) pa
          = ctxOf K
            (fun z => X z ∧ z ∉ (a :: l).map Prod.fst)
            B
            (fun z => if z ∈ (a :: l).map Prod.fst then 0 else n z)
            pa := by
      refine ctxOf_congr fun z j _ => ?_
      by_cases hz : z = a.1
      · subst hz
        exact ⟨
          fun _ => ⟨Iff.rfl, by simp [upd], fun _ => rfl, fun _ _ => by simp [upd]⟩,
          fun _ => by simp [upd]
        ⟩
      · exact ⟨
          fun _ => ⟨
            Iff.rfl,
            by simp [upd_ne _ _ hz, hz],
            fun _ => rfl,
            fun _ _ => by simp [upd_ne _ _ hz, hz]
          ⟩,
          fun _ => by simp [upd_ne _ _ hz, hz]
        ⟩
    refine rc_addDecF h hK hi hp hkp (by simp [hnd.1, hn]) hB ?_ (by rw [hcongr]; exact hk)
    rw [hcongr]
    refine hwf
      (fun z => X z ∧ z ∉ (a :: l).map Prod.fst)
      (fun z => z ∈ (a :: l).map Prod.fst)
      fun z hz => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    exact hT b hb

theorem filterMap_fst (g : FVarId → Bool) (f : FVarId → Nat) (l : List FVarId)
    : (l.filterMap (fun x => if g x = true then some (x, f x) else none)).map Prod.fst
      = l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hg : g a = true <;> simp [hg, ih]

theorem nodup_vars (L : LiveVars) : L.vars.toList.Nodup := by grind [Std.HashSet.distinct_toList]

/-- The variables of a sorted prolog list. -/
theorem sorted_prolog
    {g : FVarId → Bool} {f : FVarId → Nat} {L : LiveVars} {lt : FVarId × Nat → FVarId × Nat → Bool}
    : let l :=
        ((L.vars.toList.filterMap (fun x =>
          if g x = true then some (x, f x) else none)).toArray.qsort lt).toList
      (l.map Prod.fst).Nodup ∧ ∀ z, z ∈ l.map Prod.fst ↔ L.vars.contains z = true ∧ g z = true := by
  intro l
  have hp
      : l.Perm (L.vars.toList.filterMap (fun x => if g x = true then some (x, f x) else none)) := by
    have :=
      qsort_perm
        (L.vars.toList.filterMap (fun x => if g x = true then some (x, f x) else none)).toArray lt
    rw [List.toList_toArray] at this
    exact this
  have hm := hp.map Prod.fst
  rw [filterMap_fst] at hm
  refine ⟨hm.nodup_iff.2 ((nodup_vars L).filter _), fun z => ?_⟩
  rw [hm.mem_iff, List.mem_filter, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]

def sortedProlog (ctx : Context) (L : LiveVars) (g : FVarId → Bool) : List (FVarId × Nat) :=
  ((L.vars.toList.filterMap (fun x =>
      if g x = true then some (x, (ctx.varMap.get! x).idx) else none)).toArray.qsort
    (fun p₁ p₂ => decide (p₁.2 < p₂.2))).toList

theorem addPrologF_eq (ctx : Context) (L La : LiveVars) (k : Code .impure)
    : addPrologF ctx L La k
      = (sortedProlog ctx L fun x =>
          La.vars.contains x && L.borrows.contains x && ! La.borrows.contains x).foldl
        (fun k p => addIncF ctx p.1 k)
        ((sortedProlog ctx L fun x =>
          ! La.vars.contains x && (ctx.varMap.get! x).isPossibleRef
            && ! L.borrows.contains x).foldl (fun k p => addDecF ctx p.1 k) k) := by
  unfold addPrologF prologDecs prologIncs sortedProlog
  simp only [← Array.foldl_toList]

theorem sortedProlog_spec (ctx : Context) (L : LiveVars) (g : FVarId → Bool)
    : ((sortedProlog ctx L g).map Prod.fst).Nodup
      ∧ ∀ z, z ∈ (sortedProlog ctx L g).map Prod.fst ↔ L.vars.contains z = true ∧ g z = true :=
  sorted_prolog

theorem prolog_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {ctx : Context} (h : CtxInv R ctx K)
    (hK : KOk K)
    {E : FVarId → Prop} {L La : LiveVars}
    (hLa : LOk ctx K La) (hvars : ∀ z, La.vars.contains z = true → L.vars.contains z = true)
    (hbor : ∀ z, La.borrows.contains z = true → L.borrows.contains z = true)
    (hLtok : ∀ z i, L.borrows.contains z = true → K z = some i → i.kind ≠ .token)
    (hLb : ∀ z,
      L.borrows.contains z = true
        → z ∈ ctx.unconditionalBorrows ∨ ∃ p, z ∈ childrenOf ctx.derivedValMap p)
    (hEb : ∀ z, E z → L.borrows.contains z = false) (hLs : ∀ z, L.Mem z → (K z).isSome)
    {k : Code .impure} (hk : RcTyped S retTy rl? J (canon K E La ctx.derivedValMap) k)
    : RcTyped S retTy rl? J
      (ctxOf K E (fun z => L.borrows.contains z = true) (ownCount L) (paOf ctx.derivedValMap))
      (addPrologF ctx L La k) := by
  obtain ⟨hndd, hmd⟩ :=
    sortedProlog_spec ctx L
      (fun x => ! La.vars.contains x && (ctx.varMap.get! x).isPossibleRef && ! L.borrows.contains x)
  obtain ⟨hndi, hmi⟩ :=
    sortedProlog_spec ctx L
      (fun x => La.vars.contains x && L.borrows.contains x && ! La.borrows.contains x)
  rw [addPrologF_eq]
  generalize sortedProlog ctx L
        (fun x => La.vars.contains x && L.borrows.contains x && ! La.borrows.contains x)
      = li
    at hndi hmi ⊢
  generalize sortedProlog ctx L (fun x =>
        ! La.vars.contains x && (ctx.varMap.get! x).isPossibleRef && ! L.borrows.contains x)
      = ld
    at hndd hmd ⊢
  have hmi'
      : ∀ z,
        z ∈ li.map Prod.fst
          ↔ L.vars.contains z = true ∧ La.vars.contains z = true ∧ L.borrows.contains z = true
            ∧ La.borrows.contains z = false := fun z => by
    rw [hmi]; simp [Bool.and_eq_true, and_assoc]
  have hmd'
      : ∀ z,
        z ∈ ld.map Prod.fst
          ↔ L.vars.contains z = true ∧ La.vars.contains z = false
            ∧ (ctx.varMap.get! z).isPossibleRef = true ∧ L.borrows.contains z = false := fun z => by
    rw [hmd]; simp [Bool.and_eq_true, and_assoc]
  have hEz : ∀ z, E z → z ∉ li.map Prod.fst := fun z hz hm => by
    have := ((hmi' z).1 hm).2.2.1; rw [hEb z hz] at this; cases this
  have hbn : ∀ z, L.borrows.contains z = true → ownCount L z = 0 := fun z hz =>
    ownCount_of_borrows hz
  refine rc_incList h.infoOk hK li hndi E (ownCount L) _ (fun a ha => ?_) ?_
  · obtain ⟨hv, hav, hb, hab⟩ := (hmi' a.1).1 (List.mem_map_of_mem ha)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hLa.scope a.1 (.inl hav))
    refine ⟨i, hi, hLtok a.1 i hb hi, fun _ => .inl hb, .inl ?_⟩
    rcases hLb a.1 hb with hu | ⟨p, hp⟩
    · rw [hLa.uc a.1 hu] at hab; cases hab
    · obtain ⟨i', hi', hr⟩ := h.dm_child_ref p a.1 hp
      rw [hi] at hi'
      cases hi'
      exact hr
  have hn2
      : ∀ z,
        La.vars.contains z = true → La.borrows.contains z = false
          → 0 < ownCount L z + (if z ∈ li.map Prod.fst then 1 else 0) := by
    intro z hv hb
    by_cases hLbz : L.borrows.contains z = true
    · rw [ite_eq_left ((hmi' z).2 ⟨hvars z hv, hv, hLbz, hb⟩)]; omega
    · rw [ownCount_eq (hvars z hv) (by simpa using hLbz)]; omega
  refine RcTyped.weaken
    (Γ' :=
      ctxOf K
        (fun z => E z ∧ z ∉ li.map Prod.fst)
        (fun z => La.borrows.contains z = true)
        (fun z => ownCount L z + if z ∈ li.map Prod.fst then 1 else 0)
        (paOf ctx.derivedValMap))
    ?_ ?_ ?_
  · refine ctxOf_dropsTo fun z i hz => ⟨
      fun _ => Iff.rfl,
      fun _ => ⟨
        fun hb => ⟨hbor z hb, rfl, rfl⟩,
        fun _ _ h0 => h0,
        fun hb hb' hn => ⟨rfl, fun ⟨_, hnl⟩ => hnl ?_⟩,
        fun _ _ => ⟨rfl, fun _ h => h⟩
      ⟩
    ⟩
    rw [hbn z hb] at hn
    refine Classical.byContradiction fun hni => ?_
    rw [ite_eq_right hni] at hn
    omega
  · refine ctxOf_wf fun z i hz hk hB p hp => ?_
    have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
    obtain ⟨ip, hip, hni, hnt⟩ := h.key_of_parent hp'
    refine ⟨ip, hip, hnt, fun _ => ?_, hni⟩
    by_cases hb : La.borrows.contains p = true
    · exact .inl hb
    · have hv : La.vars.contains p = true := by
        rcases hLa.closed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
      exact .inr (hn2 p hv (by simpa using hb))
  have hn3
      : ∀ z i,
        K z = some i → (i.kind = .obj ∨ i.kind = .token)
          → (if z ∈ ld.map Prod.fst then 0 else ownCount L z + if z ∈ li.map Prod.fst then 1 else 0)
            = ownCount La z := by
    intro z i hz hk
    by_cases hd : z ∈ ld.map Prod.fst
    · obtain ⟨-, hav, -, -⟩ := (hmd' z).1 hd
      rw [ite_eq_left hd, ownCount_of_not_vars hav]
    · rw [ite_eq_right hd]
      by_cases hab : La.borrows.contains z = true
      · rw [hbn z (hbor z hab), ownCount_of_borrows hab,
          ite_eq_right (fun hm => by have := ((hmi' z).1 hm).2.2.2; rw [hab] at this; cases this)]
      · have hab' : La.borrows.contains z = false := by simpa using hab
        by_cases hav : La.vars.contains z = true
        · rw [ownCount_eq hav hab']
          by_cases hLbz : L.borrows.contains z = true
          · rw [hbn z hLbz, ite_eq_left ((hmi' z).2 ⟨hvars z hav, hav, hLbz, hab'⟩)]
          · rw [ownCount_eq (hvars z hav) (by simpa using hLbz),
              ite_eq_right (fun hm => hLbz ((hmi' z).1 hm).2.2.1)]
        · have hav' : La.vars.contains z = false := by simpa using hav
          rw [ownCount_of_not_vars hav',
            ite_eq_right (fun hm => by have := ((hmi' z).1 hm).2.1; rw [hav'] at this; cases this)]
          by_cases hLbz : L.borrows.contains z = true
          · rw [hbn z hLbz]
          · by_cases hLv : L.vars.contains z = true
            · exfalso
              have hp : (ctx.varMap.get! z).isPossibleRef = true :=
                (h.info hz).possRef.2 (by rcases hk with h' | h' <;> simp [h'])
              exact hd ((hmd' z).2 ⟨hLv, hav', hp, by simpa using hLbz⟩)
            · rw [ownCount_of_not_vars (by simpa using hLv)]
  refine rc_decList h hK
    (B := fun z => La.borrows.contains z = true)
    (T := fun z => z ∈ ld.map Prod.fst)
    (fun X S _ hS => ?_)
    ld hndd _ k
    (fun a ha => List.mem_map_of_mem ha)
    (fun a ha => ?_)
    ?_
  · refine ctxOf_wf fun z i hz hk hB p hp => ?_
    have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
    obtain ⟨ip, hip, hni, hnt⟩ := h.key_of_parent hp'
    refine ⟨ip, hip, hnt, fun _ => ?_, hni⟩
    by_cases hb : La.borrows.contains p = true
    · exact .inl hb
    · have hv : La.vars.contains p = true := by
        rcases hLa.closed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
      refine .inr ?_
      have hSp : ¬ S p := fun hs => by
        have := ((hmd' p).1 (hS p hs)).2.1; rw [hv] at this; cases this
      simp only [ite_eq_right hSp]
      exact hn2 p hv (by simpa using hb)
  · obtain ⟨hv, hav, hp, hLbz⟩ := (hmd' a.1).1 (List.mem_map_of_mem ha)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hLs a.1 (.inl hv))
    refine ⟨i, hi, hp, fun hk => ?_, fun hb => ?_, ?_⟩
    · rw [hbor a.1 (hLa.uc a.1 (h.pers a.1 i hi hk))] at hLbz; cases hLbz
    · rw [hbor a.1 hb] at hLbz; cases hLbz
    · rw [ownCount_eq hv hLbz,
        ite_eq_right (fun hm => by have := ((hmi' a.1).1 hm).2.1; rw [hav] at this; cases this)]
  · refine RcTyped.weaken ?_ (canon_wf h hK hLa.closed) hk
    unfold canon
    refine ctxOf_dropsTo fun z i hz => ⟨
      fun hk => ?_,
      fun hk => ⟨
        fun hb => ⟨hb, ?_, rfl⟩,
        fun hb hb' => absurd hb hb',
        fun hb hb' => absurd hb hb',
        fun _ _ => ⟨?_, fun hn hE => ⟨⟨hE, hEz z hE⟩, fun hd => ?_⟩⟩
      ⟩
    ⟩
    · rw [hn3 z i hz (.inr hk)]
    · exact (hn3 z i hz (.inl hk)).symm
    · exact (hn3 z i hz (.inl hk)).symm
    · rw [ite_eq_left hd] at hn; omega

end

def AltPre
    (S : Sigs) (R : FVarId → Prop) (retTy : Expr) (rl? : Option ResultLayout)
    (JK : JPreCtx) (K : KCtx) (E : FVarId → Prop)
    (d : FVarId)
    : Alt .impure → Prop
  | .ctorAlt info k _ => Code.RcPre S R retTy rl? JK (K.refine d info) E k
  | .default k => Code.RcPre S R retTy rl? JK K E k
  | .alt .. => False

theorem alts_rcPre_mem
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
    {d : FVarId} {i : KInfo}
    : ∀ {alts : List (Alt .impure)},
      Alts.RcPre S R retTy rl? JK K E d i alts → ∀ a ∈ alts, AltPre S R retTy rl? JK K E d a
  | [], _, _, ha => by cases ha
  | b :: alts, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a with
      | ctorAlt info k _ => exact h.1
      | default k => exact h.1
      | alt => exact h.elim
    · cases b with
      | ctorAlt => exact alts_rcPre_mem h.2 a ha'
      | default => exact alts_rcPre_mem h.2 a ha'
      | alt => exact h.elim

/--
A `cases` on a variable with typing `i` never enters the alternative of `info`, as in
`VarInfo.Excludes`.
-/
def _root_.Lean.Compiler.LCNF.Sem.KInfo.Excludes (i : KInfo) (info : CtorInfo) : Prop :=
  (i.kind = .nonref ∧ info.isRef)
    ∨ ∃ c, i.ctor? = some c ∧ (c.size, c.usize, c.ssize) ≠ (info.size, info.usize, info.ssize)

theorem KInfo.nonref_of_not_excludes {i : KInfo} (h : ¬ i.Excludes c) (hk : i.kind = .nonref)
    : c.isRef = false := by
  cases hc : c.isRef
  · rfl
  · exact absurd (.inl ⟨hk, hc⟩) h

theorem KInfo.shape_of_not_excludes {i : KInfo} (h : ¬ i.Excludes c)
    : ∀ c₀, i.ctor? = some c₀ → (c₀.size, c₀.usize, c₀.ssize) = (c.size, c.usize, c.ssize) :=
  fun c₀ h₀ => Classical.byContradiction fun hne => h (.inr ⟨c₀, h₀, hne⟩)

theorem excludes_of_ctxOf
    {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {i : KInfo}
    {j : Sem.VarInfo} (hd : K d = some i) (hj : ctxOf K X B n pa d = some j) (h : i.Excludes c)
    : j.Excludes c := by
  rcases h with ⟨hk, hr⟩ | ⟨c₀, hc₀, hne⟩
  · rw [ctxOf_nonref hd hk] at hj; cases hj; exact .inl ⟨rfl, hr⟩
  · obtain ⟨i', hi', -, hc⟩ := ctxOf_ty hj
    rw [hd] at hi'
    cases hi'
    exact .inr ⟨c₀, hc.trans hc₀, hne⟩

/-- The result of the pass on an alternative that the typing covers. -/
def AltOk
    (S : Sigs) (retTy : Expr) (rl? : Option ResultLayout) (sp : Name → Array (Param .impure))
    (jpp : FVarId → Array (Param .impure)) (ctx : Context) (K : KCtx) (E : FVarId → Prop)
    (JK : JPreCtx) (J : RcJCtx) (d : FVarId)
    : Alt .impure → Prop
  | .ctorAlt c k _ =>
    (∀ i, K d = some i → ¬ i.Excludes c)
      → CodeOk S retTy rl? (ctorAltCtx ctx d c) (K.refine d c) E JK J k
        (codeF sp jpp (ctorAltCtx ctx d c) k).1 (codeF sp jpp (ctorAltCtx ctx d c) k).2
  | .default k => CodeOk S retTy rl? ctx K E JK J k (codeF sp jpp ctx k).1 (codeF sp jpp ctx k).2
  | .alt .. => False

/-- The live variables of every alternative, also of those that the typing does not cover. -/
structure AltStr
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure)) (ctx : Context)
    (K : KCtx) (JK : JPreCtx) (d : FVarId) (alt : Alt .impure)
    : Prop where
  live
    : ∀ z,
      (codeF sp jpp (altCtx ctx d alt) alt.getCode).2.vars.contains z = true
        ↔ Code.LiveIn JK.live alt.getCode z
  lok : LOk ctx K (codeF sp jpp (altCtx ctx d alt) alt.getCode).2
  jumps
    : ∀ j jp Lj,
      JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj → Code.JumpsTo alt.getCode j
        → ∀ x, Lj.Mem x → (codeF sp jpp (altCtx ctx d alt) alt.getCode).2.Mem x

def AltRes
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure)) (ctx : Context)
    (d : FVarId)
    : Alt .impure → Alt .impure × LiveVars → Prop
  | .ctorAlt c k hh, p =>
    p = (
      .ctorAlt c (codeF sp jpp (ctorAltCtx ctx d c) k).1 hh,
      (codeF sp jpp (ctorAltCtx ctx d c) k).2
    )
  | .default k, p => p = (.default (codeF sp jpp ctx k).1, (codeF sp jpp ctx k).2)
  | .alt .., _ => False

theorem AltRes.snd
    {sp : Name → Array (Param .impure)} {jpp : FVarId → Array (Param .impure)} {ctx : Context}
    {alt : Alt .impure} {p : Alt .impure × LiveVars} (h : AltRes sp jpp ctx d alt p)
    : p.2 = (codeF sp jpp (altCtx ctx d alt) alt.getCode).2 := by
  cases alt with
  | ctorAlt => simp only [AltRes] at h; rw [h]; rfl
  | default => simp only [AltRes] at h; rw [h]; rfl
  | alt => exact h.elim

/-- The live variables of an alternative that the typing covers. -/
theorem AltOk.str
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {E : FVarId → Prop} {JK : JPreCtx}
    {J : RcJCtx} {alt : Alt .impure} {i : KInfo} (hd : K d = some i) (hnt : i.kind ≠ .token)
    (hnex : ∀ c k h, alt = .ctorAlt c k h → ¬ i.Excludes c)
    (h : AltOk S retTy rl? sp jpp ctx K E JK J d alt)
    : AltStr sp jpp ctx K JK d alt := by
  cases alt with
  | ctorAlt c k hh =>
    have h2 := h fun i' hi' => by rw [hd] at hi'; cases hi'; exact hnex c k hh rfl
    exact
      ⟨h2.live, LOk.ofRefine h2.lok fun i' hi' => by rw [hd] at hi'; cases hi'; exact hnt, h2.jumps⟩
  | default k => exact ⟨h.live, h.lok, h.jumps⟩
  | alt => exact h.elim

theorem cases_ok_gen
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hE : EInv ctx K E)
    {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    (hpre : Code.RcPre S R retTy rl? JK K E (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    (hstr : ∀ alt ∈ alts, AltStr sp jpp ctx K JK d alt)
    (hih : ∀ alt ∈ alts, AltOk S retTy rl? sp jpp ctx K E JK J d alt)
    (f : Alt .impure → Alt .impure × LiveVars) (hf : ∀ alt ∈ alts, AltRes sp jpp ctx d alt (f alt))
    : CodeOk S retTy rl? ctx K E JK J (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
      (.cases ⟨
        tn,
        rt,
        d,
        (Array.map f ⟨alts⟩).map (fun x =>
          x.1.updateCode (addPrologF (altCtx ctx d x.1)
            (useVarF ctx d
              ((Array.map f ⟨alts⟩).foldl (fun acc x => acc.union x.2) {}))
            x.2 x.1.getCode))
      ⟩)
      (useVarF ctx d
        ((Array.map f ⟨alts⟩).foldl (fun acc x => acc.union x.2) {})) := by
  obtain ⟨hne, i, hd, hnt, hnig, -⟩ := hpre
  have hres : (Array.map f ⟨alts⟩).toList = alts.map f := by simp
  simp only [← Array.foldl_toList, hres]
  generalize hLc
    : useVarF ctx d ((alts.map f).foldl (fun acc x => acc.union x.2) {}) = Lc
  have hsnd : ∀ alt ∈ alts, (f alt).2 = (codeF sp jpp (altCtx ctx d alt) alt.getCode).2 :=
    fun alt ha => (hf alt ha).snd
  have hlive_a
      : ∀ alt ∈ alts, ∀ z,
        (f alt).2.vars.contains z = true ↔ Code.LiveIn JK.live alt.getCode z := by
    intro alt ha z; rw [hsnd alt ha]; exact (hstr alt ha).live z
  have hlok_a : ∀ alt ∈ alts, LOk ctx K (f alt).2 := by
    intro alt ha; rw [hsnd alt ha]; exact (hstr alt ha).lok
  have hcov := fun z => foldl_union (fun x : Alt .impure × LiveVars => x.2) z (alts.map f) {}
  have hcv
      : ∀ z,
        ((alts.map f).foldl
              (fun (acc : LiveVars) (x : Alt .impure × LiveVars) => acc.union x.2)
              {}).vars.contains z
            = true
          ↔ ∃ alt ∈ alts, (f alt).2.vars.contains z = true := fun z => by
    rw [(hcov z).1]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map]
    exact ⟨fun ⟨_, ⟨a, ha, he⟩, hz⟩ => ⟨a, ha, he ▸ hz⟩, fun ⟨a, ha, hz⟩ => ⟨_, ⟨a, ha, rfl⟩, hz⟩⟩
  have hcb
      : ∀ z,
        ((alts.map f).foldl
              (fun (acc : LiveVars) (x : Alt .impure × LiveVars) => acc.union x.2)
              {}).borrows.contains z
            = true
          ↔ ∃ alt ∈ alts, (f alt).2.borrows.contains z = true := fun z => by
    rw [(hcov z).2]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map]
    exact ⟨fun ⟨_, ⟨a, ha, he⟩, hz⟩ => ⟨a, ha, he ▸ hz⟩, fun ⟨a, ha, hz⟩ => ⟨_, ⟨a, ha, rfl⟩, hz⟩⟩
  have hdK : (K d).isSome := by simp [hd]
  have hLok : LOk ctx K Lc := by
    rw [← hLc]
    exact (LOk.ofCover hne hlok_a hcv hcb).useVarF h hdK
  have hLv
      : ∀ alt ∈ alts, ∀ z,
        (f alt).2.vars.contains z = true → Lc.vars.contains z = true := fun alt ha z hz => by
    rw [← hLc, useVarF_vars, (hcv z).2 ⟨alt, ha, hz⟩, Bool.or_true]
  have hLb
      : ∀ alt ∈ alts, ∀ z,
        (f alt).2.borrows.contains z = true → Lc.borrows.contains z = true := fun alt ha z hz => by
    rw [← hLc]; exact useVarF_mono _ _ _ _ ((hcb z).2 ⟨alt, ha, hz⟩)
  have hLd : Lc.vars.contains d = true := by rw [← hLc, useVarF_vars]; simp
  refine ⟨fun z => ?_, hLok, fun j jp Lj hj hLj hjt z hz => ?_, ?_⟩
  · simp only [Code.LiveIn, Alts.liveIn_iff]
    rw [← hLc, useVarF_vars, Bool.or_eq_true, beq_iff_eq, hcv]
    constructor <;> grind
  · simp only [Code.JumpsTo, Alts.jumpsTo_iff] at hjt
    obtain ⟨alt, ha, hjt⟩ := hjt
    have hm : (f alt).2.Mem z := by
      rw [hsnd alt ha]; exact (hstr alt ha).jumps j jp Lj hj hLj hjt z hz
    rcases hm with hm | hm
    · exact .inl (hLv alt ha z hm)
    · exact .inr (hLb alt ha z hm)
  · have hdi
        : ∀ i',
          K d = some i'
            → i'.kind ≠ .token
              ∧ (i'.kind = .obj → Lc.borrows.contains d = true ∨ 0 < ownCount Lc d) := by
      intro i' hi'
      rw [hd] at hi'
      cases hi'
      refine ⟨hnt, fun _ => ?_⟩
      by_cases hb : Lc.borrows.contains d = true
      · exact .inl hb
      · exact .inr (by rw [ownCount_eq hLd (by simpa using hb)]; omega)
    have hEb : ∀ z, E z → Lc.borrows.contains z = false := fun z hz => hE.not_borrowed h hLok hz
    obtain ⟨j, hj, hjl, hjty⟩ := canon_live (E := E) (ctx := ctx) hK hd hnt (L := Lc) (.inl hLd)
    have hnex
        : ∀ info,
          ¬ j.Excludes info
            → ∀ i', K d = some i' → ¬ i'.Excludes info := fun info hx i' hi' hx' => by
      rw [hd] at hi'
      cases hi'
      exact hx (excludes_of_ctxOf hd hj hx')
    refine RcTyped.cases hj hjl (hjty ▸ hnig)
      (fun info k' hh hm hx => ?_)
      (fun info k' hh hm hx => ?_)
      (fun k' hm => ?_)
    all_goals simp only [Cases.alts, Array.toList_map, List.mem_map] at hm
    all_goals try simp only [Cases.discr]
    · obtain ⟨p, ⟨alt, ha, rfl⟩, hgp⟩ := hm
      have h1 := hf alt ha
      cases alt with
      | ctorAlt c k hh₀ =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp only [Alt.updateCode, Alt.ctorAlt.injEq] at hgp
        obtain ⟨rfl, -⟩ := hgp
        have hx' := hnex _ hx i hd
        have h_a :=
          h.refine hd hnt (KInfo.nonref_of_not_excludes hx') (KInfo.shape_of_not_excludes hx')
        unfold canon
        rw [refine_ctxOf hdi]
        exact canon_wf h_a hK.refine hLok.closed
      | default k =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp [Alt.updateCode] at hgp
      | alt => exact h1.elim
    · obtain ⟨p, ⟨alt, ha, rfl⟩, hgp⟩ := hm
      have h1 := hf alt ha
      have h2 := hih alt ha
      cases alt with
      | ctorAlt c k hh₀ =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp only [Alt.updateCode, Alt.ctorAlt.injEq, altCtx, Alt.getCode]
          at hgp
        obtain ⟨rfl, rfl, -⟩ := hgp
        have hx' := hnex _ hx i hd
        have h2 := h2 (hnex _ hx)
        have h_a :=
          h.refine hd hnt (KInfo.nonref_of_not_excludes hx') (KInfo.shape_of_not_excludes hx')
        unfold canon
        rw [refine_ctxOf hdi]
        refine prolog_typed h_a hK.refine h2.lok
          (fun z hz => hLv _ ha z (by rw [h1]; exact hz))
          (fun z hz => hLb _ ha z (by rw [h1]; exact hz))
          (fun z i' hz hi' => ?_)
          hLok.borrowable hEb
          (fun z hz => by rw [refine_isSome]; exact hLok.scope z hz)
          h2.typed
        obtain ⟨i₀, h0, -, -, hkind⟩ := refine_some' hi'
        rcases hkind with hkind | ⟨hkind, -⟩
        · rw [hkind]; exact hLok.noToken z i₀ hz h0
        · rw [hkind]; simp
      | default k =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp [Alt.updateCode] at hgp
      | alt => exact h1.elim
    · obtain ⟨p, ⟨alt, ha, rfl⟩, hgp⟩ := hm
      have h1 := hf alt ha
      have h2 := hih alt ha
      cases alt with
      | ctorAlt c k hh₀ =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp [Alt.updateCode] at hgp
      | default k =>
        simp only [AltRes] at h1
        rw [h1] at hgp
        simp only [Alt.updateCode, Alt.default.injEq, altCtx, Alt.getCode]
          at hgp
        subst hgp
        exact prolog_typed h hK h2.lok
          (fun z hz => hLv _ ha z (by rw [h1]; exact hz))
          (fun z hz => hLb _ ha z (by rw [h1]; exact hz))
          (fun z i' hz hi' => hLok.noToken z i' hz hi')
          hLok.borrowable hEb hLok.scope h2.typed
      | alt => exact h1.elim

theorem cases_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hE : EInv ctx K E)
    {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    (hpre : Code.RcPre S R retTy rl? JK K E (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    (hstr : ∀ alt ∈ alts, AltStr sp jpp ctx K JK d alt)
    (hih : ∀ alt ∈ alts, AltOk S retTy rl? sp jpp ctx K E JK J d alt)
    : CodeOk S retTy rl? ctx K E JK J (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
      (codeF sp jpp ctx (.cases ⟨tn, rt, d, ⟨alts⟩⟩)).1
      (codeF sp jpp ctx (.cases ⟨tn, rt, d, ⟨alts⟩⟩)).2 := by
  rw [codeF]
  exact cases_ok_gen h hK hE hpre hstr hih _ fun alt ha => by
    cases alt with
    | ctorAlt c k hh => rfl
    | default k => rfl
    | alt => exact (hih _ ha).elim

end Lean.Compiler.LCNF.ExplicitRcModel
