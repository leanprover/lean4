module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `jmp` case of the typing proof of `explicitRc`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

/-- Dropping to the canonical context of a join point, whose variables are typed by `Kj`. -/
theorem ctxOf_dropsTo_sub
    {K Kj : KCtx} {X B B' : FVarId → Prop} {n n' : FVarId → Nat} {pa pa' : FVarId → List FVarId}
    (hsub : KSub Kj K) (hKj : KOk Kj)
    (hnone : ∀ z i, K z = some i → Kj z = none → (i.kind = .obj ∨ i.kind = .token) → n z = 0)
    (hobj : ∀ z i,
      K z = some i → i.kind = .obj → (Kj z).isSome
        → (B' z → B z ∧ n' z = n z ∧ pa' z = pa z) ∧ (B z → ¬ B' z → n' z = 0 → n z = 0)
          ∧ (B z → ¬ B' z → 0 < n' z → n' z = n z) ∧ (¬ B z → ¬ B' z → n' z = n z))
    (htok : ∀ z i, K z = some i → i.kind = .token → (Kj z).isSome → (0 < n z ↔ 0 < n' z))
    : (ctxOf K X B n pa).DropsTo (ctxOf Kj (fun _ => False) B' n' pa') := by
  intro z
  cases hk : K z with
  | none =>
    have hj : Kj z = none := by
      cases hj : Kj z with
      | none => rfl
      | some ij => obtain ⟨_, hi, -⟩ := hsub z ij hj; rw [hk] at hi; cases hi
    simp [ctxOf_none hk, ctxOf_none hj]
  | some i =>
    cases hj : Kj z with
    | none =>
      rw [ctxOf_none hj]
      cases hki : i.kind with
      | nonref => simp [ctxOf_nonref hk hki]
      | persistent => simp [ctxOf_persistent hk hki]
      | token => rw [ctxOf_token_dead hk hki (hnone z i hk hj (.inr hki))]; trivial
      | obj =>
        have hn := hnone z i hk hj (.inl hki)
        by_cases hB : B z
        · rw [ctxOf_borrowed hk hki hB]; exact hn
        · rw [ctxOf_dead hk hki hB hn]; trivial
    | some ij =>
      obtain ⟨i', hi', hty, -, hkind, hctor⟩ := hsub z ij hj
      rw [hk] at hi'
      cases hi'
      have hjs : (Kj z).isSome := by simp [hj]
      have hc : ij.ctor? = none ∨ ij.ctor? = i.ctor? := by grind
      rcases hkind with hkind | ⟨hkn, hkj⟩
      · cases hki : i.kind with
        | nonref =>
          rw [ctxOf_nonref hk hki, ctxOf_nonref hj (hkind ▸ hki)]
          exact ⟨hty.symm, hc, trivial⟩
        | persistent =>
          rw [ctxOf_persistent hk hki, ctxOf_persistent hj (hkind ▸ hki)]
          exact ⟨hty.symm, hc, trivial⟩
        | token =>
          have ht := htok z i hk hki hjs
          rw [ctxOf_token hk hki, ctxOf_token hj (hkind ▸ hki)]
          by_cases hn : 0 < n z
          · rw [ite_eq_left hn, ite_eq_left (ht.1 hn)]; exact ⟨hty.symm, hc, trivial⟩
          · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (ht.2 h'))]; trivial
        | obj =>
          have hkj : ij.kind = .obj := hkind ▸ hki
          obtain ⟨h1, h2, h3, h4⟩ := hobj z i hk hki hjs
          by_cases hB : B z <;> by_cases hB' : B' z
          · obtain ⟨-, hn, hpa⟩ := h1 hB'
            rw [ctxOf_borrowed hk hki hB, ctxOf_borrowed hj hkj hB']
            exact ⟨hty.symm, hc, hn, fun h => h, .inl (by rw [hpa])⟩
          · rw [ctxOf_borrowed hk hki hB]
            by_cases hn' : 0 < n' z
            · have he := h3 hB hB' hn'
              rw [ctxOf_owned hj hkj hB' hn']
              exact ⟨hty.symm, hc, he, by simp, .inr ⟨by omega, rfl⟩⟩
            · rw [ctxOf_dead hj hkj hB' (by omega)]
              exact h2 hB hB' (by omega)
          · exact absurd (h1 hB').1 hB
          · have hn := h4 hB hB'
            by_cases hn0 : 0 < n z
            · rw [ctxOf_owned hk hki hB hn0, ctxOf_owned hj hkj hB' (hn ▸ hn0)]
              exact ⟨hty.symm, hc, hn, by simp, .inl rfl⟩
            · rw [ctxOf_dead hk hki hB (by omega), ctxOf_dead hj hkj hB' (by omega)]; trivial
      · have hp : i.ty.isPossibleRef = true := by
          rw [hty]; exact hKj.possRef z ij hj (by rcases hkj with h | h <;> simp [h])
        rw [ctxOf_nonref hk hkn]
        rcases hkj with hkj | hkj
        · by_cases hB' : B' z
          · rw [ctxOf_borrowed hj hkj hB']
            exact ⟨hty.symm, hc, hp, rfl, fun h => by cases h⟩
          · by_cases hn' : 0 < n' z
            · rw [ctxOf_owned hj hkj hB' hn']
              exact ⟨hty.symm, hc, hp, by simp, fun _ => hn'⟩
            · rw [ctxOf_dead hj hkj hB' (by omega)]; trivial
        · rw [ctxOf_persistent hj hkj]
          exact ⟨hty.symm, hc, hp⟩

theorem backed_unowned
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {L₀ : LiveVars}
    (hu
      : ∀ z i, K z = some i → i.unowned → i.ty.isPossibleRef = true → L₀.borrows.contains z = true)
    (X : FVarId → Prop)
    : ∀ y i,
      K y = some i → i.unowned
        → (ctxOf K X
          (fun z => L₀.borrows.contains z = true)
          (ownCount L₀) (paOf ctx.derivedValMap)).BackedBy [] y := by
  obtain ⟨rk, hrk⟩ := h.ranked'
  intro y
  induction hn : rk y using Nat.strongRecOn generalizing y with
  | _ m ih =>
    intro i hy hun
    cases hk : i.kind with
    | token => exact absurd hk (hK.unowned y i hy hun)
    | nonref => exact .nonref (ctxOf_nonref hy hk) rfl
    | persistent => exact .persistent (ctxOf_persistent hy hk) rfl
    | obj =>
      have hp := hK.possRef y i hy (by simp [hk])
      refine .obj (ctxOf_borrowed hy hk (hu y i hy hun hp)) rfl fun q hq => ?_
      have hq' : q ∈ parentsOf ctx.derivedValMap y := by simpa [paOf] using hq
      rcases h.unowned y i hy hun hp with hm | ⟨-, -, -, hall⟩
      · rw [(h.uc y hm).2.1] at hq'; simp at hq'
      · obtain ⟨⟨j, hj, hju, -⟩, hc⟩ := hall q hq'
        exact ih (rk q) (hn ▸ hrk q y hc) q rfl j hj hju

theorem borrowArgsBacked_of {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      (∀ p a,
          (p, a) ∈ pl.zip al → p.borrow = true → ∀ x, a = .fvar x → Γ.BackedBy (backs p.fvarId) x)
        → BorrowArgsBacked Γ backs pl al
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | p :: pl, a :: al, h => ⟨
    fun hb => by
      rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩
      · trivial
      · exact h p _ (.head _) hb x rfl,
    borrowArgsBacked_of fun p' a' h' => h p' a' (.tail _ h')
  ⟩

theorem borrowArgsUnowned_zip {K : KCtx}
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      BorrowArgsUnowned K pl al
        → ∀ p a,
          (p, a) ∈ pl.zip al → p.borrow = true
            → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ (i.kind = .nonref ∨ i.unowned)
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp at h
  | p :: pl, a :: al, ⟨h1, h2⟩, p', a', hm, hb, x, hx => by
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h1 hb x hx
    · exact borrowArgsUnowned_zip h2 p' a' hm hb x hx

theorem idx_zip
    {ps : Array (Param .impure)} {as : Array (Arg .impure)} {i : Nat}
    (hp : i < ps.size) (ha : i < as.size)
    : (ps[i]!, as[i]!) ∈ ps.toList.zip as.toList := by
  rw [getElem!_pos ps i hp, getElem!_pos as i ha]
  refine List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip, Array.length_toList]; omega, ?_⟩
  simp

theorem useFacts_args0 {ctx : Context} {K : KCtx} (Lk : LiveVars) (args : Array (Arg .impure))
    : UseFacts K (useArgsF ctx args Lk) Lk args where
  vars z i hz _ := by rw [useArgsF_vars]; exact or_comm
  new z hz := by
    rcases useArgsF_new ctx args Lk z hz with h | ⟨h1, h2, -⟩
    · exact .inl h
    · exact .inr ⟨h2, h1⟩
  mono z i hz hb := useArgsF_mono ctx args Lk z hb

theorem wf0
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K)
    {Lk L : LiveVars}
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, Lk.Mem p)
    (hvars : ∀ z, Lk.vars.contains z = true → L.vars.contains z = true)
    (hnew : ∀ z,
      L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false)
    {X : FVarId → Prop}
    : (ctxOf K X
      (fun z => Lk.borrows.contains z = true)
      (ownCount L) (paOf ctx.derivedValMap)).WF := by
  refine ctxOf_wf fun z i hz hk hB p hp => ?_
  have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
  obtain ⟨ip, hip, hni, hnt⟩ := h.key_of_parent hp'
  refine ⟨ip, hip, hnt, fun _ => ?_, hni⟩
  by_cases hb : Lk.borrows.contains p = true
  · exact .inl hb
  · have hv : Lk.vars.contains p = true := by
      rcases hclosed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
    refine .inr ?_
    have hLb : L.borrows.contains p = false := by grind
    rw [ownCount_eq (hvars p hv) hLb]
    omega

theorem BackedBy.mono {Γ : RcCtx} {ps₁ ps₂ : List FVarId} (hsub : ∀ q ∈ ps₁, q ∈ ps₂)
    {x : FVarId} (h : Γ.BackedBy ps₁ x) : Γ.BackedBy ps₂ x := by
  induction h with
  | mem hm => exact .mem (hsub _ hm)
  | nonref hx hk => exact .nonref hx hk
  | persistent hx hk => exact .persistent hx hk
  | obj hx hm _ ih => exact .obj hx hm ih

theorem argsFit_of_types {Γ : RcCtx}
    : ∀ {ps ps' : List (Param .impure)} {as : List (Arg .impure)},
      ps'.map (·.type) = ps.map (·.type) → ArgsFit Γ ps as → ArgsFit Γ ps' as
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, he, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact ⟨he.1 ▸ h1, argsFit_of_types he.2 h2⟩
  | [], _ :: _, _, he, _ | _ :: _, [], _, he, _ => by simp at he

theorem jmp_ok_gen
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {j : FVarId} {as : Array (Arg .impure)} {jp : JPre} {Kj : KCtx} {Lj : LiveVars}
    {Dj : DerivedValMap} {ps' : Array (Param .impure)} {backs : FVarId → List FVarId}
    (hjp : JK j = some jp) (hsz : jp.params.size = as.size)
    (hfit : ArgsFit K.toRc jp.params.toList as.toList)
    (hlive : ∀ a ∈ as.toList, K.toRc.ArgLive a)
    (hLj : ctx.jpLiveVarMap.get? j = some Lj)
    (hJj : J j = some ⟨ps', canon Kj (fun _ => False) Lj Dj, backs⟩)
    (hjpp : jpp j = ps')
    (hsz' : ps'.size = jp.params.size)
    (htys' : ps'.toList.map (·.type) = jp.params.toList.map (·.type))
    (hjl : ∀ x, Lj.vars.contains x = true ↔ jp.live x)
    (hKj : KOk Kj) (hsub : KSub Kj K) (hjlok : JLOk Kj Lj Dj)
    (hpaj : ∀ x, (Kj x).isSome → paOf Dj x = paOf ctx.derivedValMap x)
    (hbor : ∀ x,
      Lj.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p)
    (hucj : ∀ x, (Kj x).isSome → x ∈ ctx.unconditionalBorrows → Lj.borrows.contains x = true)
    (hargBor : ∀ i (hi : i < ps'.size) z,
      ps'[i].borrow = true → as[i]? = some (.fvar z)
        → ∀ iz, K z = some iz →
          iz.kind = .nonref ∨ iz.unowned
          ∨ (∃ parent ∈ backs ps'[i].fvarId,
              parentsOf ctx.derivedValMap z = #[parent]
              ∧ z ∈ childrenOf ctx.derivedValMap parent
              ∧ Lj.Mem parent ∧ Lj.vars.contains z = false))
    : CodeOk S retTy rl? ctx K E JK J (.jmp j as) (codeF sp jpp ctx (.jmp j as)).1
      (codeF sp jpp ctx (.jmp j as)).2 := by
  have hszp : ps'.size = as.size := hsz'.trans hsz
  rw [codeF]
  dsimp only
  rw [treeMap_get!_of_get? hLj, hjpp]
  have hscope : ∀ z, Lj.Mem z → (K z).isSome := fun z hz => by
    obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 (hjlok.scope z hz)
    obtain ⟨i', hi', -⟩ := hsub z ij hij
    simp [hi']
  have hpre0 : LPre ctx K Lj := by
    refine ⟨hscope, fun z hz p hp => ?_, hbor, fun z i hz hu hp hv => ?_⟩
    · have hkz := hjlok.scope z (.inr hz)
      exact hjlok.closed z hz p (by rw [hpaj z hkz]; simpa [paOf] using hp)
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 (hjlok.scope z (.inl hv))
      obtain ⟨i', hi', hty, hu', -⟩ := hsub z ij hij
      rw [hz] at hi'
      cases hi'
      exact hjlok.unowned z ij hij (hu'.1 hu) (hty ▸ hp)
  have hL0 := LOk.addBorrowsF h hK hpre0
  have hL0v : ∀ z, (addBorrowsF ctx Lj).vars.contains z = Lj.vars.contains z := fun z => by
    rw [addBorrowsF_vars]
  have hL0_of_par : ∀ {z parent : FVarId},
      parentsOf ctx.derivedValMap z = #[parent] → z ∈ childrenOf ctx.derivedValMap parent
        → Lj.Mem parent → Lj.vars.contains z = false
        → (addBorrowsF ctx Lj).borrows.contains z = true := by
    intro z parent hparz hchz hpmem hnv
    refine addBorrowsF_closed ctx Lj z h.pathsLt
      (fun _ c _ hc => by rw [hparz] at hc; simp only [Array.mem_def, List.mem_singleton] at hc; exact hc ▸ hchz)
      (fun r _ hr => by rw [hparz] at hr; simp only [Array.mem_def, List.mem_singleton] at hr; exact hr ▸ hchz)
      ⟨parent, by rw [hparz]; simp, hchz⟩ hnv
      fun q hq => by
        rw [hparz] at hq
        simp only [Array.mem_def, List.mem_singleton] at hq
        exact hq ▸ addBorrowsF_mem ctx Lj parent hpmem
  generalize hL0e : addBorrowsF ctx Lj = L₀ at hL0 hL0v hL0_of_par
  have hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    toRc_live (hlive _ (Array.mem_toList_iff.2 hy))
  have hLL := hL0.useArgsF h (args := as) fun z hz => by obtain ⟨i, hi, -⟩ := hargK z hz; simp [hi]
  refine ⟨fun z => ?_, hLL, fun j' jp' Lj' hj' hLj' hjt z hz => ?_, ?_⟩
  · rw [useArgsF_vars, hL0v, hjl]
    simp only [Code.LiveIn, JPreCtx.live, hjp, Option.some.injEq, exists_eq_left']
    exact or_comm
  · simp only [Code.JumpsTo] at hjt
    subst hjt
    rw [hLj] at hLj'
    cases hLj'
    refine useArgsF_mem _ _ _ _ ?_
    rw [← hL0e]
    exact addBorrowsF_mem _ _ _ hz
  have hu := useFacts_args0 (ctx := ctx) (K := K) L₀ as
  generalize hL : useArgsF ctx as L₀ = L at hu hLL
  have hnew
      : ∀ z,
        L.borrows.contains z = true → L₀.borrows.contains z = true ∨ L₀.vars.contains z = false :=
    fun z hz => (hu.new z hz).imp id (fun h => h.2)
  refine RcTyped.weaken
    (canon_weaken_borrows
      (B₀ := fun z => L₀.borrows.contains z = true)
      fun z hz => by rw [← hL]; exact useArgsF_mono _ _ _ _ hz)
    (wf0 h hL0.closed (fun z hz => by rw [← hL, useArgsF_vars]; exact .inr hz) hnew) ?_
  refine rc_incs h.infoOk hK (fun y hy hp => ?_) ?_
  · obtain ⟨i, hi, hnt⟩ := hargK y hy
    refine ⟨i, hi, hnt, fun hk => ?_, .inl (hK.possRef y i hi ((h.info hi).possRef.1 hp))⟩
    by_cases hb : L₀.borrows.contains y = true
    · exact .inl hb
    · refine .inr ?_
      have hLv := (hu.vars y i hi hk).2 (.inr hy)
      have hLb : L.borrows.contains y = false := by
        rcases Bool.eq_false_or_eq_true (L.borrows.contains y) with h' | h'
        · rcases hu.new y h' with h'' | ⟨h'', -⟩
          · exact absurd h'' hb
          · exact absurd hy h''
        · exact h'
      rw [ownCount_eq hLv hLb]
      omega
  generalize hpred : (fun i : Nat => !(ps'[i]!).borrow) = pred
  have hown
      : ∀ y, ownedCnt ps'.toList as.toList y = getNumConsumptions y as pred := fun y => by
    rw [← hpred, getNumConsumptions_owned y as ps' hszp]
  have hcw :=
    consumeArgsWith_ctxOf (K := K)
      (B := fun z => L₀.borrows.contains z = true)
      (pa := paOf ctx.derivedValMap) ps'.toList as.toList
      (fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
      (fun z => ownCount L z + incAmt ctx L₀ as pred z)
      (fun y hy => by
        rw [hown] at hy ⊢
        have ha : Arg.fvar y ∈ as :=
          Classical.byContradiction fun ha => by rw [gnc_zero ha] at hy; omega
        obtain ⟨i, hi, hnt⟩ := hargK y ha
        refine ⟨i, hi, hnt, fun hk => ⟨(hu.countP h.infoOk hi hk).1, .inr ?_⟩⟩
        have := (hu.countP (pred := pred) h.infoOk hi hk).1
        omega)
  have hdec0 : ∀ z, decAmt ctx L₀ as pred z = 0 := by
    intro z
    unfold decAmt
    rw [ite_eq_right]
    rintro ⟨hp, ha, hbp, -, hb⟩
    obtain ⟨i, hi, hai, hpi⟩ := (isBorrowParamAux_iff z as pred).1 hbp
    have hip : i < ps'.size := hszp ▸ hi
    have hpb : ps'[i].borrow = true := by
      rw [← hpred] at hpi; dsimp only at hpi; rw [getElem!_pos ps' i hip] at hpi; simpa using hpi
    obtain ⟨iz, hiz, -⟩ := hargK z ha
    have hkn : iz.kind ≠ .nonref := (h.info hiz).possRef.1 hp
    rcases hargBor i hip z hpb (by rw [Array.getElem?_eq_getElem hi, ← getElem!_pos as i hi, hai])
        iz hiz with
      hk | hk | ⟨parent, -, hparz, hchz, hpmem, hnv⟩
    · exact hkn hk
    · rw [hL0.unowned z iz hiz hk (hK.possRef z iz hiz hkn)] at hb; cases hb
    · rw [hL0_of_par hparz hchz hpmem hnv] at hb; cases hb
  have hΓ₁
      : ∀ X₁ : FVarId → Prop,
        ctxOf K X₁
            (fun z => L₀.borrows.contains z = true)
            (fun z =>
              ownCount L z + incAmt ctx L₀ as pred z - ownedCnt ps'.toList as.toList z)
            (paOf ctx.derivedValMap)
          = ctxOf K X₁
            (fun z => L₀.borrows.contains z = true)
            (ownCount L₀) (paOf ctx.derivedValMap) := by
    intro X₁
    refine ctxOf_congr fun z i hz =>
      ⟨fun hk => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => Iff.rfl⟩, fun hk => ?_⟩
    · rw [hown, (hu.countP h.infoOk hz hk).2, hdec0, Nat.add_zero]
    · have hna : Arg.fvar z ∉ as := fun ha => by
        obtain ⟨i', hi', hnt⟩ := hargK z ha; rw [hz] at hi'; cases hi'; exact hnt hk
      rw [hown, incAmt_of_not_mem hna, gnc_zero hna, Nat.add_zero, Nat.sub_zero]
      refine ownCount_congr ?_
        ⟨fun hb => absurd hk (hLL.noToken z i hb hz), fun hb => absurd hk (hL0.noToken z i hb hz)⟩
      rw [← hL, useArgsF_vars]
      exact ⟨fun h => h.resolve_left hna, .inr⟩
  rw [hΓ₁] at hcw
  have hfit' : ArgsFit
      (ctxOf K
        (fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
        (fun z => L₀.borrows.contains z = true)
        (fun z => ownCount L z + incAmt ctx L₀ as pred z)
        (paOf ctx.derivedValMap))
      ps'.toList as.toList := by
    refine argsFit_of_types htys' (argsFit_transfer hfit fun y hy i hi => ?_)
    obtain ⟨iK, hiK, hty⟩ := toRc_some hi
    obtain ⟨i', hi', hnt⟩ := hargK y (Array.mem_toList_iff.1 hy)
    rw [hiK] at hi'
    cases hi'
    obtain ⟨j, hj, -, hjty, -⟩ :=
      ctxOf_live
        (X := fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
        (pa := paOf ctx.derivedValMap)
        (B := fun z => L₀.borrows.contains z = true)
        (n := fun z => ownCount L z + incAmt ctx L₀ as pred z)
        hiK hnt
        (fun hk => by
          by_cases hb : L₀.borrows.contains y = true
          · exact .inl hb
          · refine .inr ?_
            have hLv := (hu.vars y iK hiK hk).2 (.inr (Array.mem_toList_iff.1 hy))
            have hLb : L.borrows.contains y = false := by
              rcases Bool.eq_false_or_eq_true (L.borrows.contains y) with h' | h'
              · rcases hu.new y h' with h'' | ⟨h'', -⟩
                · exact absurd h'' hb
                · exact absurd (Array.mem_toList_iff.1 hy) h''
              · exact h'
            rw [ownCount_eq hLv hLb]
            omega)
    exact ⟨j, hj, by rw [hjty, hty]⟩
  refine RcTyped.jmp (ji := ⟨ps', canon Kj (fun _ => False) Lj Dj, backs⟩) hJj hszp hfit'
    hcw (borrowArgsBacked_of fun p a hpa hb x hx => ?_) ?_
  · subst hx
    obtain ⟨i, hi, hzip⟩ := List.mem_iff_getElem.1 hpa
    simp only [List.length_zip, Array.length_toList] at hi
    have hip : i < ps'.size := by omega
    have hia : i < as.size := by omega
    simp only [List.getElem_zip, Array.getElem_toList, Prod.mk.injEq] at hzip
    obtain ⟨rfl, hasi⟩ := hzip
    have hxm : Arg.fvar x ∈ as := hasi ▸ Array.getElem_mem hia
    obtain ⟨iz, hiz, hnt⟩ := hargK x hxm
    rcases hargBor i hip x hb (by rw [Array.getElem?_eq_getElem hia, hasi]) iz hiz with
      hk | hk | ⟨parent, hpm, hparx, hchx, hpmem, hnv⟩
    · exact .nonref (ctxOf_nonref hiz hk) rfl
    · exact BackedBy.mono (fun _ h => by cases h) (backed_unowned h hK hL0.unowned _ x iz hiz hk)
    · cases hkz : iz.kind with
      | nonref => exact .nonref (ctxOf_nonref hiz hkz) rfl
      | persistent => exact .persistent (ctxOf_persistent hiz hkz) rfl
      | token => exact absurd hkz hnt
      | obj =>
        refine .obj (ctxOf_borrowed hiz hkz (hL0_of_par hparx hchx hpmem hnv)) rfl fun q hq => ?_
        simp only [paOf, hparx, List.mem_singleton] at hq
        exact .mem (hq ▸ hpm)
  · unfold canon
    refine ctxOf_dropsTo_sub hsub hKj
      (fun z i hz hj hk => ?_)
      (fun z i hz hk hj => ?_)
      (fun z i hz hk hj => ?_)
    · rcases Bool.eq_false_or_eq_true (L₀.vars.contains z) with hv | hv
      · rw [hL0v] at hv
        have := hjlok.scope z (.inl hv)
        rw [hj] at this
        cases this
      · rcases Bool.eq_false_or_eq_true (L₀.borrows.contains z) with hb | hb
        · exact ownCount_of_borrows hb
        · exact ownCount_of_not_vars hv
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 hj
      have hvv : L₀.vars.contains z = Lj.vars.contains z := hL0v z
      refine ⟨fun hb => ⟨?_, ?_, ?_⟩, fun hb _ _ => ?_, fun hb hb' hn => ?_, fun hb hb' => ?_⟩
      · rw [← hL0e]; exact addBorrowsF_mono _ _ _ hb
      · rw [ownCount_of_borrows hb,
          ownCount_of_borrows (by rw [← hL0e]; exact addBorrowsF_mono _ _ _ hb)]
      · exact hpaj z (by simp [hij])
      · exact ownCount_of_borrows hb
      · exfalso
        have hv : Lj.vars.contains z = true := by
          rcases Bool.eq_false_or_eq_true (Lj.vars.contains z) with h' | h'
          · exact h'
          · rw [ownCount_of_not_vars h'] at hn; omega
        rw [← hL0e] at hb
        rcases addBorrowsF_new ctx Lj z hb with h1 | h1 | ⟨-, h1, -⟩
        · exact hb' h1
        · exact hb' (hucj z (by simp [hij]) h1)
        · rw [hv] at h1; cases h1
      · exact ownCount_congr (by rw [hvv]) ⟨fun h => absurd h hb', fun h => absurd h hb⟩
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 hj
      obtain ⟨i', hi', -, -, hkind, -⟩ := hsub z ij hij
      rw [hz] at hi'
      cases hi'
      have hkj : ij.kind = .token := by grind
      rw [ownCount_congr (L' := Lj) (by rw [hL0v]) ⟨
        fun hb => absurd hk (hL0.noToken z i hb hz),
        fun hb => absurd hkj (hjlok.noToken z ij hb hij)
      ⟩]

theorem jmp_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    {j : FVarId} {as : Array (Arg .impure)} (hpre : Code.RcPre S R retTy rl? JK K E (.jmp j as))
    : CodeOk S retTy rl? ctx K E JK J (.jmp j as) (codeF sp jpp ctx (.jmp j as)).1
      (codeF sp jpp ctx (.jmp j as)).2 := by
  obtain ⟨jp, hjp, hsz, hfit, hlive, hbu⟩ := hpre
  have := hJ j
  simp only [hjp] at this
  obtain ⟨Kj, Lj, Dj, hLj, hJj, hjpp, hjl, hKj, hsub, hjlok, hpaj, -, hbor, hucj⟩ := this
  refine jmp_ok_gen h hK hjp hsz hfit hlive hLj hJj hjpp rfl rfl hjl hKj hsub hjlok hpaj hbor hucj
    fun i hi z hb haz iz hiz => ?_
  have hia : i < as.size := hsz ▸ hi
  have hai : as[i]! = .fvar z := by
    rw [getElem!_pos as i hia]; rw [Array.getElem?_eq_getElem hia] at haz; exact Option.some.inj haz
  obtain ⟨iz', hiz', hk⟩ :=
    borrowArgsUnowned_zip hbu _ _ (idx_zip hi hia) (by rwa [getElem!_pos _ i hi]) z hai
  rw [hiz] at hiz'; cases hiz'
  exact hk.imp id .inl

end Lean.Compiler.LCNF.ExplicitRcModel
