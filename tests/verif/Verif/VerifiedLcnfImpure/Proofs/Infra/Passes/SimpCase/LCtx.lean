module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.MaxOccs
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Syn
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.SimpCase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Spec

/-!
`simpCase` records its output in the local context: `addDefaultAlt` only erases the alternatives
that it drops, and the join points are updated to their new bodies (`EOut`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

theorem binders_disj_of_nodup
    : ∀ {l : List (Alt .impure)},
      (Alts.binders l).Nodup
        → ∀ {p q : Nat} (hp : p < l.length) (hq : q < l.length),
          p ≠ q → ∀ x, x ∈ Code.binders l[p].getCode → x ∈ Code.binders l[q].getCode → False
  | [], _, _, _, hp, _, _, _, _, _ => by simp at hp
  | a :: l, hn, p, q, hp, hq, hpq, x, h₁, h₂ => by
    rw [Alts.binders_cons, List.nodup_append] at hn
    cases p with
    | zero =>
      cases q with
      | zero => exact hpq rfl
      | succ q =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
        exact hn.2.2 x h₁ x ((Alts.binders_sublist_of_mem (List.getElem_mem _)).subset h₂) rfl
    | succ p =>
      cases q with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
        exact hn.2.2 x h₂ x ((Alts.binders_sublist_of_mem (List.getElem_mem _)).subset h₁) rfl
      | succ q =>
        simp only [List.getElem_cons_succ] at h₁ h₂
        exact binders_disj_of_nodup hn.2.1 (by simp at hp; omega) (by simp at hq; omega)
          (fun h => hpq (by omega))
          x h₁ h₂

theorem addDefaultAlt_of_not
    {alts : Array (Alt .impure)}
    (h₁ : 1 < alts.size) (hd : ∀ k, Alt.default k ∉ alts) (h₂ : (getMaxOccs alts).2 ≠ 1)
    : SimpCaseSpec.addDefaultAlt alts
      = (alts.filter (! Code.alphaEqv ·.getCode (getMaxOccs alts).1.getCode)).push
        (.default (getMaxOccs alts).1.getCode) := by
  grind [SimpCaseSpec.addDefaultAlt]

theorem cond_of_not
    {alts : Array (Alt .impure)} {p : Alt .impure → Bool}
    (h₁ : ¬ (decide (alts.size ≤ 1) || alts.any p) = true) (hp : ∀ k, p (.default k) = true)
    (h₂ : ¬ ((getMaxOccs alts).snd == 1) = true)
    : 1 < alts.size ∧ (∀ k, Alt.default k ∉ alts) ∧ (getMaxOccs alts).2 ≠ 1 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h₁
  exact ⟨h₁.1, fun k hk => h₁.2 (Array.any_eq_true'.2 ⟨_, hk, hp k⟩), by simpa using h₂⟩

theorem mem_binders_addDefaultAlt
    {alts : Array (Alt .impure)}
    (h₁ : 1 < alts.size) (hd : ∀ k, Alt.default k ∉ alts) (h₂ : (getMaxOccs alts).2 ≠ 1)
    {x : FVarId} (hx : x ∈ Alts.binders (SimpCaseSpec.addDefaultAlt alts).toList)
    : (∃ q, ∃ hq : q < alts.size,
        alts[q].getCode.alphaEqv (getMaxOccs alts).1.getCode = false
          ∧ x ∈ Code.binders alts[q].getCode)
      ∨ x ∈ Code.binders (getMaxOccs alts).1.getCode := by
  rw [addDefaultAlt_of_not h₁ hd h₂] at hx
  simp only [Array.toList_push, Array.toList_filter, Alts.binders_append, Alts.binders_cons,
      Alts.binders_nil, List.append_nil, Alt.getCode, List.mem_append]
    at hx
  rcases hx with hx | hx
  · left
    obtain ⟨a, ha, hxa⟩ := Alts.exists_of_mem_binders hx
    obtain ⟨ha, hf⟩ := List.mem_filter.1 ha
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    simp only [Bool.not_eq_true', Array.getElem_toList] at hf hxa
    exact ⟨q, by simpa using hq, hf, hxa⟩
  · exact .inr hx

theorem addDefaultAlt_lctx
    (hexpr : ExprEqvSpec)
    (alts : Array (Alt .impure)) (hh : AltsHyg alts) (hn : (Alts.binders alts.toList).Nodup)
    (s₀ : CompilerM.State)
    : ⦃fun _ s => s = s₀⦄
      LCNF.addDefaultAlt alts
      ⦃fun r _ s =>
        r = SimpCaseSpec.addDefaultAlt alts
          ∧ ∃ l,
            s = { s₀ with lctx := l } ∧ LCtxFrame
              (fun x =>
                x ∈ Alts.binders alts.toList
                  ∧ x ∉ Alts.binders (SimpCaseSpec.addDefaultAlt alts).toList)
              s₀.lctx l⦄ := by
  by_cases hsz : 0 < alts.size
  · obtain ⟨i, hi, hmax, hfirst⟩ := getMaxOccs_first hsz hh
    have hcur
        : ∀ {pref suff : List (Alt .impure)} {cur : Alt .impure},
          alts.toList = pref ++ cur :: suff
            → ∃ hP : pref.length < alts.size,
              alts[pref.length] = cur := fun {pref suff cur} he => by
      have hl : pref.length < alts.toList.length := by rw [he]; simp
      refine ⟨by simpa using hl, ?_⟩
      rw [← Array.getElem_toList]
      simp only [he, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    vcgen [LCNF.addDefaultAlt] invariants
      · fun pref _ (b : Array (Alt .impure) × Bool) _ s =>
          b.1 = (pref.filter (! Code.alphaEqv ·.getCode (getMaxOccs alts).1.getCode)).toArray
            ∧ (b.2 = true ↔ pref.length ≤ i)
            ∧ ∃ l,
              s = { s₀ with lctx := l } ∧ LCtxFrame
                (fun x =>
                  x ∈ Alts.binders alts.toList
                    ∧ x ∉ Alts.binders (SimpCaseSpec.addDefaultAlt alts).toList)
                s₀.lctx l
    case vc1 | vc3 =>
      simp only [SimpCaseSpec.addDefaultAlt]
      repeat' split
      all_goals first | rfl | contradiction | (rcases alts with ⟨alts⟩; simp)
    case vc2 | vc4 => subst_vars; exact ⟨_, rfl, LCtxFrame.refl _ _⟩
    case vc5 => rfl
    case vc6 => simp
    case vc7 => subst_vars; exact ⟨_, rfl, LCtxFrame.refl _ _⟩
    case vc8 =>
      have hc := cond_of_not (by assumption) (fun _ => rfl) (by assumption)
      rw [addDefaultAlt_of_not hc.1 hc.2.1 hc.2.2]
      congr 1
      apply Array.ext'
      simp
    case vc9 | vc11 =>
      rename_i pref cur suff he a b ctx s ha hinv hst heq info k hck hb
      simp [List.filter_append, heq]
    case vc10 =>
      rename_i pref cur suff he a b ctx s ha hinv hst heq info k hck hb
      obtain ⟨hP, hPc⟩ := @hcur pref suff cur he
      simp only [List.length_append, List.length_singleton, false_iff, Nat.not_le]
      refine Nat.lt_of_not_le fun hlt => ?_
      have := hfirst _ (by omega : pref.length < i)
      rw [hPc, ← hmax, heq] at this
      exact Bool.noConfusion this
    case vc12 =>
      rename_i pref cur suff he a b ctx s ha hinv hst heq info k hck hb
      simp only [List.length_append, List.length_singleton, false_iff, Nat.not_le]
      have := mt hinv.2 hb
      omega
    case vc13 =>
      rename_i pref cur suff he a b ctx s ha hinv hst heq info k hck hb
      have hc := cond_of_not (by assumption) (fun _ => rfl) (by assumption)
      obtain ⟨hP, hPc⟩ := @hcur pref suff cur he
      have hPi : pref.length ≠ i := fun h => hb (hinv.2 (by omega))
      obtain ⟨l, rfl, hfr⟩ := hst
      refine ⟨_, rfl, hfr.trans ((LCtxFrame.eraseCode k l).mono fun x hx => ⟨?_, fun hx' => ?_⟩)⟩
      · have hm : cur ∈ alts.toList := by rw [he]; simp
        have := (Alts.binders_sublist_of_mem hm).subset (a := x) (by rw [hck]; exact hx)
        exact this
      · have hxP : x ∈ Code.binders alts.toList[pref.length].getCode := by
          rw [Array.getElem_toList, hPc, hck]; exact hx
        rcases mem_binders_addDefaultAlt hc.1 hc.2.1 hc.2.2 hx' with ⟨q, hq, hqe, hxq⟩ | hxm
        · refine binders_disj_of_nodup hn (by simpa using hP) (by simpa using hq)
            (fun hpq => ?_)
            x hxP (by rw [Array.getElem_toList]; exact hxq)
          subst hpq
          rw [hPc, heq] at hqe
          exact Bool.noConfusion hqe
        · rw [hmax] at hxm
          exact binders_disj_of_nodup hn (by simpa using hP) (by simpa using hi) hPi x hxP
            (by rw [Array.getElem_toList]; exact hxm)
    case vc14 =>
      rename_i pref cur suff he a b ctx s ha hinv hst heq alt hnot hca
      have hc := cond_of_not (by assumption) (fun _ => rfl) (by assumption)
      have hm : cur ∈ alts := by rw [Array.mem_def, he]; simp
      subst hca
      cases cur with
      | default k => exact hc.2.1 k hm
      | ctorAlt info k => exact hnot info k rfl
      | alt _ _ _ h => nomatch h
    case vc15 =>
      rename_i pref cur suff he a b ctx s ha hinv hst hneq
      show a.push cur = _
      subst ha
      simp [List.filter_append, hneq]
    case vc16 =>
      rename_i pref cur suff he a b ctx s ha hinv hst hneq
      obtain ⟨hP, hPc⟩ := @hcur pref suff cur he
      have hPi : pref.length ≠ i := fun h => by
        subst h
        rw [← hPc, ← hmax, Code.alphaEqv_refl hexpr] at hneq
        exact hneq rfl
      simp only [List.length_append, List.length_singleton]
      rw [hinv]
      omega
  · have h0 : alts.size = 0 := by omega
    vcgen [LCNF.addDefaultAlt] invariants
      · fun _ _ (_ : Array (Alt .impure) × Bool) _ _ => False
    all_goals
      first
      | (subst_vars; exact ⟨_, rfl, LCtxFrame.refl _ _⟩)
      | (
          simp only [SimpCaseSpec.addDefaultAlt]
          repeat' split
          all_goals first | rfl | contradiction | (rcases alts with ⟨alts⟩; simp)
          done
        )
      | (exfalso; have hc := cond_of_not (by assumption) (fun _ => rfl) (by assumption); omega)
      | (exfalso; assumption)

theorem simplifyCases_lctx
    (hexpr : ExprEqvSpec)
    (c : Cases .impure) (hh : Code.Hygienic (.cases c)) (hk : Code.ImpureTypesKnown (.cases c))
    (post : Code .impure → CompilerM.Assn)
    : ⦃fun ctx s =>
      Code.InLCtx s.lctx (.cases c)
        ∧ ∀ s',
          EOut (.cases c) (SimpCaseSpec.simplifyCases c) s s'
            → post (SimpCaseSpec.simplifyCases c) ctx s'⦄
      LCNF.simplifyCases c
      ⦃post⦄ := by
  rw [CompilerM.triple_iff]
  rintro ctx s₀ ⟨hl, hpost⟩
  have hhyg := AltsHyg.of_hygienic hh hk
  have hsub := Alts.binders_sublist_of_sublist (filterUnreachable_sublist c.alts)
  have hbc : Code.binders (.cases c) = Alts.binders c.alts.toList := Code.binders_cases c
  have hfh : AltsHyg (filterUnreachable c.alts) := ⟨
    fun a ha => hhyg.types a (mem_of_mem_filterUnreachable ha),
    fun a ha => hhyg.nodup a (mem_of_mem_filterUnreachable ha),
    fun a ha b hb =>
      hhyg.fresh a (mem_of_mem_filterUnreachable ha) b (mem_of_mem_filterUnreachable hb)
  ⟩
  have ha := addDefaultAlt_lctx hexpr _ hfh (hsub.nodup (hbc ▸ hh.1)) s₀
  have ht : ⦃fun _ s => s = s₀⦄
      LCNF.simplifyCases c
      ⦃fun r _ s =>
        r = SimpCaseSpec.simplifyCases c
          ∧ ∃ l,
            s = { s₀ with lctx := l } ∧ LCtxFrame
              (fun x =>
                x ∈ Alts.binders (filterUnreachable c.alts).toList
                  ∧ x ∉ Alts.binders (simplifiedAlts c).toList)
              s₀.lctx l⦄ := by
    unfold LCNF.simplifyCases
    dsimp only
    vcgen [-addDefaultAlt_spec]
    all_goals
      first
      | exact ‹_ ∧ ∃ l, _›.2
      | (simp_all (config := { zetaDelta := true }) [SimpCaseSpec.simplifyCases]; done)
      | done
  have := CompilerM.triple_iff.1 ht ctx s₀ rfl
  split at this
  · rename_i r s' hr
    obtain ⟨rfl, l, rfl, hfr⟩ := this
    have hlc : ∀ a ∈ simplifiedAlts c, Code.InLCtx l a.getCode := fun a ha' => by
      obtain ⟨a', ha'', he⟩ := simplifiedAlts_mem ha'
      have := Alts.all_iff.1 ((Code.inLCtx_cases _).1 hl) a' (by simpa using ha'')
      rw [he]
      refine Code.InLCtx.frame hfr (fun x hx hx' => hx'.2 ?_) this
      rw [← he] at hx
      exact (Alts.binders_sublist_of_mem (by simpa using ha')).subset hx
    refine hpost _ ⟨l, rfl, hfr.mono fun x hx => hbc ▸ hsub.subset hx.1, ?_⟩
    have he := simplifyCases_cases c
    generalize SimpCaseSpec.simplifyCases c = r at he ⊢
    rcases he with rfl | ⟨a, ha', rfl⟩ | rfl
    · exact trivial
    · exact hlc a ha'
    · grind [Code.inLCtx_cases, Cases.alts_updateAlts, Alts.all_iff]
  · exact this

/-! ## `Code.simpCase` -/

/-- The facts that `Code.simpCase` needs of its input `c` in `s`. -/
structure SPre (c : Code .impure) (s : CompilerM.State) : Prop where
  inl : Code.InLCtx s.lctx c
  hyg : Code.Hygienic c
  types : Code.TypesClosed c
  known : Code.ImpureTypesKnown c
  norc : Code.NoRC c

/-- The local context specification of `Code.simpCase`. -/
abbrev SimpCaseL (c : Code .impure) : Prop :=
  ∀ post : Code .impure → CompilerM.Assn,
    ⦃fun ctx s =>
      SPre c s
        ∧ ∀ s',
          EOut c (SimpCaseSpec.Code.simpCase c) s s' → post (SimpCaseSpec.Code.simpCase c) ctx s'⦄
    c.simpCase
    ⦃post⦄

theorem alts_simpCase_lctx (hexpr : ExprEqvSpec)
    : ∀ (alts : List (Alt .impure)),
      (∀ a ∈ alts, SimpCaseL a.getCode)
        → ∀ post : List (Alt .impure) → CompilerM.Assn,
          ⦃fun ctx s =>
            EPreA alts s
              ∧ (∀ a ∈ alts,
                Code.Hygienic a.getCode ∧ Code.ImpureTypesKnown a.getCode ∧ Code.NoRC a.getCode)
              ∧ ∀ s',
                EOutA alts
                    (alts.map fun a => Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode))
                    s s'
                  → post
                    (alts.map fun a => Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode))
                    ctx s'⦄
          alts.mapM (·.mapCodeM (·.simpCase))
          ⦃post⦄
  | [], _, post => by
    rw [List.mapM_nil]
    vcgen
    rename_i _ _ hpost
    exact hpost _ ⟨_, rfl, LCtxFrame.refl _ _, trivial⟩
  | a :: alts, ih, post => by
    have ha := ih a List.mem_cons_self
    have has := alts_simpCase_lctx hexpr alts (fun b hb => ih b (List.mem_cons_of_mem _ hb))
    clear ih
    rw [List.mapM_cons]
    simp only [Alt.mapCodeM] at has ⊢
    vcgen [-Code.simpCase_spec]
    · rename_i hp hf _
      have h := hf a List.mem_cons_self
      exact ⟨hp.head.inl, h.1, hp.head.types, h.2.1, h.2.2⟩
    · rename_i hp _ _ _ ho; exact hp.tail ho
    all_goals
      first
      | (rename_i hp hf _ _ _ b hb; exact (hf b (List.mem_cons_of_mem _ hb)).1)
      | (rename_i hp hf _ _ _ b hb; exact (hf b (List.mem_cons_of_mem _ hb)).2.1)
      | (rename_i hp hf _ _ _ b hb; exact (hf b (List.mem_cons_of_mem _ hb)).2.2)
      | (
          rename_i hp hf hpost _ ho _ hos
          exact hpost _
            (EOutA.cons hp ho
              (fun x hx => ((Code.sc_simpCase a.getCode).facts hexpr).binders.subset hx)
              hos)
        )

theorem SPre.epre {c : Code .impure} {s : CompilerM.State} (h : SPre c s) : EPre c s :=
  ⟨h.inl, h.hyg.1, h.types⟩

theorem EPre.jp_b
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (h : EPre (.jp ⟨j, n, ps, t, b⟩ k) s)
    : EPre b s := by
  have hn := h.nodup
  have ht := h.types
  simp only [Code.TypesClosed] at ht
  simp only [Code.binders] at hn
  rw [List.nodup_append, List.nodup_append, List.nodup_cons] at hn
  exact ⟨Code.InLCtx.jpBody h.inl, hn.1.2.1, ht.2.1⟩

/-- `simpCase` on a join point: the value, its update, the continuation. -/
theorem EOut.jp_bwk
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ s₃ : CompilerM.State} (hp : EPre (.jp ⟨j, n, ps, t, b⟩ k) s) (hb : EOut b b' s s₁)
    (hb' : ∀ x ∈ Code.binders b', x ∈ Code.binders b)
    (hk : EOut k k' { s₁ with lctx := s₁.lctx.addFunDecl ⟨j, n, ps, t, b'⟩ } s₃)
    : EOut (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k') s s₃ := by
  obtain ⟨hpk, hps, hjb, hdk, hdp, -⟩ := hp.jp
  obtain ⟨l₁, rfl, hfr₁, hl₁⟩ := hb
  obtain ⟨l₃, rfl, hfr₃, hl₃⟩ := hk
  have hw := LCtxFrame.addFunDecl (· = j) l₁ ⟨j, n, ps, t, b'⟩ rfl fun _ => hps
  refine ⟨
    l₃,
    rfl,
    ((hfr₁.mono fun x hx => ?_).trans (hw.mono fun x hx => ?_)).trans (hfr₃.mono fun x hx => ?_),
    ?_
  ⟩
  · simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]; exact .inr (.inr (.inl hx))
  · simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]; exact .inl hx
  · simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]; exact .inr (.inr (.inr hx))
  refine Code.inLCtx_jp.2 ⟨?_, fun q hq => ?_, ?_, hl₃⟩
  · show (l₃.funDecls .impure)[j]? = _
    rw [hfr₃.funs j fun h => (hdk j h).1 rfl, LCtx.funDecls_addFunDecl]
    exact Std.HashMap.getElem?_insert_self
  · have hq' : q.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hq
    have h₃ : q.fvarId ∉ Code.binders k := fun h => (hdk _ h).2.1 hq'
    have h₂ : ¬ q.fvarId = j := (hdp _ hq').1
    have h₁ : q.fvarId ∉ Code.binders b := (hdp _ hq').2
    rw [hfr₃.params _ h₃, hfr₃.lets _ h₃, hw.params _ h₂, hw.lets _ h₂, hfr₁.params _ h₁,
      hfr₁.lets _ h₁]
    exact Code.InLCtx.jpParam hp.inl q hq
  · refine Code.InLCtx.frame hfr₃ (fun x hx hx' => (hdk x hx').2.2 (hb' x hx)) ?_
    exact Code.InLCtx.frame hw (fun x hx he => hjb (he ▸ hb' x hx)) hl₁

theorem EPre.jp_k
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    {s s₁ : CompilerM.State} (hp : EPre (.jp ⟨j, n, ps, t, b⟩ k) s) (hb : EOut b b' s s₁)
    : EPre k { s₁ with lctx := s₁.lctx.addFunDecl ⟨j, n, ps, t, b'⟩ } := by
  obtain ⟨hpk, hps, hjb, hdk, hdp, -⟩ := hp.jp
  obtain ⟨l₁, rfl, hfr₁, -⟩ := hb
  have hw := LCtxFrame.addFunDecl (· = j) l₁ ⟨j, n, ps, t, b'⟩ rfl fun _ => hps
  refine ⟨
    Code.InLCtx.frame hw
      (fun x hx he => (hdk x hx).1 he)
      (Code.InLCtx.frame hfr₁ (fun x hx hx' => (hdk x hx).2.2 hx') hpk.inl),
    hpk.nodup,
    hpk.types
  ⟩

theorem SPre.cases_alts {c : Cases .impure} {s : CompilerM.State} (h : SPre (.cases c) s)
    : EPreA c.alts.toList s
      ∧ ∀ a ∈ c.alts.toList,
        Code.Hygienic a.getCode ∧ Code.ImpureTypesKnown a.getCode ∧ Code.NoRC a.getCode := by
  refine ⟨
    ⟨(Code.inLCtx_cases _).1 h.inl, by simpa [Code.binders_cases] using h.hyg.1, ?_⟩,
    fun a ha => ⟨
      h.hyg.alt (by simpa using ha),
      ((Code.impureTypesKnown_cases _).1 h.known).2 a (by simpa using ha),
      (Code.noRC_cases c).1 h.norc a (by simpa using ha)
    ⟩
  ⟩
  have := h.types
  rcases c with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.TypesClosed] at this
  exact this.2

theorem Code.simpCase_lctx_all (hexpr : ExprEqvSpec) : ∀ c : Code .impure, SimpCaseL c := by
  intro c
  induction c using LCNF.Code.simpCase.induct
  all_goals intro post
  case case3 | case4 | case5 | case6 =>
    vcgen [LCNF.Code.simpCase]
    rename_i hp hpost
    rw [SimpCaseSpec.Code.simpCase.eq_def] at hpost
    exact hpost _ (EOut.refl hp.epre)
  case case7 ps f args k ih =>
    have := ih
    vcgen [LCNF.Code.simpCase, -Code.simpCase_spec]
    · rename_i hp _
      have hi := hp.inl
      have ht := hp.types
      have hk := hp.known
      have hh := hp.hyg
      have hhk : Code.Hygienic k :=
        ⟨hh.1.sublist (List.sublist_append_right _ _), fun y hy hm => by
          by_cases hmem : y ∈ ps.toList.map (·.fvarId)
          · exact (List.nodup_append.1 hh.1).2.2 y hmem y hm rfl
          · exact hh.2 y (hy.imp (fun h => .inr ⟨hmem, h⟩) id) (List.mem_append_right _ hm)⟩
      exact ⟨hi.2, hhk, ht.2, hk.2, hp.norc.2⟩
    · rename_i hp hpost s₁ ho
      rw [SimpCaseSpec.Code.simpCase.eq_def] at hpost
      simp only [Code.updateCont!] at hpost ⊢
      obtain ⟨l, rfl, hfr, hl⟩ := ho
      have hdisj := (List.nodup_append.1 hp.hyg.1).2.2
      refine hpost _ ⟨l, rfl, hfr.mono fun x hx => List.mem_append_right _ hx, fun p hpm => ?_, hl⟩
      have hnp : p.fvarId ∉ Code.binders k := fun hk => hdisj p.fvarId (List.mem_map_of_mem hpm) p.fvarId hk rfl
      rw [hfr.params _ hnp, hfr.lets _ hnp]
      exact hp.inl.1 p hpm
  case case8 decl k ih =>
    have := ih
    vcgen [LCNF.Code.simpCase, -Code.simpCase_spec]
    · rename_i hp _
      have hi := hp.inl
      have ht := hp.types
      have hk := hp.known
      exact ⟨hi.2, hp.hyg.let_cont, ht.2, hk.2, hp.norc.2⟩
    · rename_i hp hpost s₁ ho
      rw [SimpCaseSpec.Code.simpCase.eq_def] at hpost
      simp only [Code.updateCont!] at hpost ⊢
      exact hpost _ (ho.let_keep hp.epre)
  case case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    have := ih
    vcgen [LCNF.Code.simpCase, -Code.simpCase_spec]
    · rename_i hp _
      exact ⟨
        hp.inl.2,
        hp.hyg.cont rfl (fun _ hx => .inr (.inr hx)) fun _ hx => hx,
        hp.types.2,
        hp.known.2,
        hp.norc.2
      ⟩
    · rename_i hp hpost s₁ ho
      rw [SimpCaseSpec.Code.simpCase.eq_def] at hpost
      simp only [Code.updateCont!] at hpost ⊢
      exact hpost _ (EOut.cont rfl (fun h => ⟨trivial, h⟩) ho)
  case case2 decl k ihb ihk =>
    rcases decl with ⟨j, n, ps, t, b⟩
    have := ihb
    have := ihk
    vcgen [LCNF.Code.simpCase, -Code.simpCase_spec]
    · rename_i hp _
      have ht := hp.types
      have hk := hp.known
      have hr := hp.norc
      simp only [Code.TypesClosed] at ht
      exact ⟨(EPre.jp_b hp.epre).inl, hp.hyg.jp_value, ht.2.1, hk.2.1, hr.2.1⟩
    · rename_i hp _ s₁ ho
      have ht := hp.types
      have hk := hp.known
      have hr := hp.norc
      simp only [Code.TypesClosed] at ht
      exact ⟨(EPre.jp_k hp.epre ho).inl, hp.hyg.jp_cont, ht.2.2, hk.2.2, hr.2.2⟩
    · rename_i hp hpost s₁ ho s₃ hok
      rw [SimpCaseSpec.Code.simpCase.eq_def] at hpost
      simp only [FunDecl.fvarId, FunDecl.binderName, FunDecl.params, FunDecl.type, FunDecl.value]
        at hpost ⊢
      simp only [Code.updateFun!]
      exact hpost _
        (EOut.jp_bwk hp.epre ho
          (fun x hx => ((Code.sc_simpCase b).facts hexpr).binders.subset hx)
          hok)
  case case1 c ih =>
    refine ⟨fun ctx s h => ?_⟩
    have hhyg := h.1.hyg
    have hkn := h.1.known
    have hfacts :=
      SimpCaseFacts.cases_map SimpCaseSpec.Code.simpCase c fun a _ =>
        (Code.sc_simpCase a.getCode).facts hexpr
    have hhyg' := hfacts.hygienic hhyg
    have hkn' : Code.ImpureTypesKnown (.cases (c.updateAlts (c.alts.map fun a =>
        Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode)))) := by
      refine (Code.impureTypesKnown_cases _).2 ⟨?_, fun a' ha' => ?_⟩
      · rw [show (c.updateAlts _).resultType = c.resultType by cases c; rfl]
        exact ((Code.impureTypesKnown_cases _).1 hkn).1
      rw [Cases.alts_updateAlts] at ha'
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 ha'
      rw [Alt.getCode_updateCode]
      exact Code.simpCase_impureTypesKnown a.getCode
        (((Code.impureTypesKnown_cases _).1 hkn).2 a ha)
    have hsc := simplifyCases_lctx hexpr _ hhyg' hkn'
    have hm
        : ∀ post : Array (Alt .impure) → CompilerM.Assn,
          ⦃fun ctx s =>
            EPreA c.alts.toList s
              ∧ (∀ a ∈ c.alts.toList,
                Code.Hygienic a.getCode ∧ Code.ImpureTypesKnown a.getCode ∧ Code.NoRC a.getCode)
              ∧ ∀ s',
                EOutA c.alts.toList
                    (c.alts.toList.map fun a =>
                      Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode))
                    s s'
                  → post
                    (c.alts.map fun a =>
                      Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode))
                    ctx s'⦄
          c.alts.mapMonoM (·.mapCodeM (·.simpCase))
          ⦃post⦄ := by
      intro post
      have :=
        alts_simpCase_lctx hexpr c.alts.toList
          (fun a ha => ih a (Array.mem_toList_iff.1 ha))
          (fun r => post r.toArray)
      rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
      vcgen
      · exact ‹EPreA _ _›
      · rename_i hf _ b hb; exact (hf b hb).1
      · rename_i hf _ b hb; exact (hf b hb).2.1
      · rename_i hf _ b hb; exact (hf b hb).2.2
      · rename_i hpost _ ho
        have e
            : ({
                 toList :=
                   c.alts.toList.map fun a =>
                     Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode)
               }
                : Array (Alt .impure))
              = c.alts.map fun a =>
                Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode) := by
          apply Array.ext'; simp
        rw [e]
        exact hpost _ ho
    refine (?_ : ⦃fun ctx s =>
      SPre (.cases c) s
        ∧ ∀ s',
          EOut (.cases c) (SimpCaseSpec.Code.simpCase (.cases c)) s s'
            → post (SimpCaseSpec.Code.simpCase (.cases c)) ctx s'⦄
      LCNF.Code.simpCase (.cases c)
      ⦃post⦄).le_wp ctx s h
    vcgen [LCNF.Code.simpCase, -Code.simpCase_spec, -simplifyCases_spec]
    · exact (SPre.cases_alts ‹_›).1
    · rename_i hp _ b hb; exact ((SPre.cases_alts hp).2 b hb).1
    · rename_i hp _ b hb; exact ((SPre.cases_alts hp).2 b hb).2.1
    · rename_i hp _ b hb; exact ((SPre.cases_alts hp).2 b hb).2.2
    · rename_i hp _ s₁ ho
      obtain ⟨l, rfl, -, hl⟩ := ho
      refine (Code.inLCtx_cases _).2 ?_
      rw [Cases.alts_updateAlts, Array.toList_map]
      exact hl
    · rename_i hp hpost s₁ ho s₂ ho₂
      rw [simpCase_cases] at hpost
      generalize SimpCaseSpec.simplifyCases _ = r at hpost ho₂
      refine hpost _ ?_
      obtain ⟨l₁, rfl, hfr₁, -⟩ := ho
      obtain ⟨l₂, rfl, hfr₂, hl₂⟩ := ho₂
      refine ⟨
        l₂,
        rfl,
        (hfr₁.mono fun x hx => by rw [Code.binders_cases]; exact hx).trans
          (hfr₂.mono fun x hx => hfacts.binders.subset hx),
        hl₂
      ⟩
  all_goals first | exact ⟨fun _ _ h => nomatch h.1.norc.root⟩ | done

end Lean.Compiler.LCNF.SimpCaseSpec
