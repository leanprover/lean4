module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJump
import all Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJump

/-!
The cases of the typing proof of the output of `expandResetReuse` for `dec`, `jmp`, join points and
`cases`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

theorem convJI_congr {TT' : TTMap} {ji : JInfo} (h : ∀ t, IsTok ji.ctx t → TT' t = TT t)
    : convJI L ρ TT' fs ji = convJI L ρ TT fs ji := by
  have hf : FlagOf TT' ji.ctx = FlagOf TT ji.ctx := by
    funext y
    apply propext
    constructor
    · rintro ⟨t, r, ht, hr, rfl⟩; exact ⟨t, r, ht, by rw [← h t ht]; exact hr, rfl⟩
    · rintro ⟨t, r, ht, hr, rfl⟩; exact ⟨t, r, ht, by rw [h t ht]; exact hr, rfl⟩
  have ht : (cX L ρ TT' ji.ctx).toks = (cX L ρ TT ji.ctx).toks := by
    funext t
    simp only [cX]
    split
    · rename_i h'; rw [h t h']
    · rfl
  simp only [convJI, hf, ht]

/--
The facts of a context in which the input context `Γ` is weakened, or from which variables are
consumed.
-/
theorem cX_dropsTo_sub
    {Γ Γ₁ : RcCtx} (hri : ∀ q t, ρ q = some t → Γ q = none) (hdom : ∀ y, Γ y = none → Γ₁ y = none)
    (htok : ∀ t, IsTok Γ₁ t → IsTok Γ t)
    : (cX L ρ TT Γ).DropsTo (cX L ρ TT Γ₁) :=
  cX_dropsTo_of htok (factsOf_sub_of hri hdom htok)

theorem typed_dec
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {x : FVarId} {n : Nat}
    {check persistent : Bool} {objs? : Option Nat}
    {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    (hT : TT.toT x = none) (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.dec x n check persistent objs? k h)
      (.dec x n check persistent objs? k' h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @dec _ _ _ _ _ _ _ i Γ₁ Γ₂ hx hm hd₁ hwf hpers hchk hobj hobjs hk =>
    have hTx : TT x = none := by simpa [TTMap.toT] using hT
    have hnt : i.mode.isTok = false := by
      cases e : i.mode.isTok
      · rfl
      · have := hi₀.toks x (tok_of_tokMode hx e); rw [hTx] at this; cases this
    have hF := hi₀.hF
    have hxF : ¬ FlagOf TT Γ₀ x := fun e => by rw [hF x e] at hx; cases hx
    have hΓ₁ : (Γ₁ = Γ₀ ∧ i.mode = .nonref) ∨ (Γ₀.consumeN x n = some Γ₁ ∧ i.mode ≠ .nonref) := by
      grind [Mode.isTok]
    have hW₁ : Weak Γ₀ Γ₁ ∧ ∀ t, IsTok Γ₁ t ↔ IsTok Γ₀ t := by
      rcases hΓ₁ with ⟨rfl, -⟩ | ⟨h1, -⟩
      · exact ⟨.refl _, fun _ => Iff.rfl⟩
      · exact ⟨consumeN_weak h1, consumeN_tok h1⟩
    obtain ⟨hW₁, htok₁⟩ := hW₁
    have hdom₁ : ∀ y, Γ₀ y = none → Γ₁ y = none := fun _ => hW₁.dom
    have htok₂ : ∀ t, IsTok Γ₂ t ↔ IsTok Γ₀ t := fun t => (dt_tok hd₁ t).symm.trans (htok₁ t)
    have hdom₂ : ∀ y, Γ₀ y = none → Γ₂ y = none := fun _ => (hW₁.trans hd₁.weak).dom
    have hinv : Inv L rs ns fs TT ρ J J' Γ₂ k k' :=
      hi₀.cont rfl rfl hi₀.lets.2 hi₀.annot.2.2 hi₀.rsok
        (fun _ _ h => h)
        id hwf (hi₀.cons.weak (hW₁.trans hd₁.weak)) hdom₂
        (fun t h => ⟨(htok₂ t).1 h, rfl⟩)
        (fun _ _ h => h)
        (fun _ _ _ _ _ => rfl)
        (fun t r hr j hj => by
          obtain ⟨j₁, hj₁, -, -, -, hm₁⟩ := dt_back hd₁ hj
          have ht₁ : IsTok Γ₁ t := by
            by_cases e : j₁.mode = .token
            · exact ⟨j₁, hj₁, e⟩
            · exfalso
              cases e₀ : Γ₀ t with
              | none => rw [hdom₁ t e₀] at hj₁; cases hj₁
              | some j₀ =>
                have h0 := (hi₀.ttok t r hr).2 j₀ e₀
                obtain ⟨j', hj', hm'⟩ := (htok₁ t).2 ⟨j₀, e₀, h0⟩
                rw [hj₁] at hj'
                cases hj'
                exact e hm'
          obtain ⟨j', hj', hm'⟩ := ht₁
          rw [hj₁] at hj'
          cases hj'
          exact hm₁.2 hm')
        (hi₀.noShape.weak (hW₁.trans hd₁.weak))
    have hres := ih Γ₂ hinv hk
    have hF₂ : FlagOf TT Γ₂ = FlagOf TT Γ₀ := flagOf_congr htok₂
    simp only [oΓ, hF₂] at hres
    have hres' : RcTypedTok S rt rl? J' (cΓ (FlagOf TT Γ₀) fs Γ₂) (cX L ρ TT Γ₀) k' :=
      .weaken (RcCtx.DropsTo.refl _) (cΓ_wf hwf)
        (cX_dropsTo_sub (fun q t h => (hi₀.ri q t h).1) hdom₂ fun t h => (htok₂ t).1 h) hres
    have hF₁ : ∀ y, FlagOf TT Γ₀ y → Γ₁ y = none := fun y h => hdom₁ y (hF y h)
    refine .dec (Γ₁ := cΓ (FlagOf TT Γ₀) fs Γ₁) (cΓ_some hx hnt) ?_ (cΓ_dropsTo hd₁ hF₁) (cΓ_wf hwf)
      (by simpa using hpers)
      (fun hc => .inl (isPtr_fgt hi₀.cons hi₀.fsub hx (hi₀.annot.2.1 hc) (hchk hc)))
      (fun hne => by simpa using hobj (by simpa using hne))
      (fun s hs => by
        obtain ⟨c, hc, h1, h2⟩ := hobjs s hs
        refine ⟨c, ?_, h1, h2⟩
        have hxr : x ∉ fs := hi₀.annot.1 (by simp [hs])
        rw [fgt_ctor]
        simp [hxr, hc])
      hres'
    rcases hΓ₁ with ⟨rfl, hmn⟩ | ⟨h1, hmn⟩
    · simp_all [fgt_mode, VarInfo.IsObj]
    · have hc' := cΓ_consumeN (rs := fs) h1 hF
      simp only [fgt_mode]
      revert hnt hmn hc'
      cases i.mode <;> simp [Mode.isTok]

theorem typed_decT
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {t : FVarId} {n : Nat}
    {check persistent : Bool} {objs? : Option Nat}
    {h h' : Purity.impure = Purity.impure} {k k' : Code .impure} {r : TokR}
    (hT : TT t = some r) (ih : Goal S rt rl? L rs ns fs (TT.set t none) ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.dec t n check persistent objs? k h) (.del t k' h') := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @dec _ _ _ _ _ _ _ i Γ₁ Γ₂ hx hm hd₁ hwf hpers hchk hobj hobjs hk =>
    have hmt : i.mode = .token := (hi₀.ttok t r hT).2 i hx
    have htk : IsTok Γ₀ t := ⟨i, hx, hmt⟩
    rw [hmt] at hm
    obtain ⟨-, -, -, rfl⟩ := hm
    have hF := hi₀.hF
    have htF : ¬ FlagOf TT Γ₀ t := fun e => by rw [hF t e] at hx; cases hx
    have htok₁ : ∀ t', IsTok (Γ₀.set t none) t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := by
      grind [IsTok, RcCtx.set]
    have htok₂ : ∀ t', IsTok Γ₂ t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := fun t' =>
      (dt_tok hd₁ t').symm.trans (htok₁ t')
    have hdom₁ : ∀ y, Γ₀ y = none → (Γ₀.set t none) y = none := fun _ => (Weak.set_none _ _).dom
    have hdom₂ : ∀ y, Γ₀ y = none → Γ₂ y = none := fun _ => ((Weak.set_none _ _).trans hd₁.weak).dom
    have hTT : ∀ t' r', (TT.set t none) t' = some r' → TT t' = some r' := by grind [TTMap.set]
    have hinv : Inv L rs ns fs (TT.set t none) ρ J J' Γ₂ k k' :=
      hi₀.cont rfl rfl hi₀.lets.2 hi₀.annot.2.2 hi₀.rsok
        (fun _ _ h => h)
        id hwf (hi₀.cons.weak ((Weak.set_none _ _).trans hd₁.weak)) hdom₂
        (fun t' h => by
          obtain ⟨h1, h2⟩ := (htok₂ t').1 h
          exact ⟨h1, by simp [TTMap.set, h2]⟩)
        hTT
        (fun j ji hj hall _ =>
          convJI_congr fun t' ht' => by
            have : t' ≠ t := by rintro rfl; have := hall t' ht'; simp [TTMap.set] at this
            simp [TTMap.set, this])
        (fun t' r' hr' j hj => by
          have ht' : t' ≠ t := by rintro rfl; simp at hr'
          obtain ⟨j₁, hj₁, -, -, -, hm₁⟩ := dt_back hd₁ hj
          simp only [rcCtx_set_ne ht'] at hj₁
          exact hm₁.2 ((hi₀.ttok t' r' (hTT t' r' hr')).2 j₁ hj₁))
        (hi₀.noShape.weak ((Weak.set_none _ _).trans hd₁.weak))
    have hres := ih Γ₂ hinv hk
    simp only [oΓ] at hres
    have hFF : ∀ y, FlagOf (TT.set t none) Γ₂ y → FlagOf TT Γ₀ y := by
      rintro y ⟨t', r', ht', hr', rfl⟩
      exact ⟨t', r', ((htok₂ t').1 ht').1, hTT t' r' hr', rfl⟩
    have hΓ : (cΓ (FlagOf TT Γ₀) fs Γ₀).DropsTo (cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂) := by
      rw [← cΓ_set_tok htk htF]
      exact cΓ_dropsTo' hd₁ (fun y hy => hdom₁ y (hF y hy)) hFF
    have hX : ((cX L ρ TT Γ₀).setTok t none).DropsTo (cX L ρ (TT.set t none) Γ₂) := by
      refine ⟨fun t' ti' h => ?_, fun y f' hy => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · simp only [cX] at h
        split at h
        · rename_i h2
          obtain ⟨h3, h4⟩ := (htok₂ t').1 h2
          refine ⟨ti', ?_, rfl, rfl, fun _ h => h⟩
          simp only [TokCtx.setTok, cX, h4, ↓ reduceIte, h3]
          simpa [TTMap.set, h4] using h
        · cases h
      · exact factsOf_sub_of
          (fun q t h => (hi₀.ri q t h).1)
          hdom₂
          (fun t' h => ((htok₂ t').1 h).1)
          y f' hy
    refine .del (cX_toks_eq htk hT) (.weaken hΓ (cΓ_wf hwf) hX hres)

theorem typed_jmp {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {j : FVarId}
    {as : Array (Arg .impure)}
    : Goal S rt rl? L rs ns fs TT ρ J J' (.jmp j as) (.jmp j as) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @jmp _ _ ji Γ₁ hji hlen hfit hcons hbb hd₁ =>
    have htok₁ := consumeArgsWith_tok hcons
    have hdom₁ : ∀ {y}, Γ₀ y = none → Γ₁ y = none := (consumeArgsWith_weak hcons).dom
    have htokj : ∀ t, IsTok ji.ctx t ↔ IsTok Γ₀ t := fun t => (dt_tok hd₁ t).symm.trans (htok₁ t)
    have hcj : Cons L rs ns ji.ctx := hi₀.cons.weak ((consumeArgsWith_weak hcons).trans hd₁.weak)
    obtain ⟨fs₀, hfs, hJ'⟩ := hi₀.jrel j ji hji hcj (fun t h => hi₀.toks t ((htokj t).1 h))
    have hbl : BorrowArgsLive Γ₁ ji.params.toList as.toList := by
      refine borrowArgsLive_of_backed (fun p hp hb q hq => ?_) hbb
      obtain ⟨k, hk, hr⟩ := hi₀.jbacks j ji hji p hp hb q hq
      obtain ⟨k₁, hk₁, -, -, -, hm⟩ := dt_back hd₁ hk
      refine ⟨k₁, hk₁, ?_⟩
      have : k.mode ≠ .token := by intro h; rw [VarInfo.IsRef, h] at hr; exact hr
      unfold VarInfo.IsLive
      split
      · rename_i h; exact this (hm.2 h)
      · trivial
    have hnt := consumeArgsWith_nt (by simpa using hlen) hcons hbl
    refine .jmp hJ' rfl (by simpa [convJI] using hlen) (cΓ_argsFit hfit hnt)
      (cΓ_consumeArgsWith hcons hi₀.hF) (cΓ_borrowArgsBacked hbb)
      (dt_trans
        (cΓ_dropsTo' hd₁
          (fun y hy => hdom₁ (hi₀.hF y hy))
          (fun y ⟨t, r, ht, hr, hf⟩ => ⟨t, r, (htokj t).1 ht, hr, hf⟩))
        (cΓ_mono hfs))
      ⟨fun t ti' h => ?_, fun y q i h _ => ?_⟩
    · simp only [convJI, cX] at h
      split at h
      · rename_i h2
        refine ⟨ti', ?_, rfl, rfl, fun _ h => h⟩
        simp only [cX, (htokj t).1 h2, ↓ reduceIte]
        exact h
      · cases h
    · exact factsOf_sub_of
        (fun q t h => (hi₀.ri q t h).1)
        (fun y hy => hd₁.weak.dom (hdom₁ hy))
        (fun t h => (htokj t).1 h)
        y _ h

/-! ## `cases` -/

/-- `a` is an alternative with code `k`. -/
def AltHas (k : Code .impure) : Alt .impure → Prop
  | .ctorAlt _ k' _ => k' = k
  | .default k' => k' = k
  | .alt _ _ k' _ => k' = k

theorem altHas_mem {k : Code .impure}
    : ∀ {as : List (Alt .impure)},
      (∃ a ∈ as, AltHas k a)
        → (Code.binders k).Sublist (Alts.binders as) ∧ (Alts.LetsIn L as → Code.LetsIn L k)
          ∧ (Alts.RsOk rs ns as → Code.RsOk rs ns k)
          ∧ (∀ t n, Alts.ReusesSized t n as → Code.ReusesSized t n k)
          ∧ (Alts.ResetsSized as → Code.ResetsSized k)
  | [], ⟨_, ha, _⟩ => by cases ha
  | a :: as, ⟨a', ha', hk⟩ => by
    rcases List.mem_cons.1 ha' with rfl | hm
    · cases a' <;> simp only [AltHas] at hk <;> subst hk
        <;> simp only [Alts.binders, Alts.RsOk, Alts.ReusesSized, Alts.ResetsSized]
        <;> exact
          ⟨List.sublist_append_left _ _, fun h => h.1, fun h => h.1, fun _ _ h => h.1, fun h => h.1⟩
    · obtain ⟨h1, h2, h4, h5, h6⟩ := altHas_mem ⟨a', hm, hk⟩
      cases a <;> simp only [Alts.binders, Alts.RsOk, Alts.ReusesSized, Alts.ResetsSized]
        <;> exact ⟨
          h1.trans (List.sublist_append_right _ _),
          fun h => h2 h.2,
          fun h => h4 h.2,
          fun t n h => h5 t n h.2,
          fun h => h6 h.2
        ⟩

theorem Alts.noReuseAnnot_ctor {d : FVarId} {info : CtorInfo} {k : Code .impure} {h : _}
    : ∀ {as : List (Alt .impure)},
      Alts.NoReuseAnnot rs ns d as → Alt.ctorAlt info k h ∈ as
        → Code.NoReuseAnnot (rs.filter (· ≠ d)) ns k
  | [], _, hm => by cases hm
  | a :: as, ha, hm => by
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact ha.1
    · cases a <;> exact Alts.noReuseAnnot_ctor ha.2 hm'

theorem Alts.noReuseAnnot_default {d : FVarId} {k : Code .impure}
    : ∀ {as : List (Alt .impure)},
      Alts.NoReuseAnnot rs ns d as → Alt.default k ∈ as → Code.NoReuseAnnot rs ns k
  | [], _, hm => by cases hm
  | a :: as, ha, hm => by
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact ha.1
    · cases a <;> exact Alts.noReuseAnnot_default ha.2 hm'

/-- The goals of the alternatives of a `cases` on `d`, which a constructor alternative refines. -/
def AltsGoal
    (S : Sigs) (rt : Expr) (rl? : Option ResultLayout) (L : LetVals) (rs ns fs : List FVarId)
    (d : FVarId) (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx) (J' : RcJCtxTok)
    (as₀ as' : List (Alt .impure))
    : Prop :=
  (∀ info k' h,
      Alt.ctorAlt info k' h ∈ as'
        → ∃ k, Alt.ctorAlt info k h ∈ as₀ ∧ Goal S rt rl? L rs ns (fs.filter (· ≠ d)) TT ρ J J' k k')
    ∧ (∀ k', Alt.default k' ∈ as' → ∃ k, Alt.default k ∈ as₀ ∧ Goal S rt rl? L rs ns fs TT ρ J J' k k')

theorem cons_refine {Γ : RcCtx} {x : FVarId} {info : CtorInfo} (hc : Cons L rs ns Γ)
    : Cons L rs ns (Γ.refine x info) := by
  refine cons_of_sub hc fun y j hy => ?_
  rw [refine_apply] at hy
  split at hy
  · subst y
    obtain ⟨i, e, rfl⟩ := Option.map_eq_some_iff.1 hy
    refine ⟨i, e, by unfold refInfo; split <;> rfl, ?_, ?_⟩
    · rintro ⟨n, b, hn⟩
      unfold refInfo at hn
      split at hn
      · exact ⟨n, b, hn⟩
      · simp only at hn
        split at hn
        · exact ⟨n, b, hn⟩
        · cases hn
    · grind [VarInfo.IsRef, refInfo]
  · exact ⟨j, hy, rfl, id, id⟩

theorem refine_mode
    {Γ : RcCtx} {x : FVarId} {info : CtorInfo} {y : FVarId} {j : VarInfo}
    (h : (Γ.refine x info) y = some j)
    : ∃ i, Γ y = some i ∧ (j.mode = .token → i.mode = .token) := by
  rw [refine_apply] at h
  split at h
  · subst y
    obtain ⟨i, e, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨i, e, ?_⟩
    unfold refInfo
    split
    · exact id
    · grind
  · exact ⟨j, h, id⟩

theorem cΓ_notTok
    {F : FVarId → Prop} {Γ : RcCtx} {y : FVarId} {i : VarInfo} (h : cΓ F rs Γ y = some i)
    : i.mode ≠ .token := by
  unfold cΓ at h
  split at h
  · grind [fgt_mode, Mode.isTok]
  · grind [flagInfo]

theorem typed_cases
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {tn : Name} {crt : Expr} {d : FVarId}
    {alts alts' : List (Alt .impure)}
    (ih : AltsGoal S rt rl? L rs ns fs d TT ρ J J' alts alts')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.cases ⟨tn, crt, d, ⟨alts⟩⟩)
      (.cases ⟨tn, crt, d, ⟨alts'⟩⟩) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @cases _ i hx hl hig hwf hctor hdef =>
    change Γ₀ d = some i at hx
    change ∀ (info : CtorInfo) (k : Code .impure) (h : _),
        Alt.ctorAlt info k h ∈ alts → ¬ i.Excludes info → (Γ₀.refine d info).WF
      at hwf
    change ∀ (info : CtorInfo) (k : Code .impure) (h : _),
        Alt.ctorAlt info k h ∈ alts → ¬ i.Excludes info → RcTyped S rt rl? J (Γ₀.refine d info) k
      at hctor
    change ∀ (k : Code .impure), Alt.default k ∈ alts → RcTyped S rt rl? J Γ₀ k at hdef
    have hnt : i.mode.isTok = false := isTok_of_live hl
    have hdF : ¬ FlagOf TT Γ₀ d := fun e => by rw [hi₀.hF d e] at hx; cases hx
    have ht' : ∀ i', Γ₀ d = some i' → i'.mode.isTok = false := fun i' h => by
      rw [hx] at h; cases h; exact hnt
    have hTd : ∀ r, TT d = some r → False := fun r hr => by
      have := (hi₀.ttok d r hr).2 i hx
      rw [this] at hnt
      cases hnt
    have hsub := fun {k : Code .impure} (h : ∃ a ∈ alts, AltHas k a) =>
      altHas_mem (L := L) (rs := rs) (ns := ns) h
    have hsub' := fun {k : Code .impure} (h : ∃ a ∈ alts', AltHas k a) =>
      (altHas_mem (L := L) (rs := rs) (ns := ns) h).1
    have hret
        : ∀ info,
          RcTypedTok S rt rl? J' (oΓ TT (fs.filter (· ≠ d)) (Γ₀.refine d info))
              (cX L ρ TT (Γ₀.refine d info))
            = RcTypedTok S rt rl? J' ((oΓ TT fs Γ₀).refine d info) (cX L ρ TT Γ₀) := by
      intro info
      have hF : FlagOf TT (Γ₀.refine d info) = FlagOf TT Γ₀ := flagOf_congr (refine_tok ht')
      simp only [oΓ, hF, cΓ_refine_filter hdF ht' hi₀.noShape.at]
      rw [cX_congr refine_dom (refine_tok ht') (fun _ _ => rfl)]
    have hfgt : fgt fs d i = i := by
      unfold fgt
      split
      · rename_i hd; rw [← hi₀.noShape d hd.1 i hx]
      · rfl
    refine .cases (i := i) (by show oΓ TT fs Γ₀ d = _; rw [← hfgt]; exact cΓ_some hx hnt) hl hig
      (fun info k' h hm hex => ?_)
      (fun info k' h hm hex => ?_)
      (fun k' hm => ?_)
    · change Alt.ctorAlt info k' h ∈ alts' at hm
      change ((oΓ TT fs Γ₀).refine d info).WF
      obtain ⟨k, hk, -⟩ := ih.1 info k' h hm
      have := hwf info k h hk hex
      simp only [oΓ]
      rw [← cΓ_refine_filter hdF ht' hi₀.noShape.at]
      exact cΓ_wf this
    · change Alt.ctorAlt info k' h ∈ alts' at hm
      change RcTypedTok S rt rl? J' ((oΓ TT fs Γ₀).refine d info) (cX L ρ TT Γ₀) k'
      obtain ⟨k, hk, hg⟩ := ih.1 info k' h hm
      rw [← hret]
      obtain ⟨hb, hl', hr, hs, hz⟩ := hsub ⟨_, hk, rfl⟩
      refine hg _
        (hi₀.contS hb (hsub' ⟨_, hm, rfl⟩)
          (fun y hy => (List.mem_filter.1 hy).1)
          (fun y hy hyf =>
            List.mem_filter.2 ⟨
              hyf,
              by
                have := hi₀.bfresh y (hb.subset hy)
                simp only [decide_eq_true_eq]
                rintro rfl
                rw [hx] at this
                cases this
            ⟩)
          (hl' hi₀.lets.2) (Alts.noReuseAnnot_ctor hi₀.annot hk) (hr hi₀.rsok)
          (fun t n h => hs t n h)
          (fun h => hz h)
          (hwf info k h hk hex) (cons_refine hi₀.cons)
          (fun y hy => by
            have := refine_dom (x := d) (info := info) (Γ := Γ₀) y
            rw [hy] at this
            simpa using this)
          (fun t h => ⟨(refine_tok ht' t).1 h, rfl⟩)
          (fun _ _ h => h)
          (fun _ _ _ _ _ => rfl)
          (fun t r hr j hj => ?_)
          (fun y hy j hj => by
            obtain ⟨hy, hyd⟩ := List.mem_filter.1 hy
            have hyd : y ≠ d := by simpa using hyd
            rw [refine_apply] at hj
            simp only [hyd, ↓ reduceIte] at hj
            exact hi₀.noShape y hy j hj))
        (hctor info k h hk hex)
      obtain ⟨i₀, hi₀', hm'⟩ := refine_mode hj
      by_cases e : t = d
      · subst e; exact (hTd r hr).elim
      · rw [refine_apply] at hj; simp only [e, ↓ reduceIte] at hj; exact (hi₀.ttok t r hr).2 j hj
    · change Alt.default k' ∈ alts' at hm
      obtain ⟨k, hk, hg⟩ := ih.2 k' hm
      obtain ⟨hb, hl', hr, hs, hz⟩ := hsub ⟨_, hk, rfl⟩
      exact hg _
        (hi₀.contS hb (hsub' ⟨_, hm, rfl⟩)
          (fun _ h => h)
          (fun _ _ h => h)
          (hl' hi₀.lets.2) (Alts.noReuseAnnot_default hi₀.annot hk) (hr hi₀.rsok)
          (fun t n h => hs t n h)
          (fun h => hz h)
          hi₀.wf hi₀.cons
          (fun _ h => h)
          (fun t h => ⟨h, rfl⟩)
          (fun _ _ h => h)
          (fun _ _ _ _ _ => rfl)
          (fun t r hr => (hi₀.ttok t r hr).2)
          hi₀.noShape)
        (hdef k hk)

/-! ## Join points -/

theorem wf_bindParams
    {Γ : RcCtx} {backs : FVarId → List FVarId} {ps : List (Param .impure)}
    (hwf : Γ.WF) (hfr : ∀ p ∈ ps, Γ p.fvarId = none)
    (hb : ∀ p ∈ ps,
      p.borrow → ∀ q ∈ backs p.fvarId, ∃ j, Γ q = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty)
    : (Γ.bindParams backs ps).WF := by
  have back : ∀ q j, Γ q = some j → Γ.bindParams backs ps q = some j := by
    intro q j hq
    rcases RcCtx.bindParams_apply (backs := backs) (Γ := Γ) (ps := ps) q with h | ⟨p, hp, rfl, _⟩
    · rw [h, hq]
    · rw [hfr p hp] at hq; cases hq
  intro y i n e qs hy hm q hq
  rcases RcCtx.bindParams_apply (backs := backs) (Γ := Γ) (ps := ps) y with h | ⟨p, hp, rfl, h⟩
  · rw [h] at hy
    obtain ⟨j, hj, hl, hig⟩ := hwf y i n e qs hy hm q hq
    exact ⟨j, back q j hj, hl, hig⟩
  · grind [RcCtx.paramInfo, RcCtx.paramMode]

theorem bindParams_tok_iff
    {Γ : RcCtx} {backs : FVarId → List FVarId} {ps : List (Param .impure)}
    (hfr : ∀ p ∈ ps, Γ p.fvarId = none)
    (t : FVarId)
    : IsTok (Γ.bindParams backs ps) t ↔ IsTok Γ t := by
  refine ⟨bindParams_tok t, fun ⟨i, hi, hm⟩ => ⟨i, ?_, hm⟩⟩
  rcases RcCtx.bindParams_apply (backs := backs) (Γ := Γ) (ps := ps) t with h | ⟨p, hp, rfl, _⟩
  · rw [h, hi]
  · rw [hfr p hp] at hi; cases hi

theorem bindParams_of_ctx
    {Γ : RcCtx} {backs : FVarId → List FVarId} {ps : List (Param .impure)}
    (hfr : ∀ p ∈ ps, Γ p.fvarId = none)
    {y : FVarId} {i : VarInfo} (h : Γ y = some i)
    : Γ.bindParams backs ps y = some i := by
  rcases RcCtx.bindParams_apply (backs := backs) (Γ := Γ) (ps := ps) y with e | ⟨p, hp, rfl, _⟩
  · rw [e, h]
  · rw [hfr p hp] at h; cases h

theorem cons_bindParams
    {Γ : RcCtx} {backs : FVarId → List FVarId} {ps : List (Param .impure)}
    (hc : Cons L rs ns Γ) (hrs : ∀ p ∈ ps, p.fvarId ∉ rs) (hLp : ∀ p ∈ ps, L p.fvarId = none)
    : Cons L rs ns (Γ.bindParams backs ps) := by
  have pt
      : ∀ y i,
        Γ.bindParams backs ps y = some i
          → Γ y = some i ∨ ∃ p ∈ ps, y = p.fvarId ∧ i = RcCtx.paramInfo backs p := by
    intro y i h
    rcases RcCtx.bindParams_apply (backs := backs) (Γ := Γ) (ps := ps) y with e | ⟨p, hp, rfl, e⟩
    · rw [e] at h; exact .inl h
    · rw [e] at h; cases h; exact .inr ⟨p, hp, rfl, rfl⟩
  refine ⟨fun y i h he => ?_, fun y i h hr => ?_, fun y i h hy hn => ?_, fun y i h => ?_⟩
  · rcases pt y i h with h | ⟨p, -, rfl, rfl⟩
    · exact hc.excl y i h he
    · obtain ⟨n, b, hn⟩ := he
      simp only [RcCtx.paramInfo, RcCtx.paramMode] at hn
      split at hn
      · split at hn <;> cases hn
      · cases hn
  · rcases pt y i h with h | ⟨p, -, rfl, rfl⟩
    · exact hc.ref y i h hr
    · grind [RcCtx.paramInfo, RcCtx.paramMode, VarInfo.IsRef]
  · rcases pt y i h with h | ⟨p, hp, rfl, rfl⟩
    · exact hc.rsty y i h hy hn
    · exact absurd hy (hrs p hp)
  · rcases pt y i h with h | ⟨p, hp, rfl, -⟩
    · exact hc.noSelf y i h
    · intro j hh e; rw [hLp p hp] at e; cases e

theorem cΓ_isSome {F : FVarId → Prop} {Γ : RcCtx} {y : FVarId} (h : (cΓ F rs Γ y).isSome)
    : NT Γ y ∨ (Γ y = none ∧ F y) := by
  unfold cΓ at h
  split at h
  · rename_i i hi
    split at h
    · cases h
    · rename_i ht; exact .inl ⟨i, hi, by simpa using ht⟩
  · grind

theorem binders_jp
    (j : FVarId) (bn : Name) (ps : Array (Param .impure)) (ty : Expr) (b k : Code .impure)
    : Code.binders (.jp ⟨j, bn, ps, ty, b⟩ k)
      = j :: (ps.toList.map (·.fvarId) ++ Code.binders b ++ Code.binders k) := by
  simp [Code.binders]

/-- The invariant at the continuation of a join point. -/
theorem Inv.jpk
    {Γ : RcCtx} {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {ty : Expr}
    {b b' k k' : Code .impure}
    (hi : Inv L rs ns fs TT ρ J J' Γ (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps, ty, b'⟩ k'))
    (ji : JInfo) (hps : ji.params = ps) (hsub : ∀ y, (ji.ctx y).isSome → (Γ y).isSome)
    (hbk : ∀ p ∈ ps.toList,
      p.borrow → ∀ q ∈ ji.backs p.fvarId, ∃ j, ji.ctx q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
    {J'₁ : RcJCtxTok}
    (hrel : Cons L rs ns ji.ctx → (∀ t, IsTok ji.ctx t → (TT t).isSome)
      → J'₁ j = some (convJI L ρ TT fs ji))
    (hother : ∀ i, i ≠ j → J'₁ i = J' i)
    (hfj : ∀ x ∈ Code.binders k', ∀ ji', J'₁ j = some ji' → ji'.ctx x = none ∧ ji'.toks x = none)
    (hsubj : ∀ ji',
      J'₁ j = some ji'
        → (∀ y, (ji'.ctx y).isSome → (ji.ctx y).isSome ∨ Γ y = none)
          ∧ (∀ y, (ji'.toks y).isSome → (ji.ctx y).isSome))
    : Inv L rs ns fs TT ρ (fun i => if i = j then some ji else J i) J'₁ Γ k k' := by
  have hB := binders_jp j bn ps ty b k
  have hB' := binders_jp j bn ps ty b' k'
  have hsk : (Code.binders k).Sublist (Code.binders (.jp ⟨j, bn, ps, ty, b⟩ k)) := by
    rw [hB]; exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
  have hsk' : (Code.binders k').Sublist (Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k')) := by
    rw [hB']; exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
  have hnd' := hi.nd
  rw [hB', List.nodup_cons] at hnd'
  have hjk' : ∀ x ∈ Code.binders k', x ≠ j := fun x hx e => hnd'.1 (by subst e; simp [hx])
  have hctxk : ∀ x ∈ Code.binders k, ji.ctx x = none := fun x hx => by
    cases e : ji.ctx x with
    | none => rfl
    | some _ => have := hsub x (by simp [e]); rw [hi.bfresh x (hsk.subset hx)] at this; cases this
  exact { hi with
    lets := hi.lets.2.2
    annot := hi.annot.2
    rsok := hi.rsok.2.2
    fbind := fun y hy => hi.fbind y (hsk.subset hy)
    sized := fun t r h hr => (hi.sized t r h hr).2
    ri := fun q t h => ⟨(hi.ri q t h).1, fun hm => (hi.ri q t h).2 (hsk.subset hm)⟩
    pe := fun y i j q h hy hL hm => hi.pe y i j q h hy hL (hsk.subset hm)
    flag := fun t r hr => ⟨(hi.flag t r hr).1, fun hm => (hi.flag t r hr).2 (hsk'.subset hm)⟩
    nd := hsk'.nodup hi.nd
    ndi := hsk.nodup hi.ndi
    bfresh := fun x hx => hi.bfresh x (hsk.subset hx)
    fresh := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hi.fresh x (hsk'.subset hx)
      refine ⟨h1, by rw [hother x (hjk' x hx)]; exact h2, fun j' ji' hj' => ?_⟩
      by_cases e : j' = j
      · subst e; exact hfj x hx ji' hj'
      · rw [hother j' e] at hj'; exact h3 j' ji' hj'
    jrel := fun j' ji' hj' hc ht => by
      by_cases e : j' = j
      · subst e; simp only [↓ reduceIte, Option.some.injEq] at hj'; subst hj'
        exact ⟨fs, fun _ h => h, hrel hc ht⟩
      · simp only [e, ↓ reduceIte] at hj'; rw [hother j' e]; exact hi.jrel j' ji' hj' hc ht
    jbacks := fun j' ji' hj' p hp hb q hq => by
      by_cases e : j' = j
      · subst e; simp only [↓ reduceIte, Option.some.injEq] at hj'; subst hj'
        obtain ⟨k, h1, h2, -⟩ := hbk p (hps ▸ hp) hb q hq; exact ⟨k, h1, h2⟩
      · simp only [e, ↓ reduceIte] at hj'; exact hi.jbacks j' ji' hj' p hp hb q hq
    jdom := fun j' ji' hj' x hx => by
      by_cases e : j' = j
      · subst e; simp only [↓ reduceIte, Option.some.injEq] at hj'; subst hj'; exact hctxk x hx
      · simp only [e, ↓ reduceIte] at hj'; exact hi.jdom j' ji' hj' x (hsk.subset hx)
    ttok := fun t r hr => ⟨fun hm => (hi.ttok t r hr).1 (hsk.subset hm), (hi.ttok t r hr).2⟩
    jsub := fun j' ji' hj' => by
      by_cases e : j' = j
      · subst e; exact ⟨ji, by simp, hsubj ji' hj'⟩
      · rw [hother j' e] at hj'
        obtain ⟨ji₀, h1, h2⟩ := hi.jsub j' ji' hj'
        exact ⟨ji₀, by simp [e, h1], h2⟩
    rsz := hi.rsz.2
    rng := fun q t h hm => hi.rng q t h (hsk.subset hm) }

theorem typed_jp
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {j : FVarId} {bn : Name}
    {ps : Array (Param .impure)} {ty : Expr}
    {b b' k k' : Code .impure} (ihb : Goal S rt rl? L rs ns fs TT ρ J J' b b')
    (ihk : ∀ (J₁ : RcJCtx) (J'₁ : RcJCtxTok), Goal S rt rl? L rs ns fs TT ρ J₁ J'₁ k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps, ty, b'⟩ k') := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @jp _ _ ji hJ hps hsub htokc hctc hwfc hfr hbk hb hk =>
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at hJ hps hfr hbk hb hk
    have hB := binders_jp j bn ps ty b k
    have hB' := binders_jp j bn ps ty b' k'
    have hjb' : j ∈ Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k') := by rw [hB']; simp
    have hpb : ∀ p ∈ ps.toList, p.fvarId ∈ Code.binders (.jp ⟨j, bn, ps, ty, b⟩ k) := fun p hp => by
      rw [hB]
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inl (.inl ⟨p, hp, rfl⟩))
    have hpb'
        : ∀ p ∈ ps.toList, p.fvarId ∈ Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k') := fun p hp => by
      rw [hB']
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inl (.inl ⟨p, hp, rfl⟩))
    have hfrj : ∀ p ∈ ps.toList, ji.ctx p.fvarId = none := fun p hp => (hfr p hp).1
    have hjtok : ∀ t, IsTok ji.ctx t → IsTok Γ₀ t := by
      rintro t ⟨i, hi', hm⟩
      obtain ⟨i', hi''⟩ := Option.isSome_iff_exists.1 (hsub t (by simp [hi']))
      exact ⟨i', hi'', (htokc t i i' hi' hi'').1 hm⟩
    have hctx0 : ∀ y, Γ₀ y = none → ji.ctx y = none := fun y hy => by
      cases e : ji.ctx y with
      | none => rfl
      | some _ => have := hsub y (by simp [e]); rw [hy] at this; cases this
    have hFj : ∀ y, FlagOf TT ji.ctx y → FlagOf TT Γ₀ y := fun y ⟨t, r, ht, hr, hf⟩ =>
      ⟨t, r, hjtok t ht, hr, hf⟩
    by_cases hcon : Cons L rs ns ji.ctx ∧ ∀ t, IsTok ji.ctx t → (TT t).isSome
    · -- the join point is typed
      have hnd' := hi₀.nd
      rw [hB'] at hnd'
      have hnf : ∀ x ∈ Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k'), ¬ FlagOf TT ji.ctx x :=
        fun x hx hf => hi₀.notFlag hx (hFj x hf)
      have hfx
          : ∀ x ∈ Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k'),
            cΓ (FlagOf TT ji.ctx) fs ji.ctx x = none ∧ (cX L ρ TT ji.ctx).toks x = none := by
        intro x hx
        have h0 := hctx0 x (hi₀.fresh x hx).1
        exact ⟨cΓ_none h0 (hnf x hx), cX_toks_none fun ⟨_, h, _⟩ => by rw [h0] at h; cases h⟩
      refine .jp (convJI L ρ TT fs ji) (hi₀.fresh j hjb').2.1 hps ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rcases cΓ_isSome hy with ⟨i, hi', hnt⟩ | ⟨hn, hf⟩
        · obtain ⟨i', hi''⟩ := Option.isSome_iff_exists.1 (hsub y (by simp [hi']))
          have : i'.mode.isTok = false := by
            cases e : i'.mode.isTok
            · rfl
            · have :=
                (htokc y i i' hi' hi'').2
                  (by rcases i' with ⟨m, _, _⟩; cases m <;> simp_all [Mode.isTok])
              rw [this] at hnt
              cases hnt
          simp [oΓ, cΓ_some hi'' this]
        · have hf0 := hFj y hf
          simp [oΓ, cΓ_flag (hi₀.hF y hf0) hf0]
      · intro y i i' h h'
        exact iff_of_false (cΓ_notTok h) (cΓ_notTok h')
      · intro t ht
        simp only [convJI, cX] at ht ⊢
        split at ht
        · rename_i h2; simp only [hjtok t h2, ↓ reduceIte]; exact ht
        · cases ht
      · refine JInfoTok.wf_of_cΓ hwfc
          (fun p hp => hfx p.fvarId (hpb' p (by simpa [hps] using hp)))
          (fun p hp hpb q hq => by
            obtain ⟨k₀, h1, h2, h3⟩ := hbk p (by simpa [hps] using hp) hpb q hq
            exact ⟨_, cΓ_some h1 (isTok_of_ref h2), by simpa using h2, by simpa using h3⟩)
          trivial
          (fun t r ht hr => ⟨ht, hctx0 _ (hi₀.flag t r hr).1, ⟨t, r, ht, hr, rfl⟩⟩)
          (fun y i q₀ h' hy hL => by
            obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy
            refine ⟨iy, hiy, ?_⟩
            cases e : iy.mode.isTok
            · rfl
            · exact absurd hL (hi₀.tokL y (hjtok y (tok_of_tokMode hiy e)) i q₀ h'))
          (fun q hq _ => by
            obtain ⟨iq, hiq⟩ := Option.isSome_iff_exists.1 hq
            exact ⟨iq, hiq, fun e => ⟨tok_of_tokMode hiq e, hcon.2 q (tok_of_tokMode hiq e)⟩⟩)
          (fun y q i h hq => by
            obtain ⟨-, -, hq'⟩ := factsOf_some h
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
            rw [hps] at hp; rw [hfrj p hp] at hq'; cases hq')
      · intro p hp
        have h0 := hi₀.bfresh _ (hpb p hp)
        exact ⟨
          cΓ_none h0 (hi₀.notFlag (hpb' p hp)),
          cX_toks_none fun ⟨_, h, _⟩ => by rw [h0] at h; cases h
        ⟩
      · -- the body
        have hsb : (Code.binders b).Sublist (Code.binders (.jp ⟨j, bn, ps, ty, b⟩ k)) := by
          rw [hB]
          exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
            (List.sublist_cons_self _ _)
        have hsb' : (Code.binders b').Sublist (Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k')) := by
          rw [hB']
          exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
            (List.sublist_cons_self _ _)
        have hndi := hi₀.ndi
        rw [hB, List.nodup_cons, List.append_assoc, List.nodup_append] at hndi
        have hnd'' := hnd'
        rw [List.nodup_cons, List.append_assoc, List.nodup_append] at hnd''
        have hpbb : ∀ x ∈ Code.binders b, ∀ p ∈ ps.toList, x ≠ p.fvarId := fun x hx p hp e =>
          hndi.2.2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_append_left _ hx) e.symm
        have hpbb' : ∀ x ∈ Code.binders b', ∀ p ∈ ps.toList, x ≠ p.fvarId := fun x hx p hp e =>
          hnd''.2.2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_append_left _ hx) e.symm
        let Γb := ji.ctx.bindParams ji.backs ps.toList
        have hfrb : ∀ p ∈ ps.toList, ji.ctx p.fvarId = none := hfrj
        have htokb : ∀ t, IsTok Γb t ↔ IsTok ji.ctx t := bindParams_tok_iff hfrb
        have hnotp : ∀ {y}, (∀ p ∈ ps.toList, y ≠ p.fvarId) → Γb y = ji.ctx y := fun hy =>
          RcCtx.bindParams_not_mem (fun hm => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hy p hp rfl)
        have hnotp0
            : ∀ {y}, Γ₀ y = none → (∀ p ∈ ps.toList, y ≠ p.fvarId) → Γb y = none := fun h0 hy => by
          rw [hnotp hy]; exact hctx0 _ h0
        have hparam : ∀ {y}, (Γb y).isSome → (ji.ctx y).isSome ∨ ∃ p ∈ ps.toList, y = p.fvarId := by
          intro y hy
          by_cases e : ∃ p ∈ ps.toList, y = p.fvarId
          · exact .inr e
          · simp only [not_exists, not_and] at e; rw [hnotp e] at hy; exact .inl hy
        have hLp : ∀ p ∈ ps.toList, L p.fvarId = none := hi₀.lets.1
        have binv : Inv L rs ns fs TT ρ J J' Γb b b' :=
          hi₀.step (fun y => ∃ p ∈ ps.toList, y = p.fvarId) hsb hsb' (fun _ h => h) (fun _ _ h => h)
            (fun y hS h0 => hnotp0 h0 fun p hp e => hS ⟨p, hp, e⟩)
            (fun y ⟨p, hp, e⟩ => e ▸ ⟨hpb p hp, fun hm => hpbb _ hm p hp rfl⟩)
            (fun y ⟨p, hp, e⟩ => e ▸ ⟨hpb' p hp, fun hm => hpbb' _ hm p hp rfl⟩)
            hi₀.lets.2.1 hi₀.annot.1 hi₀.rsok.2.1 hi₀.rsz.1
            (wf_bindParams hwfc hfrb fun p hp hb q hq => by
              obtain ⟨k₀, h1, h2, -⟩ := hbk p hp hb q hq
              exact ⟨k₀, h1, by unfold VarInfo.IsLive; unfold VarInfo.IsRef at h2; split <;> simp_all,
                not_ignored_of_possibleRef (hcon.1.ref q k₀ h1 h2)⟩)
            (cons_bindParams hcon.1 hi₀.rsok.1 hLp)
            (fun y hy i h => by
              have hyp : ∀ p ∈ ps.toList, y ≠ p.fvarId := fun p hp e =>
                hi₀.rsok.1 p hp (e ▸ hi₀.fsub y hy)
              rw [hnotp hyp] at h
              obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (hsub y (by simp [h]))
              exact (hctc y i i' h hi').elim id fun e => e.trans (hi₀.noShape y hy i' hi'))
            (fun t r h hr => (hi₀.sized t r (hjtok t ((htokb t).1 h)) hr).1)
            (fun t h => hcon.2 t ((htokb t).1 h))
            (fun t h => hi₀.tokL t (hjtok t ((htokb t).1 h)))
            (fun t r h => hi₀.ab t r (hjtok t ((htokb t).1 h)))
            (fun q t h => by
              obtain ⟨h1, h2⟩ := hi₀.ri q t h
              exact ⟨hnotp0 h1 fun p hp e => h2 (e ▸ hpb p hp), fun hm => h2 (hsb.subset hm)⟩)
            (fun y i j' q h' hy hL hm => by
              rcases hparam (by rw [hy]; rfl) with hy' | ⟨p, hp, rfl⟩
              · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hsub y hy')
                exact hi₀.pe y i₀ j' q h' hi₀' hL (hsb.subset hm)
              · rw [hLp p hp] at hL; cases hL)
            (fun t r hr => by
              obtain ⟨h1, h2⟩ := hi₀.flag t r hr
              exact ⟨hnotp0 h1 fun p hp e => h2 (e ▸ hpb' p hp), fun hm => h2 (hsb'.subset hm)⟩)
            hi₀.jrel
            (fun t r hr => by
              obtain ⟨h1, h2⟩ := hi₀.ttok t r hr
              refine ⟨fun hm => h1 (hsb.subset hm), fun i hti => ?_⟩
              have hnp : ∀ p ∈ ps.toList, t ≠ p.fvarId := fun p hp e => h1 (e ▸ hpb p hp)
              rw [hnotp hnp] at hti
              obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (hsub t (by simp [hti]))
              exact (htokc t i i' hti hi').2 (h2 i' hi'))
            (fun q t h hm => hi₀.rng q t h (hsb.subset hm))
        have hres := ihb Γb binv hb
        have hF : FlagOf TT Γb = FlagOf TT ji.ctx := flagOf_congr htokb
        simp only [oΓ, hF] at hres
        rw [cΓ_bindParams (fun p hp hf => hnf _ (hpb' p hp) hf)] at hres
        have hbc
            : (convJI L ρ TT fs ji).bodyCtx
              = (cΓ (FlagOf TT ji.ctx) fs ji.ctx).bindParams ji.backs ps.toList := by
          simp [JInfoTok.bodyCtx, convJI, hps]
        rw [hbc]
        have hwfb : ((cΓ (FlagOf TT ji.ctx) fs ji.ctx).bindParams ji.backs ps.toList).WF := by
          rw [← cΓ_bindParams (fun p hp hf => hnf _ (hpb' p hp) hf)]; exact cΓ_wf binv.wf
        refine .weaken (RcCtx.DropsTo.refl _) hwfb
          ⟨fun t ti' h => ?_, fun y f h => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ hres
        · refine ⟨ti', ?_, rfl, rfl, fun _ h => h⟩
          simp only [JInfoTok.bodyTokCtx, convJI, cX] at h ⊢
          split at h
          · rename_i h2; simp only [(htokb t).1 h2, ↓ reduceIte]; exact h
          · cases h
        · simp only [JInfoTok.bodyTokCtx, convJI]
          refine factsOf_sub
            (fun y' j' q h' hy hL => ?_)
            (fun y' j' q h' hy hL hq => ?_)
            (fun y' j' q h' _ _ hq _ => ?_)
            (fun t h => (htokb t).1 h)
            y f h
          · rcases hparam hy with hy' | ⟨p, hp, rfl⟩
            · exact hy'
            · rw [hLp p hp] at hL; cases hL
          · rcases hparam hy with hy' | ⟨p, hp, rfl⟩
            · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hsub y' hy')
              have hq' := hi₀.pe y' i₀ j' q h' hi₀' hL
              have : ∀ p ∈ ps.toList, q ≠ p.fvarId := fun p hp e => hq' (e ▸ hpb p hp)
              rw [hnotp this] at hq
              exact hq
            · rw [hLp p hp] at hL; cases hL
          · cases e : ji.ctx q with
            | none => rfl
            | some i₀ =>
              have := bindParams_of_ctx (backs := ji.backs) hfrb e
              change (ji.ctx.bindParams ji.backs ps.toList q).isSome = false at hq
              rw [this] at hq
              cases hq
      · -- the continuation
        show RcTypedTok S rt rl? (fun i => if i = j then some (convJI L ρ TT fs ji) else J' i) _ _ k'
        refine ihk _ _ Γ₀
          (hi₀.jpk ji hps hsub hbk
            (fun _ _ => by simp)
            (fun i hi => by simp [hi])
            (fun x hx ji' hj' => ?_)
            (fun ji' hj' => ?_))
          hk
        · simp only [↓ reduceIte, Option.some.injEq] at hj'
          subst hj'
          have hx' : x ∈ Code.binders (.jp ⟨j, bn, ps, ty, b'⟩ k') := by rw [hB']; simp [hx]
          exact hfx x hx'
        · simp only [↓ reduceIte, Option.some.injEq] at hj'
          subst hj'
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · rcases cΓ_isSome hy with ⟨i, hi', -⟩ | ⟨-, hf⟩
            · exact .inl (by simp [hi'])
            · exact .inr (hi₀.hF y (hFj y hf))
          · simp only [convJI, cX] at hy
            split at hy
            · rename_i h2; obtain ⟨i, hi', -⟩ := h2; simp [hi']
            · cases hy
    · -- a dead join point
      refine .jpDead (hi₀.fresh j hjb').2.1 ?_
      refine ihk _ _ Γ₀
        (hi₀.jpk ji hps hsub hbk
          (fun hc ht => absurd ⟨hc, ht⟩ hcon)
          (fun _ _ => rfl)
          (fun x _ ji' hj' => ?_)
          (fun ji' hj' => ?_))
        hk
      · rw [(hi₀.fresh j hjb').2.1] at hj'; cases hj'
      · rw [(hi₀.fresh j hjb').2.1] at hj'; cases hj'

end

end Lean.Compiler.LCNF.ERSpec
