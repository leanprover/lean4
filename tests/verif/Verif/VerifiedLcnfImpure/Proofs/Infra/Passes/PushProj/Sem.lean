module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Safe
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpRenames
import all Lean.Compiler.LCNF.Basic

/-!
`pushProj` refines the Impure-level semantics. The relation `TRefines` instantiates `PushClosed` of
`Proofs/Infra/Passes/PushProj/Code.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec
open Sem.Impure

/-- `T` refines `S` at the Impure level, on pre-RC code whose sets follow their allocations. -/
def TRefines (S T : Code .impure) : Prop :=
  Code.NoRC S → (∃ o, Code.SetsFollow o S)
    → ∀ sig Δ J ρ t Q, Code.Wp sig Δ J ρ t Q S → Code.Wp sig Δ J ρ t Q T

theorem TRefines.refl (c : Code .impure) : TRefines c c := fun _ _ _ _ _ _ _ _ => id

theorem TRefines.trans
    {a b c : Code .impure} (h₁ : TRefines a b) (h₁' : Preserves a b) (h₂ : TRefines b c)
    : TRefines a c := fun hrc ⟨o, hsf⟩ sig Δ J ρ t Q h =>
  h₂ (h₁'.allH _ hrc) ⟨o, h₁'.follow o hsf⟩ sig Δ J ρ t Q (h₁ hrc ⟨o, hsf⟩ sig Δ J ρ t Q h)

theorem TRefines.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : TRefines T T')
    : TRefines (attachCodeDecl d T) (attachCodeDecl d T') := by
  intro hrc ⟨o, hsf⟩ sig Δ J ρ t Q hw
  cases d with
  | «let» decl =>
    let .let K hK hty hk := hw
    exact .let K hK hty fun t' r hr =>
      h hrc.2 ⟨_, hsf⟩ sig Δ J _ t' Q (hk t' r hr)
  | letValues ps f args =>
    let .letValues K hvs hcall hk := hw
    exact .letValues K hvs hcall fun t' rvs hrvs =>
      h hrc.2 ⟨none, hsf⟩ sig Δ J _ t' Q (hk t' rvs hrvs)
  | jp decl =>
    simp only [attachCodeDecl] at hrc hsf hw ⊢
    rcases decl with ⟨j, n, ps, ty, b⟩
    exact Code.Wp.jp_of_refine (fun _ _ _ _ _ => id)
      (fun Jj => h hrc.2.2 ⟨none, hsf.2⟩ sig Δ _ ρ t Q) hw
  | uset | sset =>
    cases hw <;> constructor <;> first | assumption | exact h hrc.2 ⟨o, hsf.2⟩ sig Δ J _ t Q ‹_›
  | oset | setTag | inc | dec | del =>
    exact hrc.1.elim
  | «fun» _ h => nomatch h

theorem TRefines.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr} {b b' k : Code .impure}
    (h : TRefines b b')
    : TRefines (.jp ⟨j, n, ps, ty, b⟩ k) (.jp ⟨j, n, ps, ty, b'⟩ k) :=
  fun hrc ⟨_, hsf⟩ sig Δ _ _ _ Q hw =>
    Code.Wp.jp_of_refine
      (fun _ _ _ _ _ => h hrc.2.1 ⟨none, hsf.1⟩ sig Δ _ _ _ Q)
      (fun _ => id) hw

theorem TRefines.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => TRefines) cs.alts.toList alts'.toList)
    : TRefines (.cases cs) (.cases (cs.updateAlts alts')) := fun hrc ⟨_, hsf⟩ sig Δ J ρ t Q hw =>
  Code.Wp.cases_of_altsRel (R := TRefines) (Cases.typeName_updateAlts ..)
    (by rw [Cases.discr_updateAlts]) (by rw [Cases.alts_updateAlts]; exact h)
    (fun a ha _ _ hr =>
      hr ((Code.noRC_cases _).1 hrc a (Array.mem_toList_iff.1 ha))
        ⟨none, (Code.setsFollow_cases _ _).1 hsf a (Array.mem_toList_iff.1 ha)⟩
        sig Δ J ρ t Q)
    hw

/-! ## Moving a projection or partial application into the alternatives -/

section Sink

variable {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}

theorem sink_impureWp
    {sig : Sigs} {Δ : Env} {Q : Impure.Post}
    (hd : cs.discr ≠ b.fvarId)
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K
        → Code.NoRC (K.foldr attachCodeDecl (.cases cs))
        → ∀ (o : Option FVarId),
          (∀ x, o = some x → ¬ LetValue.fv b.value x)
            → Code.SetsFollow o (K.foldr attachCodeDecl (.cases cs))
            → ∀ (J : JEnv) (ρ : ValEnv) (t : Impure.Trace) (r : Val),
              r.HasTy b.type
                → (∀ t' (K' : Impure.Post), K' t' r → LetValue.wp sig Δ ρ b.type b.value t' K')
                → Code.Wp sig Δ J (ρ.set b.fvarId r) t Q (K.foldr attachCodeDecl (.cases cs))
                → Code.Wp sig Δ J ρ t Q (K.foldr attachCodeDecl (.cases (cs.updateAlts alts')))
  | [], _, _, _, _, _, J, ρ, t, r, hty, hv, hw => by
    simp only [List.foldr_nil] at hw ⊢
    refine Code.Wp.cases_of_altsRel (Cases.typeName_updateAlts ..)
      (by rw [Cases.discr_updateAlts, ValEnv.set_ne _ _ hd])
      (by rw [Cases.alts_updateAlts]; exact halts)
      (fun a _ a' _ hr hk => ?_)
      hw
    rcases hr with he | ⟨he, hnf⟩
    · rw [he]
      simp only [impureWp_unfold]
      exact hv t _ ⟨hty, hk⟩
    · rw [he]; exact (Code.Wp.set_of_not_fv hnf r).1 hk
  | e :: K, hK, hrc, o, ho, hsf, J, ρ, t, r, hty, hv, hw => by
    have ⟨hbind, hfv⟩ := hK e List.mem_cons_self
    have hK' : SinkPast b K := fun e' he' => hK e' (List.mem_cons_of_mem _ he')
    cases e with
    | «let» d =>
      obtain ⟨hne, hbv⟩ := hbind d.fvarId rfl
      simp only [List.foldr_cons, attachCodeDecl] at hrc hsf hw ⊢
      let .let Kpost hKp htyd hk := hw
      rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hfv hy)]
        at hKp
      refine .let Kpost hKp htyd fun t' r' hr' => ?_
      have hk' := hk t' r' hr'
      rw [ValEnv.set_comm _ (Ne.symm hne)] at hk'
      refine sink_impureWp hd halts K hK' hrc.2
        (LetValue.setsTarget o d.fvarId d.value)
        (fun x hx => by
          cases hv : d.value <;>
            simp only [hv, LetValue.setsTarget, Option.some.injEq, reduceCtorEq] at hx
          case reset => split at hx <;> first | exact ho x hx | cases hx
          all_goals (subst hx; exact hbv))
        hsf J (ρ.set d.fvarId r') t' r hty
        (fun t'' K' hK' => ?_)
        hk'
      rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hbv hy)]
      exact hv t'' K' hK'
    | letValues ps f args =>
      simp only [List.foldr_cons, attachCodeDecl] at hrc hsf hw ⊢
      let .letValues (vs := vs) Kpost hvs hcall hk := hw
      have hvs' : ρ.evalArgs args = some vs := by
        rw [← ValEnv.evalArgs_congr (ρ₁ := ρ.set b.fvarId r) (ρ₂ := ρ) fun y hy =>
          ValEnv.set_ne _ _ (by rintro rfl; exact hfv hy)]
        exact hvs
      refine .letValues Kpost hvs' hcall fun t' rvs hrvs => ?_
      have hk' := hk t' rvs hrvs
      have hnotmem : b.fvarId ∉ ps.toList.map (·.fvarId) := fun hm =>
        (hbind b.fvarId hm).1 rfl
      have hcomm : ∀ (l : List (Param .impure)) (vs : List Val) (ρ₀ : ValEnv),
          b.fvarId ∉ l.map (·.fvarId) →
          (ρ₀.set b.fvarId r).bindAll l vs = (ρ₀.bindAll l vs).set b.fvarId r := by
        intro l
        induction l with
        | nil => intro vs ρ₀ _; cases vs <;> rfl
        | cons p l ihl =>
          intro vs ρ₀ hm
          simp only [List.map_cons, List.mem_cons, not_or] at hm
          cases vs with
          | nil => rfl
          | cons v vs =>
            simp only [ValEnv.bindAll]
            rw [ValEnv.set_comm _ hm.1, ihl vs _ hm.2]
      rw [hcomm ps.toList rvs ρ hnotmem] at hk'
      refine sink_impureWp hd halts K hK' hrc.2 none (fun _ h => by cases h) hsf J _ t' r hty
        (fun t'' K' hK' => ?_) hk'
      have hbindEq : ∀ (l : List (Param .impure)) (vs : List Val) (ρ₀ : ValEnv) (y : FVarId),
          y ∉ l.map (·.fvarId) → (ρ₀.bindAll l vs) y = ρ₀ y := by
        intro l
        induction l with
        | nil => intro vs ρ₀ y _; cases vs <;> rfl
        | cons p l ihl =>
          intro vs ρ₀ y hm
          simp only [List.map_cons, List.mem_cons, not_or] at hm
          cases vs with
          | nil => rfl
          | cons v vs =>
            simp only [ValEnv.bindAll]
            rw [ihl vs _ y hm.2, ValEnv.set_ne _ _ hm.1]
      rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy =>
        hbindEq ps.toList rvs ρ y fun hm => (hbind y hm).2 hy]
      exact hv t'' K' hK'
    | jp decl =>
      rcases decl with ⟨j, n, ps, ty, body⟩
      simp only [List.foldr_cons, attachCodeDecl] at hrc hsf hw ⊢
      let .jp Jj hbody hk := hw
      refine .jp Jj
        (fun t' vs hjj =>
          (hbody t' vs hjj).weaken (.refl _) (fun _ _ _ _ => id) (fun _ _ => id)
            fun x _ hx => ValEnv.set_ne _ _ (by rintro rfl; exact hfv hx))
        (sink_impureWp hd halts K hK' hrc.2.2 none (fun _ h => by cases h) hsf.2
          (J.set j Jj) ρ t r hty hv hk)
    | uset x i y =>
      simp only [List.foldr_cons, attachCodeDecl] at hrc hsf hw ⊢
      have hxb : x ≠ b.fvarId := fun h => hfv (.inl h.symm)
      have hyb : y ≠ b.fvarId := fun h => hfv (.inr h.symm)
      have hbv : ¬ LetValue.fv b.value x := ho x hsf.1
      let .uset hx hy hset hk := hw
      rw [ValEnv.set_ne _ _ hxb] at hx
      rw [ValEnv.set_ne _ _ hyb] at hy
      rw [ValEnv.set_comm _ (Ne.symm hxb)] at hk
      refine .uset hx hy hset (sink_impureWp hd halts K hK' hrc.2 o ho hsf.2 J _ t r hty
        (fun t' K' hK' => ?_) hk)
      rw [LetValue.wp_congr_env (ρ₂ := ρ) fun z hz => ValEnv.set_ne _ _ (by rintro rfl; exact hbv hz)]
      exact hv t' K' hK'
    | sset x i off y ty =>
      simp only [List.foldr_cons, attachCodeDecl] at hrc hsf hw ⊢
      have hxb : x ≠ b.fvarId := fun h => hfv (.inl h.symm)
      have hyb : y ≠ b.fvarId := fun h => hfv (.inr h.symm)
      have hbv : ¬ LetValue.fv b.value x := ho x hsf.1
      let .sset hx hy hst hset hk := hw
      rw [ValEnv.set_ne _ _ hxb] at hx
      rw [ValEnv.set_ne _ _ hyb] at hy
      rw [ValEnv.set_comm _ (Ne.symm hxb)] at hk
      refine .sset hx hy hst hset (sink_impureWp hd halts K hK' hrc.2 o ho hsf.2 J _ t r hty
        (fun t' K' hK' => ?_) hk)
      rw [LetValue.wp_congr_env (ρ₂ := ρ) fun z hz => ValEnv.set_ne _ _ (by rintro rfl; exact hbv hz)]
      exact hv t' K' hK'
    | oset | setTag | inc | dec | del =>
      exact hrc.1.elim
    | «fun» _ hh => nomatch hh

theorem TRefines.sink
    {sinkPaps : Bool} (hb : CanSink sinkPaps b.value)
    {K : List (CodeDecl .impure)} (hK : SinkPast b K)
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : TRefines (.let b (K.foldr attachCodeDecl (.cases cs)))
      (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  intro hrc ⟨o, hsf⟩ sig Δ J ρ t Q hw
  rw [Code.setsFollow_let, hb.setsTarget] at hsf
  simp only [impureWp_unfold] at hw
  obtain ⟨r, ⟨hty, hk⟩, hv⟩ := Impure.LetValue.wp_det_of_canSink hb hw
  exact sink_impureWp hd halts K hK hrc.2 none (fun _ h => by cases h) hsf J ρ t r hty hv hk

end Sink

theorem TRefines.pushClosed (sinkPaps : Bool)
    : PushClosed sinkPaps fun S T => Preserves S T ∧ TRefines S T where
  refl c := ⟨.refl c, .refl c⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₁.1 h₂.2⟩
  attach d _ _ h := ⟨h.1.attach d, h.2.attach d⟩
  jpBody h := ⟨Preserves.jpBody h.1, TRefines.jpBody h.2⟩
  cases h := ⟨Preserves.cases (h.imp fun _ _ _ h => h.1), TRefines.cases (h.imp fun _ _ _ h => h.2)⟩
  sink hb hK _ hd halts := ⟨Preserves.sink hb hK hd halts, TRefines.sink hb hK hd halts⟩

theorem Code.pushProj_trefines
    {sinkPaps : Bool} {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : TRefines c (PushProjSpec.Code.pushProj sinkPaps c) :=
  (Code.pushProj_rel (TRefines.pushClosed sinkPaps) hyg tc).2

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine
open Sem.Impure

theorem Decl.pushProj_refines
    {sinkPaps : Bool} {sig : Sigs} {Δ : Env} {decl : Decl .impure}
    (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    (hrc : Decl.NoRC decl) (hsf : Decl.SetsFollow decl)
    {args : List Val} {t : Impure.Trace} {Q : Impure.Post}
    : Decl.wp sig Δ decl args t Q
      → Decl.wp sig Δ (PushProjSpec.Decl.pushProj sinkPaps decl) args t Q :=
  Decl.wp_of_body rfl rfl rfl
    (fun c hv => ⟨
      _,
      Decl.value_pushProj_code hv,
      Code.pushProj_trefines (sinkPaps := sinkPaps) (hwf.hygienic hv) (htc.code hv)
        (hrc.code hv) ⟨none, by simpa [Decl.SetsFollow, hv] using hsf⟩ sig Δ _ _ _
    ⟩)
    (fun _ hv => Decl.value_pushProj_extern hv)
    fun _ => id

theorem Rel.refines
    {sinkPaps : Bool} {sig : Sigs} {Δ : Env} {decls : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl) (hsf : ∀ decl ∈ decls, Decl.SetsFollow decl)
    (d : Decl .impure) (hd : d ∈ decls)
    (d' : Decl .impure) (hr : Rel sinkPaps d d')
    : d'.name = d.name
      ∧ ∀ args t Q, Decl.wp sig Δ d args t Q → Decl.wp sig Δ d' args t Q := by
  have hdw := hwf.decls d hd
  obtain ⟨hc, hs, -, -⟩ := Decl.pushProj_invariants (sinkPaps := sinkPaps) hdw (htc d hd)
  exact ⟨
    hr.name_eq,
    fun args t Q hw =>
      Impure.Decl.wp_of_renames hr hc hs
        (Decl.pushProj_refines hdw (htc d hd) (hrc d hd) (hsf d hd) hw)
  ⟩

theorem impureModuleOk_pushProj
    {sinkPaps : Bool} {sig : Sigs} {Δ : Env} {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl) (hsf : ∀ decl ∈ decls, Decl.SetsFollow decl)
    (hrel : AlphaEqv.ListRel (Rel sinkPaps) decls.toList decls'.toList) (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ decls' :=
  h.of_listRel hrel (Rel.refines hwf htc hrc hsf) fun _ _ _ hr _ hs => hr.impureSigAgrees hs

end Lean.Compiler.LCNF.PushProjSpec
