module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Fix
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Init
import all Lean.Compiler.LCNF.Basic
import all Lean.Util.Trace
import all Lean.Data.Options
import all Lean.Exception
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Lean.Compiler.LCNF.MonadScope

/-!
The analysis `infer.go` of `inferBorrow` reaches a fixpoint (`go_fix`), provided that the map only
borrows parameters that may be pointers.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ImpureType

section Go

variable {decls : Array (Decl .impure)} {s₀ : CompilerM.State}

theorem hashMap_forIn_pref
    {α β : Type} [BEq α] [Hashable α]
    (M : Std.HashMap α β) (f : α × β → PUnit → InferM (ForInStep PUnit)) (I : List (α × β) → IAssn)
    {epost : Exception → Prop}
    (b : PUnit)
    : ⦃fun ctx st c s =>
      (∀ pref cur suff,
          M.toList = pref ++ cur :: suff
            → ∀ b,
              ⦃I pref⦄
              f cur b
              ⦃fun r ctx st c s => r = .yield () ∧ I (pref ++ [cur]) ctx st c s; epost⦄)
        ∧ I [] ctx st c s⦄
      forIn M b f
      ⦃fun _ => I M.toList; epost⦄ := by
  rw [Std.HashMap.forIn_eq_forIn_toList]
  exact ⟨fun ctx st c s h => (list_forIn_pref M.toList f I h.1 b).le_wp ctx st c s h.2⟩

theorem go_fix (hok : ∀ d ∈ decls, ∀ c, d.value = .code c → CodeOk c c) (post : Unit → IAssn)
    : ⦃fun ctx st c s =>
      ctx.decls = decls ∧ s = s₀ ∧ Inv decls st ∧ MapBorrowsRef st.paramMap.map
        ∧ ∀ st', StepFix decls c.phase.toPurity s₀ st' → post () ctx st' c s₀⦄
      infer.go decls
      ⦃post; fun _ => True⦄ := by
  have hloop := fun fuel => loop_fix (s₀ := s₀) hok fuel post
  have hbind : ∀ {α β : Type} (x : InferM α) (f : α → InferM β) (Q : β → IAssn)
      (E : Exception → Prop) ctx st c s,
      wp (x >>= f) Q E ctx st c s ↔ wp x (fun a => wp (f a) Q E) E ctx st c s := by
    intro α β x f Q E ctx st c s
    rw [InferM.wp_apply, InferM.wp_apply]
    simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rcases x ctx st c s with e | ⟨⟨a, st'⟩, s'⟩
    · rfl
    · exact (InferM.wp_apply (f a) Q E ctx st' c s').symm
  unfold infer.go
  refine ⟨fun ctx st c s ⟨hd, hs, hk, hmb, hpost⟩ => ?_⟩
  rw [hbind]
  have hget : (get : InferM State) ctx st c s = .ok ((st, st), s) := rfl
  rw [InferM.wp_apply, hget]
  dsimp only
  rw [hbind]
  refine (InferM.Triple.mono_post
    (hashMap_forIn_pref (epost := fun _ => True) st.paramMap.map _
      (fun pref => GoInv decls s₀ st.paramMap post (pref.flatMap (·.2.toList)))
      PUnit.unit)
    fun _ ctx₁ st₁ c₁ s₁ hg => ?_).le_wp ctx st c s ⟨fun pref cur suff _ _ => ?_, ?_⟩
  · rw [hbind]
    have hmod : (modify fun s : State => { s with modified := false } : InferM PUnit)
        ctx₁ st₁ c₁ s₁ = .ok (((), { st₁ with modified := false }), s₁) := rfl
    rw [InferM.wp_apply, hmod]
    dsimp only
    obtain ⟨hd', hs', hpost', hm, ho⟩ := hg
    refine (hloop _).le_wp ctx₁ { st₁ with modified := false } c₁ s₁ ⟨
      hd',
      hs',
      by unfold Inv; rw [hm]; exact hk,
      fun k ps hkp p hp => ⟨hmb k ps (hm ▸ hkp) p hp, fun h1 h2 => ho p ?_ h1 h2⟩,
      hpost'
    ⟩
    refine List.mem_flatMap.2 ⟨(k, ps), ?_, Array.mem_toList_iff.2 hp⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← hm]
    exact hkp
  · rcases cur with ⟨k, ps⟩
    refine ⟨fun ctx₁ st₁ c₁ s₁ h₁ => ?_⟩
    rw [hbind]
    refine (InferM.Triple.mono_post
      (goInner_spec (decls := decls) (s₀ := s₀) st.paramMap post (pref.flatMap (·.2.toList)) ps)
      fun _ ctx₂ st₂ c₂ s₂ h₂ => ?_).le_wp ctx₁ st₁ c₁ s₁ h₁
    rw [InferM.wp_apply]
    simp only [Pure.pure, ReaderT.pure, StateT.pure, Except.pure, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨trivial, h₂⟩
  · exact ⟨hd, hs, hpost, rfl, fun p hp => by simp at hp⟩

end Go

/-! ## The initial parameter map -/

theorem MapBorrowsRef.insert
    {M : Std.HashMap ParamMap.Key (Array (Param .impure))} (h : MapBorrowsRef M)
    {k : ParamMap.Key} {ps : Array (Param .impure)}
    (hps : ∀ p ∈ ps, p.borrow = true → p.type.isPossibleRef = true)
    : MapBorrowsRef (M.insert k ps) := by
  intro k' ps' hk'
  rw [Std.HashMap.getElem?_insert] at hk'
  split at hk'
  · cases hk'; exact hps
  · exact h k' ps' hk'

theorem initParams_borrowsRef (ps : Array (Param .impure))
    : ∀ p ∈ mkInitParamMap.initParams ps, p.borrow = true → p.type.isPossibleRef = true := by
  intro p hp hb
  simp only [mkInitParamMap.initParams, Array.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact hb

theorem initParamsIfNotExported_borrowsRef (b : Bool) (ps : Array (Param .impure))
    : ∀ p ∈ mkInitParamMap.initParamsIfNotExported b ps,
      p.borrow = true → p.type.isPossibleRef = true := by
  unfold mkInitParamMap.initParamsIfNotExported
  split
  · grind
  · exact initParams_borrowsRef ps

theorem goCodeF_borrowsRef (dn : Name)
    : ∀ (code : Code .impure) (m : ParamMap),
      MapBorrowsRef m.map → MapBorrowsRef (goCodeF dn code m).map := by
  intro code m
  induction code, m using goCodeF.induct dn with
  | case1 m decl k ihv ihk =>
    intro h
    rw [goCodeF]
    exact ihk (ihv (h.insert (initParams_borrowsRef _)))
  | case2 m cs ih =>
    intro h
    rw [goCodeF]
    have : ∀ (l : List (Alt .impure)),
        (∀ a ∈ l, a ∈ cs.alts)
          → ∀ m,
            MapBorrowsRef m.map
              → MapBorrowsRef (l.foldl (fun m a => goCodeF dn a.getCode m) m).map := by
      intro l hl
      induction l with
      | nil => intro m h; exact h
      | cons a l ihl =>
        intro m h
        simp only [List.foldl_cons]
        exact ihl (fun b hb => hl b (by simp [hb])) _ (ih m a (hl a (by simp)) h)
    rw [← Array.foldl_toList]
    exact this _ (fun a ha => Array.mem_toList_iff.1 ha) m h
  | case3 m _ _ _ k _ ih | case4 m _ k ih | case5 m _ _ _ k _ ih | case6 m _ _ _ _ _ k _ ih =>
    intro h; rw [goCodeF]; exact ih h
  | case7 m code => intro h; rw [goCodeF]; exact h; all_goals assumption

theorem initMap_borrowsRef (env : Environment) (decls : Array (Decl .impure))
    : MapBorrowsRef (initMap env decls).map := by
  have : ∀ (l : List (Decl .impure)) (m : ParamMap),
      MapBorrowsRef m.map → MapBorrowsRef (l.foldl (fun m d => declF env d m) m).map := by
    intro l
    induction l with
    | nil => intro m h; exact h
    | cons d l ih =>
      intro m h
      simp only [List.foldl_cons]
      refine ih _ ?_
      unfold declF
      split
      · exact goCodeF_borrowsRef _ _ _ (h.insert (initParamsIfNotExported_borrowsRef _ _))
      · exact h
  unfold initMap
  rw [← Array.foldl_toList]
  exact this _ _ fun k ps hk => by simp at hk

/-! ## The analysis -/

/-- `infer` reaches a fixpoint: its result is the parameter map of a state of its last step. -/
theorem infer_fix
    (decls : Array (Decl .impure))
    (s₀ : CompilerM.State) (hwf : Decls.WF decls) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (post : ParamMap × Std.HashMap FVarId OwnReason → CompilerM.Assn)
    : ⦃fun _ s =>
      s = s₀
        ∧ ∀ st c,
          StepFix decls c.phase.toPurity s₀ st
            → post (st.paramMap, st.overriddenAnnotations) c s₀⦄
      infer decls
      ⦃post; fun _ => True⦄ := by
  have hok : ∀ d ∈ decls, ∀ c, d.value = .code c → CodeOk c c := fun d hd c hc =>
    codeOk_top (hwf.decls d hd) (hrc d hd) hc
  have hinit := fun post => mkInitParamMap_spec decls hrc post (epost := fun _ => True)
  have hgo := fun pm : ParamMap =>
    InferM.run_triple (infer.go decls) { decls } { paramMap := pm }
      (go_fix (s₀ := s₀) hok (fun _ _ st c s => s = s₀ ∧ StepFix decls c.phase.toPurity s₀ st))
  unfold infer
  vcgen
  all_goals
    first
    | exact initMap_inv hrc s₀.env
    | exact initMap_borrowsRef _ _
    | exact ‹∀ st c, StepFix decls c.phase.toPurity s₀ st → post (st.paramMap, st.overriddenAnnotations) c s₀› _ _ ‹_›
    | assumption

/--
`infer` returns a parameter map satisfying `PMInv` that records only annotated variables as
annotated borrows.
-/
theorem infer_spec
    (decls : Array (Decl .impure))
    (s₀ : CompilerM.State) (hwf : Decls.WF decls) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (post : ParamMap × Std.HashMap FVarId OwnReason → CompilerM.Assn)
    : ⦃fun _ s =>
      s = s₀
        ∧ ∀ pm ov c,
          PMInv decls pm.map
            → (∀ x, pm.annotatedBorrows.contains x = true → BorrowAnnotated decls x)
            → post (pm, ov) c s₀⦄
      infer decls
      ⦃post; fun _ => True⦄ :=
  ⟨fun c s h =>
    (infer_fix decls s₀ hwf hrc post).le_wp c s ⟨h.1, fun _ c hf => h.2 _ _ c hf.1.1 hf.1.2⟩⟩

end Lean.Compiler.LCNF.InferBorrowSpec
