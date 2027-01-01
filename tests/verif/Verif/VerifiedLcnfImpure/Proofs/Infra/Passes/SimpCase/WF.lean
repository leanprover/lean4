module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.SimpCase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Spec

/-!
`SimpCaseSpec.Code.simpCase` and `SimpCaseSpec.Decl.simpCase` preserve the well-formedness
invariants of `Semantics/Generic/Invariants.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

/-! ## `getMaxOccs` and `addDefaultAlt` -/

theorem forIn'_id_inv {α β : Type} (P : β → Prop)
    : ∀ (l : List α) (init : β) (f : (a : α) → a ∈ l → β → Id (ForInStep β)),
      P init → (∀ a ha b, P b → P (f a ha b).run.value) → P (forIn' l init f).run
  | [], init, _, h0, _ => by simpa using h0
  | a :: l, init, f, h0, hf => by
    rw [List.forIn'_cons]
    have h1 := hf a List.mem_cons_self init h0
    generalize f a List.mem_cons_self init = r at h1
    rcases r with b | b
    · exact h1
    · exact forIn'_id_inv P l b _ h1 fun a' ha' b' hb' => hf a' _ b' hb'

theorem getMaxOccs_mem {alts : Array (Alt .impure)} (h : 0 < alts.size)
    : (getMaxOccs alts).1 ∈ alts := by
  unfold getMaxOccs
  simp only [Std.Rco.forIn'_eq_forIn'_toList]
  refine forIn'_id_inv (fun s : Alt .impure × Nat => s.1 ∈ alts) _ _ _ ?_ ?_
  · simp [getElem!_pos alts 0 h]
  · intro i hi s hs
    split <;> simp [hs]

theorem addDefaultAlt_cases (alts : Array (Alt .impure))
    : addDefaultAlt alts = alts
      ∨ (1 < alts.size ∧ (∀ k, Alt.default k ∉ alts)
        ∧ addDefaultAlt alts
          = (alts.filter (! Code.alphaEqv ·.getCode (getMaxOccs alts).1.getCode)).push
            (.default (getMaxOccs alts).1.getCode)) := by
  unfold addDefaultAlt
  split
  · exact .inl rfl
  · next h =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h
      rcases hm : getMaxOccs alts with ⟨max, n⟩
      simp only
      split
      · exact .inl rfl
      · refine .inr ⟨h.1, fun k hk => ?_, rfl⟩
        exact h.2 (Array.any_eq_true'.2 ⟨_, hk, rfl⟩)

theorem addDefaultAlt_mem
    {alts : Array (Alt .impure)} {a : Alt .impure} (h : a ∈ addDefaultAlt alts)
    : ∃ a' ∈ alts, a.getCode = a'.getCode := by
  rcases addDefaultAlt_cases alts with he | ⟨hsz, -, he⟩ <;> rw [he] at h
  · exact ⟨a, h, rfl⟩
  · simp only [Array.mem_push, Array.mem_filter] at h
    rcases h with ⟨h, -⟩ | rfl
    · exact ⟨a, h, rfl⟩
    · exact ⟨_, getMaxOccs_mem (by omega), rfl⟩

theorem addDefaultAlt_binders (hexpr : ExprEqvSpec) (alts : Array (Alt .impure))
    : SubMultiset (Alts.binders (addDefaultAlt alts).toList) (Alts.binders alts.toList) := by
  rcases addDefaultAlt_cases alts with he | ⟨hsz, -, he⟩ <;> rw [he]
  · exact SubMultiset.refl _
  · have hm : (getMaxOccs alts).1 ∈ alts := getMaxOccs_mem (by omega)
    generalize (getMaxOccs alts).1 = m at hm
    simp only [Array.toList_push, Array.toList_filter, Alts.binders_append, Alts.binders_cons,
      Alts.binders_nil, List.append_nil, Alt.getCode]
    have hsub : (Code.binders m.getCode).Sublist
        (Alts.binders (alts.toList.filter fun a => ! ! Code.alphaEqv a.getCode m.getCode)) :=
      Alts.binders_sublist_of_mem (List.mem_filter.2
        ⟨by simpa using hm, by simp [Code.alphaEqv_refl hexpr]⟩)
    refine (SubMultiset.of_sublist (hsub.append_left _)).trans ?_
    rw [← Alts.binders_append]
    exact SubMultiset.of_perm (Alts.binders_perm (List.filter_append_perm _ _))

/-! ## `filterUnreachable` -/

theorem filterUnreachable_toList (alts : Array (Alt .impure))
    : (filterUnreachable alts).toList = alts.toList.filter (! ·.getCode matches .unreach ..) := by
  simp only [filterUnreachable, Array.toList_filter]; rfl

theorem filterUnreachable_sublist (alts : Array (Alt .impure))
    : (filterUnreachable alts).toList.Sublist alts.toList := by
  rw [filterUnreachable_toList]; exact List.filter_sublist

theorem mem_of_mem_filterUnreachable
    {alts : Array (Alt .impure)} {a : Alt .impure} (h : a ∈ filterUnreachable alts)
    : a ∈ alts := by
  grind [filterUnreachable]

/-! ## `simplifyCases` -/

/-- The alternatives that `simplifyCases` keeps. -/
abbrev simplifiedAlts (c : Cases .impure) : Array (Alt .impure) :=
  addDefaultAlt (filterUnreachable c.alts)

theorem simplifiedAlts_mem {c : Cases .impure} {a : Alt .impure} (h : a ∈ simplifiedAlts c)
    : ∃ a' ∈ c.alts, a.getCode = a'.getCode := by
  obtain ⟨a', ha', he⟩ := addDefaultAlt_mem h
  exact ⟨a', mem_of_mem_filterUnreachable ha', he⟩

theorem simplifiedAlts_mem' {c : Cases .impure} {a : Alt .impure} (h : a ∈ simplifiedAlts c)
    : a ∈ c.alts ∨ ∃ a' ∈ c.alts, a = .default a'.getCode := by
  rcases addDefaultAlt_cases (filterUnreachable c.alts) with he | ⟨hsz, -, he⟩
    <;> simp only [simplifiedAlts, he] at h
  · exact .inl (mem_of_mem_filterUnreachable h)
  · simp only [Array.mem_push, Array.mem_filter] at h
    rcases h with ⟨h, -⟩ | rfl
    · exact .inl (mem_of_mem_filterUnreachable h)
    · exact .inr ⟨_, mem_of_mem_filterUnreachable (getMaxOccs_mem (by omega)), rfl⟩

theorem simplifiedAlts_binders (hexpr : ExprEqvSpec) (c : Cases .impure)
    : SubMultiset (Alts.binders (simplifiedAlts c).toList) (Alts.binders c.alts.toList) :=
  (addDefaultAlt_binders hexpr _).trans
    (SubMultiset.of_sublist (Alts.binders_sublist_of_sublist (filterUnreachable_sublist _)))

/--
`cs'` are the constructors of the alternatives that `simplifyCases` keeps of alternatives with the
constructors `cs`: a sublist of `cs`, possibly followed by a new default if `cs` had none left.
-/
def CtorsSimplified (cs cs' : List (Option CtorInfo)) : Prop :=
  cs'.Sublist cs ∨ ∃ l, l.Sublist cs ∧ none ∉ l ∧ cs' = l ++ [none]

theorem CtorsSimplified.refl (cs : List (Option CtorInfo)) : CtorsSimplified cs cs :=
  .inl (List.Sublist.refl _)

theorem CtorsSimplified.mem
    {cs cs' : List (Option CtorInfo)} (h : CtorsSimplified cs cs')
    {i : CtorInfo} (hi : some i ∈ cs')
    : some i ∈ cs := by
  grind [CtorsSimplified]

theorem simplifiedAlts_ctors (c : Cases .impure)
    : CtorsSimplified (c.alts.toList.map Alt.info?) ((simplifiedAlts c).toList.map Alt.info?) := by
  rcases addDefaultAlt_cases (filterUnreachable c.alts) with he | ⟨-, hnd, he⟩
    <;> simp only [simplifiedAlts, he]
  · exact .inl ((filterUnreachable_sublist _).map _)
  · simp only [Array.toList_push, Array.toList_filter, List.map_append, List.map_cons, List.map_nil,
      Alt.info?]
    refine .inr
      ⟨_, (List.filter_sublist.trans (filterUnreachable_sublist _)).map _, fun hn => ?_, rfl⟩
    obtain ⟨a, ha, hn⟩ := List.mem_map.1 hn
    have ha := (List.mem_filter.1 ha).1
    cases a with
    | ctorAlt => cases hn
    | default k => exact hnd k (by simpa using ha)
    | alt _ _ _ h => nomatch h

theorem simplifyCases_cases (c : Cases .impure)
    : simplifyCases c = .unreach c.resultType
      ∨ (∃ a ∈ simplifiedAlts c, simplifyCases c = a.getCode)
      ∨ simplifyCases c = .cases (c.updateAlts (simplifiedAlts c)) := by
  grind [simplifyCases]

theorem simplifyCases_binders (hexpr : ExprEqvSpec) (c : Cases .impure)
    : SubMultiset (Code.binders (simplifyCases c)) (Code.binders (.cases c)) := by
  rw [Code.binders_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he]
  · exact SubMultiset.nil _
  · exact (SubMultiset.of_sublist (Alts.binders_sublist_of_mem (by simpa using ha))).trans
      (simplifiedAlts_binders hexpr c)
  · rw [Code.binders_cases, Cases.alts_updateAlts]; exact simplifiedAlts_binders hexpr c

theorem simplifyCases_fv (c : Cases .impure) {x : FVarId} (h : Code.fv (simplifyCases c) x)
    : Code.fv (.cases c) x := by
  rw [Code.fv_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.fv] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact .inr ⟨a', ha', he' ▸ h⟩
  · rw [Code.fv_cases, Cases.discr_updateAlts, Cases.alts_updateAlts] at h
    rcases h with h | ⟨a, ha, h⟩
    · exact .inl h
    · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
      exact .inr ⟨a', ha', he' ▸ h⟩

theorem simplifyCases_jfv (c : Cases .impure) {x : FVarId} (h : Code.jfv (simplifyCases c) x)
    : Code.jfv (.cases c) x := by
  rw [Code.jfv_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.jfv] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩
  · rw [Code.jfv_cases, Cases.alts_updateAlts] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩

/-! ## `Code.simpCase` -/

theorem simpCase_cases (c : Cases .impure)
    : SimpCaseSpec.Code.simpCase (.cases c)
      = simplifyCases (c.updateAlts (c.alts.map fun a =>
        Alt.updateCode a (SimpCaseSpec.Code.simpCase a.getCode))) := by
  rw [SimpCaseSpec.Code.simpCase.eq_1]
  congr 2
  apply Array.ext
  · simp
  · intro i h₁ h₂; simp

theorem Alts.sc_map (f : Code .impure → Code .impure)
    : ∀ (l : List (Alt .impure)),
      (∀ a ∈ l, Code.SC a.getCode (f a.getCode))
        → Alts.SC l (l.map fun a => Alt.updateCode a (f a.getCode))
  | [], _ => .nil
  | .ctorAlt _ _ _ :: l, h =>
    .ctor (h _ List.mem_cons_self) (Alts.sc_map f l fun a ha => h a (List.mem_cons_of_mem _ ha))
  | .default _ :: l, h =>
    .default (h _ List.mem_cons_self) (Alts.sc_map f l fun a ha => h a (List.mem_cons_of_mem _ ha))
  | .alt _ _ _ h :: _, _ => nomatch h

theorem Code.sc_simpCase : (c : Code .impure) → Code.SC c (SimpCaseSpec.Code.simpCase c)
  | .cases cs => by
    have h :=
      Alts.sc_map SimpCaseSpec.Code.simpCase cs.alts.toList fun a ha =>
        have : a ∈ cs.alts := Array.mem_toList_iff.1 ha
        Code.sc_simpCase a.getCode
    rw [simpCase_cases]
    obtain ⟨tn, rt, d, ⟨alts⟩⟩ := cs
    simpa [Cases.updateAlts, Cases.alts] using Code.SC.cases (tn := tn) (rt := rt) (d := d) h
  | .jp ⟨j, n, ps, t, b⟩ k => by
    rw [SimpCaseSpec.Code.simpCase.eq_def]
    exact .jp (Code.sc_simpCase b) (Code.sc_simpCase k)
  | .returnValues .. | .return _ | .jmp .. | .unreach _ => by
    rw [SimpCaseSpec.Code.simpCase.eq_def]; constructor
  | .letValues _ _ _ k _
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ => by
    rw [SimpCaseSpec.Code.simpCase.eq_def]
    exact by constructor; exact Code.sc_simpCase k
  | .fun _ _ h => nomatch h
termination_by c => sizeOf c

theorem Alts.SC.altsRel {as as' : List (Alt .impure)} (h : Alts.SC as as')
    : AltsRel (fun _ => Code.SC) as as' := by
  induction h using Alts.SC.rec (motive_1 := fun _ _ _ => True)
    <;> first | trivial | exact ⟨⟨rfl, ‹_›⟩, ‹_›⟩ | exact ⟨‹_›, ‹_›⟩

theorem AltsRel.map_updateCode
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} (f : Code .impure → Code .impure)
    : ∀ (l : List (Alt .impure)),
      (∀ a ∈ l, R (Alt.info? a) a.getCode (f a.getCode))
        → AltsRel R l (l.map fun a => Alt.updateCode a (f a.getCode))
  | [], _ => trivial
  | .ctorAlt _ _ _ :: l, h => ⟨
    ⟨rfl, h _ List.mem_cons_self⟩,
    AltsRel.map_updateCode f l fun a ha => h a (List.mem_cons_of_mem _ ha)
  ⟩
  | .default _ :: l, h =>
    ⟨h _ List.mem_cons_self, AltsRel.map_updateCode f l fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  | .alt _ _ _ h :: _, _ => nomatch h

/--
The syntactic relation between code and its `simpCase` that preservation of the invariants needs.
-/
structure SimpCaseFacts (c c' : Code .impure) : Prop where
  binders : SubMultiset (Code.binders c') (Code.binders c)
  fv : ∀ x, Code.fv c' x → Code.fv c x
  jfv : ∀ x, Code.jfv c' x → Code.jfv c x

theorem SimpCaseFacts.refl (c : Code .impure) : SimpCaseFacts c c :=
  ⟨SubMultiset.refl _, fun _ => id, fun _ => id⟩

theorem SimpCaseFacts.trans
    {c₁ c₂ c₃ : Code .impure} (h₁ : SimpCaseFacts c₁ c₂) (h₂ : SimpCaseFacts c₂ c₃)
    : SimpCaseFacts c₁ c₃ := ⟨
  h₂.binders.trans h₁.binders,
  fun x hx => h₁.fv x (h₂.fv x hx),
  fun x hx => h₁.jfv x (h₂.jfv x hx)
⟩

theorem SimpCaseFacts.simplify (hexpr : ExprEqvSpec) (c : Cases .impure)
    : SimpCaseFacts (.cases c) (simplifyCases c) :=
  ⟨simplifyCases_binders hexpr c, fun _ => simplifyCases_fv c, fun _ => simplifyCases_jfv c⟩

theorem SimpCaseFacts.cases
    {tn : Name} {rt : Expr} {d : FVarId} {alts alts' : List (Alt .impure)}
    (h : AltsRel (fun _ => SimpCaseFacts) alts alts')
    : SimpCaseFacts (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) := by
  refine ⟨h.binders fun _ _ _ h => h.binders, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Code.fv_cases] at hx ⊢
    rcases hx with hx | ⟨a', ha', hx⟩
    · exact .inl hx
    · obtain ⟨a, ha, hr⟩ := h.exists_of_mem_right (by simpa [Cases.alts_mk] using ha')
      exact .inr ⟨a, by simpa [Cases.alts_mk] using ha, hr.fv x hx⟩
  · rw [Code.jfv_cases] at hx ⊢
    obtain ⟨a', ha', hx⟩ := hx
    obtain ⟨a, ha, hr⟩ := h.exists_of_mem_right (by simpa [Cases.alts_mk] using ha')
    exact ⟨a, by simpa [Cases.alts_mk] using ha, hr.jfv x hx⟩

theorem SimpCaseFacts.cases_map
    (f : Code .impure → Code .impure) (cs : Cases .impure)
    (ih : ∀ a ∈ cs.alts, SimpCaseFacts a.getCode (f a.getCode))
    : SimpCaseFacts (.cases cs)
      (.cases (cs.updateAlts (cs.alts.map fun a => Alt.updateCode a (f a.getCode)))) := by
  obtain ⟨tn, rt, d, ⟨alts⟩⟩ := cs
  simpa [Cases.updateAlts, Cases.alts_mk] using
    SimpCaseFacts.cases (tn := tn) (rt := rt) (d := d)
      (AltsRel.map_updateCode f alts fun a ha => ih a (by simpa [Cases.alts_mk] using ha))

theorem Code.SC.facts (hexpr : ExprEqvSpec) {c c' : Code .impure} (h : Code.SC c c')
    : SimpCaseFacts c c' := by
  induction h using
    Code.SC.rec (motive_2 := fun as as' _ => AltsRel (fun _ => SimpCaseFacts) as as') with
  | cases _ ih => exact (SimpCaseFacts.cases ih).trans (SimpCaseFacts.simplify hexpr _)
  | jp _ _ ihb ihk =>
    exact ⟨
      ((SubMultiset.refl _).append ihb.binders).append ihk.binders,
      fun x hx => hx.imp (And.imp_right (ihb.fv x)) (ihk.fv x),
      fun x hx => hx.imp (ihb.jfv x) (And.imp_right (ihk.jfv x))
    ⟩
  | let_ _ ih =>
    exact ⟨ih.binders.cons _, fun x hx => hx.imp_right (And.imp_right (ih.fv x)), ih.jfv⟩
  | letValues _ ih =>
    exact ⟨(SubMultiset.refl _).append ih.binders,
      fun x hx => hx.imp_right (And.imp_right (ih.fv x)), ih.jfv⟩
  | oset _ ih | uset _ ih | sset _ ih =>
    exact ⟨ih.binders, fun x hx => hx.imp_right (Or.imp_right (ih.fv x)), ih.jfv⟩
  | setTag _ ih | inc _ ih | dec _ ih | del _ ih =>
    exact ⟨ih.binders, fun x hx => hx.imp_right (ih.fv x), ih.jfv⟩
  | ret | returnValues | jmp | unreach => exact SimpCaseFacts.refl _
  | nil => trivial
  | ctor _ _ ihk iha => exact ⟨⟨rfl, ihk⟩, iha⟩
  | default _ _ ihk iha => exact ⟨ihk, iha⟩

/-- `Code.SC.facts` for the `cases` with simplified alternatives, before `simplifyCases`. -/
theorem Code.SC.alts_facts
    (hexpr : ExprEqvSpec)
    {tn : Name} {rt : Expr} {d : FVarId} {alts alts' : List (Alt .impure)} (h : Alts.SC alts alts')
    : SimpCaseFacts (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) :=
  SimpCaseFacts.cases (h.altsRel.imp fun _ _ _ h => h.facts hexpr)

/-! ## Conditions on all instructions -/

section
variable
  {H : Head → Prop}
  (hcases
    : ∀ tn rt d cs cs', CtorsSimplified cs cs' → H (.cases tn rt d cs) → H (.cases tn rt d cs'))
  (hunreach : ∀ tn rt d cs, H (.cases tn rt d cs) → H (.unreach rt))
include hcases hunreach

theorem simplifyCases_allH (c : Cases .impure) (h : Code.AllH H (.cases c))
    : Code.AllH H (simplifyCases c) := by
  replace h := (Code.all_cases _).1 h
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he]
  · exact hunreach _ _ _ _ h.1
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact he' ▸ h.2 a' ha'
  · refine (Code.all_cases _).2 ⟨?_, fun a ha => ?_⟩
    · obtain ⟨tn, rt, d, alts⟩ := c
      exact hcases _ _ _ _ _ (simplifiedAlts_ctors _) h.1
    · rw [Cases.alts_updateAlts] at ha
      obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
      exact he' ▸ h.2 a' ha'

/--
`simpCase` preserves a condition on the instructions that holds of a `cases` with fewer
constructor alternatives, and of `unreach` at the result type of a `cases`.
-/
theorem Code.SC.allH {c c' : Code .impure} (h : Code.SC c c') : Code.AllH H c → Code.AllH H c' := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        (Alts.AllH H as → Alts.AllH H as') ∧ as'.map Alt.info? = as.map Alt.info?) with
  | cases _ ih =>
    exact fun hc => simplifyCases_allH hcases hunreach _ (by grind [Code.all_cases_mk])
  | _ => grind [Alt.info?, Alt.getCode]

/-- `Code.SC.allH` for the alternatives. -/
theorem Alts.SC.allH {as as' : List (Alt .impure)} (h : Alts.SC as as')
    : (Alts.AllH H as → Alts.AllH H as') ∧ as'.map Alt.info? = as.map Alt.info? := by
  induction h using Alts.SC.rec (motive_1 := fun _ _ _ => True) <;> try exact True.intro
  all_goals grind [Code.SC.allH hcases hunreach, Alt.info?, Alt.getCode]

/-- `Code.SC.allH` for the `cases` with simplified alternatives, before `simplifyCases`. -/
theorem Code.SC.alts_allH
    {tn : Name} {rt : Expr} {d : FVarId} {alts alts' : List (Alt .impure)}
    (h : Alts.SC alts alts') (hc : Code.AllH H (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    : Code.AllH H (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) := by
  grind [Code.all_cases_mk, Alts.SC.allH]

theorem Decl.simpCase_allH {decl : Decl .impure} (h : Decl.AllH H decl)
    : Decl.AllH H (Decl.simpCase decl) :=
  h.mapCode fun c _ => (Code.sc_simpCase c).allH hcases hunreach

end

theorem Head.casesWF_simplified
    {tn : Name} {rt : Expr} {d : FVarId} {cs cs' : List (Option CtorInfo)}
    (hs : CtorsSimplified cs cs') (h : Head.CasesWF (.cases tn rt d cs))
    : Head.CasesWF (.cases tn rt d cs') := by
  obtain ⟨hnd, hdef⟩ := h
  rcases hs with hs | ⟨l, hl, hn, rfl⟩
  · exact ⟨(hs.filterMap _).nodup hnd, Nat.le_trans (hs.filter _).length_le hdef⟩
  · have hnil : l.filter (·.isNone) = [] :=
      List.filter_eq_nil_iff.2 fun x hx he => hn (by cases x <;> simp_all)
    refine ⟨by simpa using (hl.filterMap _).nodup hnd, ?_⟩
    simp [List.filter_append, hnil]

theorem Code.SC.casesWF {c c' : Code .impure} (h : Code.SC c c') (hc : Code.CasesWF c)
    : Code.CasesWF c' :=
  h.allH (fun _ _ _ _ _ => Head.casesWF_simplified) (fun _ _ _ _ _ => trivial) hc

theorem Code.SC.alts_casesWF
    {tn : Name} {rt : Expr} {d : FVarId} {alts alts' : List (Alt .impure)}
    (h : Alts.SC alts alts') (hc : Code.CasesWF (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    : Code.CasesWF (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) :=
  Code.SC.alts_allH (fun _ _ _ _ _ => Head.casesWF_simplified) (fun _ _ _ _ _ => trivial) h hc

theorem SimpCaseFacts.hygienic {c c' : Code .impure} (f : SimpCaseFacts c c') (h : Code.Hygienic c)
    : Code.Hygienic c' :=
  ⟨f.binders.nodup h.1, fun x hx hm => h.2 x (hx.imp (f.fv x) (f.jfv x)) (f.binders.subset hm)⟩

/-! ## Declarations -/

@[simp]
theorem Decl.name_simpCase (decl : Decl .impure)
    : (SimpCaseSpec.Decl.simpCase decl).name = decl.name :=
  rfl

@[simp]
theorem Decl.params_simpCase (decl : Decl .impure)
    : (SimpCaseSpec.Decl.simpCase decl).params = decl.params :=
  rfl

theorem Decl.value_simpCase (decl : Decl .impure)
    : (SimpCaseSpec.Decl.simpCase decl).value = decl.value.mapCode SimpCaseSpec.Code.simpCase :=
  rfl

theorem Decl.simpCase_wf (hexpr : ExprEqvSpec) {decl : Decl .impure} (hwf : Decl.WF decl)
    : Decl.WF (SimpCaseSpec.Decl.simpCase decl) := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  have hp : Decl.paramIds (SimpCaseSpec.Decl.simpCase decl) = Decl.paramIds decl := rfl
  refine ⟨?_, ?_, hwf.casesWF.mapCode fun c _ => (Code.sc_simpCase c).casesWF⟩
    <;> rcases hv : decl.value with c | e
    <;> simp only [Decl.UniqueBinders, Decl.Closed, Decl.value_simpCase, hv, DeclValue.mapCode, hp]
      at hu hcl ⊢
  · exact ((SubMultiset.refl _).append ((Code.sc_simpCase c).facts hexpr).binders).nodup hu
  · exact hu
  · have f := (Code.sc_simpCase c).facts hexpr
    exact ⟨fun x hx => hcl.1 x (f.fv x hx), fun x hx => hcl.2 x (f.jfv x hx)⟩

end Lean.Compiler.LCNF.SimpCaseSpec
