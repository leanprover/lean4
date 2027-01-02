module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic

/-!
Syntactic facts about the outputs of `insertResetReuse`: every `reset` is of the discriminant of an
enclosing `cases` alternative of a constructor with fields (`Decl.ResetsRef`), the `reuse`s of a
token have as many fields as its `reset` (`Decl.ReuseSizes`), constructor applications keep their
arities, and the types of `cases` are still those of their constructors.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-! ## Reuse sizes -/

theorem LetValue.addToken_of_noMemory
    {T : FVarId → Nat → Prop} {x : FVarId} {v : LetValue .impure} (h : LetValue.NoMemory v)
    : LetValue.addToken T x v = T := by
  cases v <;> simp_all [LetValue.addToken, LetValue.NoMemory]

mutual

/--
The `reuse`s that `Code.RR` introduces have the sizes of their `reset`s, if the tokens `T` in scope
are those of `W`, which is functional and fresh for `c₂`.
-/
theorem Code.RRCore.reuseSizes
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RR R W c₁ c₂) (hpre : Code.LetValuesNoMemory c₁) (har : Code.CtorArity c₁)
    (hnd : (Code.binders c₂).Nodup) (hW : ∀ w info, W w info → w ∉ Code.binders c₂)
    (hWf : ∀ w info info', W w info → W w info' → info = info')
    {T : FVarId → Nat → Prop} (hT : ∀ y n, T y n → ∃ info, W y info ∧ n = info.size)
    : Code.ReuseSizes T c₂ :=
  match h with
  | .reset w bn x info hx _ h => by
    simp only [Code.binders, List.nodup_cons] at hnd hW
    refine ⟨fun _ _ _ _ _ hv => (by cases hv), h.reuseSizes hpre har hnd.2 ?_ ?_ ?_⟩
    · rintro w' info' (⟨rfl, rfl⟩ | hw')
      · exact hnd.1
      · exact fun hm => hW w' info' hw' (.tail _ hm)
    · rintro w' i₁ i₂ (⟨rfl, rfl⟩ | h₁) (⟨he, rfl⟩ | h₂)
      · rfl
      · exact absurd (List.mem_cons_self ..) (hW _ _ h₂)
      · subst he; exact absurd (List.mem_cons_self ..) (hW _ _ h₁)
      · exact hWf _ _ _ h₁ h₂
    · rintro y n (⟨rfl, rfl⟩ | hy)
      · exact ⟨info, .inl ⟨rfl, rfl⟩, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := hT y n hy
        exact ⟨i, .inr hi, rfl⟩
  | .let decl h => by
    simp only [Code.binders, List.nodup_cons] at hnd hW
    refine ⟨fun w info u as h' hv => ?_, ?_⟩
    · have : LetValue.NoMemory decl.value := hpre.1; rw [hv] at this; exact this.elim
    · rw [LetValue.addToken_of_noMemory hpre.1]
      exact h.reuseSizes hpre.2 har.2 hnd.2 (fun w info hw hm => hW w info hw (.tail _ hm)) hWf hT
  | .reuse decl w info i ys hw hv hl h => by
    simp only [Code.binders, List.nodup_cons] at hnd hW
    refine ⟨
      fun w' info' u as h' hv' n hn => ?_,
      h.reuseSizes hpre.2 har.2 hnd.2 (fun w info hw hm => hW w info hw (.tail _ hm)) hWf hT
    ⟩
    cases hv'
    obtain ⟨i', hi', rfl⟩ := hT w n hn
    cases hWf _ _ _ hw hi'
    exact ⟨(har.1 _ _ _ hv).trans hl.1, hl.1⟩
  | .reconstruct .. => trivial
  | .jp _ _ _ _ _ _ hb hk => by
    have hnd' := hnd
    simp only [Code.binders, List.nodup_cons, List.nodup_append] at hnd'
    exact ⟨
      hb.reuseSizes hpre.2.1 har.2.1 hnd'.1.2.1
        (fun w info hw hm => hW w info hw (by simp [Code.binders, hm]))
        hWf hT,
      hk.reuseSizes hpre.2.2 har.2.2 hnd'.2.1
        (fun w info hw hm => hW w info hw (by simp [Code.binders, hm]))
        hWf hT
    ⟩
  | .cases tn rt d halts => halts.reuseSizes hpre.2 har.2 hnd hW hWf hT
  | .letValues ps _ _ h => by
    simp only [Code.binders, List.nodup_append] at hnd
    exact h.reuseSizes hpre.2 har.2 hnd.2.1
      (fun w info hw hm => hW w info hw (by simp [Code.binders, hm])) hWf hT
  | .sset x i o y t h | .uset x i y h => h.reuseSizes hpre.2 har.2 hnd hW hWf hT
  | .return _ | .returnValues _ | .jmp .. | .unreach _ => trivial

theorem Alts.RRCore.reuseSizes
    {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RR R W d alts₁ alts₂) (hpre : Alts.LetValuesNoMemory alts₁)
    (har : Alts.CtorArity alts₁) (hnd : (Alts.binders alts₂).Nodup)
    (hW : ∀ w info, W w info → w ∉ Alts.binders alts₂)
    (hWf : ∀ w info info', W w info → W w info' → info = info')
    {T : FVarId → Nat → Prop} (hT : ∀ y n, T y n → ∃ info, W y info ∧ n = info.size)
    : Alts.ReuseSizes T alts₂ :=
  match h with
  | .nil => trivial
  | .ctorAlt info hk ha | .default hk ha => by
    simp only [Alts.binders, List.nodup_append] at hnd
    exact ⟨
      hk.reuseSizes hpre.1 har.1 hnd.1
        (fun w info hw hm => hW w info hw (List.mem_append_left _ hm))
        hWf hT,
      ha.reuseSizes hpre.2 har.2 hnd.2.1
        (fun w info hw hm => hW w info hw (List.mem_append_right _ hm))
        hWf hT
    ⟩

end

/-! ## Declarations -/

theorem Rel.reuseSizes
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hpre : Decl.PreRC d₁) (har : Decl.CtorArity d₁)
    : Decl.ReuseSizes d₂ := by
  have hv := hr.value
  have hu := hr.fresh
  rw [Decl.preRC_iff] at hpre
  unfold Decl.ReuseSizes
  unfold Decl.UniqueBinders at hu
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> simp only [DeclValue.RR] at hv
  · rw [hv₁] at hpre
    rw [hv₂] at hu
    exact hv.reuseSizes hpre.2 (har.code hv₁) (List.nodup_append.1 hu).2.1
      (fun _ _ h => h.elim)
      (fun _ _ _ h => h.elim)
      fun _ _ h => h.elim
  all_goals first | exact hv.elim | trivial

theorem Rel.ctorArity {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.CtorArity d₁ → Decl.CtorArity d₂ :=
  hr.allH
    (fun _ _ _ _ _ _ _ hv => nomatch hv)
    (fun _ _ _ _ _ _ _ _ _ _ hv => nomatch hv)
    (fun _ _ _ _ _ _ => id)
    (fun _ => trivial)

theorem Rel.impureTypesKnown {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (ht : Decl.ImpureTypesKnown d₁)
    : Decl.ImpureTypesKnown d₂ := by
  have htype : d₂.type = d₁.type := by have := congrArg (·.type) hr.eq; simpa using this
  exact ⟨
    htype ▸ ht.1,
    hr.params.knownImpureTy ht.2.1,
    hr.allH
      (fun _ _ _ _ => ⟨.inr (.inl rfl), trivial⟩)
      (fun _ _ _ _ _ _ h => ⟨h.1, trivial⟩)
      (fun _ _ _ _ _ hp h => ⟨h.1, hp.knownImpureTy h.2⟩)
      (fun _ => trivial)
      ht.2.2
  ⟩

theorem Rel.casesOk {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) {Q : Name → CtorInfo → Prop}
    : Decl.CasesOk Q d₁ → Decl.CasesOk Q d₂ :=
  hr.allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => id)
    (fun _ => trivial)

theorem Rel.casesTypes {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.CasesImpureTypesKnown d₁ → Decl.CasesImpureTypesKnown d₂ :=
  hr.allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => id)
    (fun _ => trivial)

/-- A successful run of the pass relates its input to its output by `RelR`. -/
theorem resetReuse_run_relR
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hs : ∀ decl ∈ decls, Pre decl s)
    : AlphaEqv.ListRel RelR decls.toList decls'.toList := by
  have := CompilerM.triple_iff.1 (passSpecR decls hwf hpre) ctx s hs
  rw [h] at this
  exact this

/--
The syntactic facts about the outputs of a successful run: `reset`s are of constructors with fields
of enclosing `cases`, `reuse`s have the sizes of their `reset`s, and the arities of constructors are
kept.
-/
theorem resetReuse_syn
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hs : ∀ decl ∈ decls, Pre decl s)
    (har : ∀ decl ∈ decls, Decl.CtorArity decl)
    : ∀ decl' ∈ decls', Decl.ResetsRef decl' ∧ Decl.ReuseSizes decl' ∧ Decl.CtorArity decl' := by
  intro d' hd'
  obtain ⟨d, hd, hr, hrr⟩ := (resetReuse_run_relR h hwf hpre hs).exists_of_mem_array hd'
  exact ⟨hrr, hr.reuseSizes (hpre d hd) (har d hd), hr.ctorArity (har d hd)⟩

theorem resetReuse_casesOk
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hs : ∀ decl ∈ decls, Pre decl s)
    {Q : Name → CtorInfo → Prop} (hc : ∀ decl ∈ decls, Decl.CasesOk Q decl)
    : ∀ decl' ∈ decls', Decl.CasesOk Q decl' := by
  intro d' hd'
  obtain ⟨d, hd, hr, -⟩ := (resetReuse_run_relR h hwf hpre hs).exists_of_mem_array hd'
  exact hr.casesOk (hc d hd)

end Lean.Compiler.LCNF.ResetReuseSpec
