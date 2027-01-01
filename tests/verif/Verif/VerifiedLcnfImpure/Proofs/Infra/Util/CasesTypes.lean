module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Lemmas
import all Lean.Compiler.LCNF.Basic

/-!
Structural facts about the conditions on the `cases` of code: `Code.CasesImpureTypesKnown` and
`Code.CasesOk`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

theorem Head.casesOk_cases {Q : Name → CtorInfo → Prop} (cs : Cases .impure)
    : Head.CasesOk Q (.cases cs.typeName cs.resultType cs.discr (cs.alts.toList.map Alt.info?))
      ↔ ∀ info k h, Alt.ctorAlt info k h ∈ cs.alts → Q cs.typeName info := by
  simp only [Head.CasesOk, List.mem_map, Array.mem_toList_iff, Alt.info?_eq_some]
  exact ⟨
    fun h info k hh hm => h info ⟨_, hm, k, hh, rfl⟩,
    fun h info ⟨_, hm, k, hh, he⟩ => h info k hh (he ▸ hm)
  ⟩

/-- The condition of `Code.CasesOk` on one alternative of a `cases` on the type `tn`. -/
def Alt.CasesOk (Q : Name → CtorInfo → Prop) (tn : Name) (a : Alt .impure) : Prop :=
  (∀ info k h, a = .ctorAlt info k h → Q tn info) ∧ Code.CasesOk Q a.getCode

/-- The condition of `Code.CasesOk` on the alternatives of a `cases` on the type `tn`. -/
def Alts.CasesOk (Q : Name → CtorInfo → Prop) (tn : Name) (alts : List (Alt .impure)) : Prop :=
  ∀ a ∈ alts, Alt.CasesOk Q tn a

theorem Code.casesOk_cases {Q : Name → CtorInfo → Prop} (cs : Cases .impure)
    : Code.CasesOk Q (.cases cs) ↔ ∀ a ∈ cs.alts, Alt.CasesOk Q cs.typeName a := by
  simp only [Code.all_cases, Head.lift_cases, Head.casesOk_cases, Alt.CasesOk]
  exact ⟨
    fun h a ha => ⟨fun info k hh he => h.1 info k hh (he ▸ ha), h.2 a ha⟩,
    fun h => ⟨fun info k hh hm => (h _ hm).1 info k hh rfl, fun a ha => (h a ha).2⟩
  ⟩

theorem Code.casesOk_cases_mk
    {Q : Name → CtorInfo → Prop} (tn : Name) (rt : Expr) (d : FVarId) (alts : List (Alt .impure))
    : Code.CasesOk Q (.cases ⟨tn, rt, d, ⟨alts⟩⟩) ↔ Alts.CasesOk Q tn alts := by
  simp only [Code.casesOk_cases, Alts.CasesOk, Cases.alts, Cases.typeName, List.mem_toArray]

theorem Alts.casesOk_ctorAlt
    {Q : Name → CtorInfo → Prop} {tn : Name} {info : CtorInfo} {k : Code .impure} {h}
    {alts : List (Alt .impure)}
    : Alts.CasesOk Q tn (.ctorAlt info k h :: alts)
      ↔ Q tn info ∧ Code.CasesOk Q k ∧ Alts.CasesOk Q tn alts := by
  simp [Alts.CasesOk, Alt.CasesOk, Alt.getCode, and_assoc]

theorem Alts.casesOk_default
    {Q : Name → CtorInfo → Prop} {tn : Name} {k : Code .impure} {alts : List (Alt .impure)}
    : Alts.CasesOk Q tn (.default k :: alts) ↔ Code.CasesOk Q k ∧ Alts.CasesOk Q tn alts := by
  simp [Alts.CasesOk, Alt.CasesOk, Alt.getCode]

end Lean.Compiler.LCNF.Sem
