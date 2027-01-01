module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic

/-!
`simpCase` keeps the syntactic facts that hold of the code of every alternative: the sizes of
`reuse`s, the arities of constructors, and the types of `cases`, whose remaining constructor
alternatives are alternatives of the input.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

/-- A property of code that holds of a `cases` iff it holds of the codes of its alternatives. -/
structure AltsProp (P : Code .impure → Prop) : Prop where
  cases : ∀ cs : Cases .impure, P (.cases cs) ↔ ∀ a ∈ cs.alts, P a.getCode
  unreach : ∀ t, P (.unreach t)

theorem simplifyCases_prop
    {P : Code .impure → Prop} (hP : AltsProp P) (c : Cases .impure) (h : P (.cases c))
    : P (simplifyCases c) := by
  rw [hP.cases] at h
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he]
  · exact hP.unreach _
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact he' ▸ h a' ha'
  · rw [hP.cases, Cases.alts_updateAlts]
    intro a ha
    obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact he' ▸ h a' ha'

theorem altsProp_reuseSizes (T : FVarId → Nat → Prop) : AltsProp (Code.ReuseSizes T) :=
  ⟨fun _ => Code.reuseSizes_cases _, fun _ => trivial⟩

theorem Code.SC.reuseSizes {c c' : Code .impure} (h : Code.SC c c')
    : ∀ {T : FVarId → Nat → Prop}, Code.ReuseSizes T c → Code.ReuseSizes T c' := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        ∀ {T : FVarId → Nat → Prop}, Alts.ReuseSizes T as → Alts.ReuseSizes T as') with
  | cases _ ih => exact fun h => simplifyCases_prop (altsProp_reuseSizes _) _ (ih h)
  | _ => grind [Code.ReuseSizes, Alts.ReuseSizes]

theorem Code.simpCase_impureTypesKnown (c : Code .impure) (h : Code.ImpureTypesKnown c)
    : Code.ImpureTypesKnown (SimpCaseSpec.Code.simpCase c) :=
  (Code.sc_simpCase c).allH (fun _ _ _ _ _ _ => id) (fun _ _ _ _ => id) h

theorem Decl.simpCase_impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl)
    : Decl.ImpureTypesKnown (Decl.simpCase decl) :=
  ⟨h.1, h.2.1, Decl.simpCase_allH (fun _ _ _ _ _ _ => id) (fun _ _ _ _ => id) h.2.2⟩

theorem Decl.simpCase_casesTypes {decl : Decl .impure} (h : Decl.CasesImpureTypesKnown decl)
    : Decl.CasesImpureTypesKnown (Decl.simpCase decl) :=
  Decl.simpCase_allH (fun _ _ _ _ _ _ => id) (fun _ _ _ _ _ => trivial) h

theorem Decl.simpCase_casesOk
    {Q : Name → CtorInfo → Prop} {decl : Decl .impure} (h : Decl.CasesOk Q decl)
    : Decl.CasesOk Q (Decl.simpCase decl) :=
  Decl.simpCase_allH (fun _ _ _ _ _ hs h info hi => h info (hs.mem hi)) (fun _ _ _ _ _ => trivial) h

theorem Decl.simpCase_ctorArity {decl : Decl .impure} (h : Decl.CtorArity decl)
    : Decl.CtorArity (Decl.simpCase decl) :=
  Decl.simpCase_allH (fun _ _ _ _ _ _ => id) (fun _ _ _ _ _ => trivial) h

theorem Decl.simpCase_reuseSizes {decl : Decl .impure}
    : Decl.ReuseSizes decl → Decl.ReuseSizes (Decl.simpCase decl) := by
  unfold Decl.ReuseSizes Decl.simpCase
  rcases hv : decl.value with c | e <;> simp only [DeclValue.mapCode]
  · exact (Code.sc_simpCase c).reuseSizes
  · exact id

end Lean.Compiler.LCNF.SimpCaseSpec
