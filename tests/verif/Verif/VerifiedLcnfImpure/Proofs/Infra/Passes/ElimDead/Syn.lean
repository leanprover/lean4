module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic

/-! `elimDeadVars` keeps the sizes of `reuse`s: dropping a `reset` only forgets a token. -/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

theorem LetValue.addToken_sub (T : FVarId → Nat → Prop) (x : FVarId) (v : LetValue .impure)
    : ∀ y n, T y n → LetValue.addToken T x v y n := by
  intro y n h
  cases v <;> simp only [LetValue.addToken] <;> first | exact h | exact .inr h

theorem Code.ED.reuseSizes
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ T, Code.ReuseSizes T c → Code.ReuseSizes T c' := by
  induction h using
      Code.ED.rec
        (motive_2 := fun alts _ alts' _ _ => ∀ T, Alts.ReuseSizes T alts → Alts.ReuseSizes T alts')
    <;> grind [Code.ReuseSizes, Alts.ReuseSizes, Code.ReuseSizes.mono, LetValue.addToken_sub]

theorem Decl.elimDeadVars_impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl)
    : Decl.ImpureTypesKnown (Decl.elimDeadVars decl) :=
  ⟨h.1, h.2.1, Decl.elimDeadVars_allH h.2.2⟩

theorem Decl.elimDeadVars_reuseSizes {decl : Decl .impure}
    : Decl.ReuseSizes decl → Decl.ReuseSizes (Decl.elimDeadVars decl) := by
  unfold Decl.ReuseSizes Decl.elimDeadVars
  rcases hv : decl.value with c | e <;> simp only [DeclValue.mapCode]
  · exact (Code.ed_elimDead c _).reuseSizes _
  · exact id

end Lean.Compiler.LCNF.ElimDeadSpec
