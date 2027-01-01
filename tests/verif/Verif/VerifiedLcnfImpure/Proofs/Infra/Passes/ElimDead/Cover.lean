module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
import all Lean.Compiler.LCNF.Basic

/-!
`elimDeadVars` keeps `Code.SetsFollow`, `Code.CtorsCoveredR` and `Code.ReuseCovered`: it drops the
sets of an object exactly when it drops the object, since a set does not count as a use of its
target, and the instructions other than `reset`s that it drops do not lie between an allocation and
its sets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/-- The facts about `Code.elimDead c s`. -/
structure CovFacts (c : Code .impure) (r : Code .impure × Used) : Prop where
  follow : ∀ o, Code.SetsFollow o c → Code.SetsFollow o r.1
  notSet : ∀ o, Code.isSet c = false → Code.SetsFollow o c → Code.isSet r.1 = false
  dropped : ∀ a, Code.SetsFollow (some a) c → r.2 a = false → Code.isSet r.1 = false
  kept
    : ∀ a, Code.SetsFollow (some a) c → r.2 a = true → Code.setsAfterR a r.1 = Code.setsAfterR a c
  covered
    : ∀ o,
      Code.SetsFollow o c → Code.CtorsCoveredR c → Code.ReuseCovered c
        → Code.CtorsCoveredR r.1 ∧ Code.ReuseCovered r.1

structure AltsCovFacts (alts : List (Alt .impure)) (r : List (Alt .impure) × Used) : Prop where
  follow : Alts.SetsFollow alts → Alts.SetsFollow r.1
  covered
    : Alts.SetsFollow alts → Alts.CtorsCoveredR alts → Alts.ReuseCovered alts
      → Alts.CtorsCoveredR r.1 ∧ Alts.ReuseCovered r.1

theorem covFacts_iff (c : Code .impure) (r : Code .impure × Used)
    : CovFacts c r
      ↔ ((∀ o, Code.SetsFollow o c → Code.SetsFollow o r.1)
        ∧ (∀ o, Code.isSet c = false → Code.SetsFollow o c → Code.isSet r.1 = false)
        ∧ (∀ a, Code.SetsFollow (some a) c → r.2 a = false → Code.isSet r.1 = false)
        ∧ (∀ a,
          Code.SetsFollow (some a) c → r.2 a = true
            → Code.setsAfterR a r.1 = Code.setsAfterR a c)
        ∧ ∀ o,
          Code.SetsFollow o c → Code.CtorsCoveredR c → Code.ReuseCovered c
            → Code.CtorsCoveredR r.1 ∧ Code.ReuseCovered r.1) :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem altsCovFacts_iff (alts : List (Alt .impure)) (r : List (Alt .impure) × Used)
    : AltsCovFacts alts r
      ↔ ((Alts.SetsFollow alts → Alts.SetsFollow r.1)
        ∧ (Alts.SetsFollow alts → Alts.CtorsCoveredR alts → Alts.ReuseCovered alts
          → Alts.CtorsCoveredR r.1 ∧ Alts.ReuseCovered r.1)) :=
  ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

attribute [local grind =] covFacts_iff altsCovFacts_iff

/-- A kept `reset` does not end the sets after an allocation. -/
theorem CovFacts.reset
    {x : FVarId} {bn : Name} {ty : Expr} {n : Nat} {z : FVarId} {h : Purity.impure = .impure}
    {k k' : Code .impure} {s : Used} (ih : CovFacts k (k', s))
    : CovFacts (.let ⟨x, bn, ty, .reset n z h⟩ k)
        (.let ⟨x, bn, ty, .reset n z h⟩ k', collectLetValue s (.reset n z h)) := by
  refine ⟨fun _ hs => ih.follow _ hs, fun _ hn hs => ih.notSet _ hn hs, fun a hs hu => ?_,
    fun a hs hu => ?_, fun _ hs hc hr => ?_⟩
  · simp only [collectLetValue] at hu
    obtain ⟨haz, hsa⟩ :=
      not_or.1 fun h' : a = z ∨ s a = true => by rw [(Used.insert_iff s z a).2 h'] at hu; cases hu
    simp only [Code.SetsFollow, LetValue.setsTarget, Option.some.injEq, haz, ↓reduceIte] at hs
    exact ih.dropped a hs (Bool.eq_false_iff.2 hsa)
  · show Code.setsAfterR a k' = Code.setsAfterR a k
    simp only [Code.SetsFollow, LetValue.setsTarget, Option.some.injEq] at hs
    by_cases haz : a = z
    · simp only [haz, ↓reduceIte] at hs
      rw [Code.setsAfterR_of_not_isSet hs.not_isSet,
        Code.setsAfterR_of_not_isSet (ih.notSet none hs.not_isSet hs)]
    · simp only [haz, ↓reduceIte] at hs
      simp only [collectLetValue, Used.insert_iff, haz, false_or] at hu
      exact ih.kept a hs hu
  · have := ih.covered _ hs hc.2 hr.2
    exact ⟨⟨trivial, this.1⟩, ⟨trivial, this.2⟩⟩

theorem Code.ED.cov
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : CovFacts c (c', s') := by
  induction h using Code.ED.rec (motive_2 := fun alts _ alts' s' _ => AltsCovFacts alts (alts', s'))
  case letKeep _ _ _ v _ _ _ _ _ _ ih =>
    cases v
    case reset => exact ih.reset
    all_goals
      simp only [covFacts_iff, Code.ctorsCoveredR_let_iff, Code.reuseCovered_let_iff]
      grind [coverage, LetValue.safeToElim, Used.insert_iff, collectLetValue, collectLetValue_mono]
  case letDrop _ _ _ v _ _ _ _ _ _ _ _ =>
    cases v <;> simp only [covFacts_iff] <;> grind [coverage, LetValue.safeToElim]
  all_goals
    (try simp only [covFacts_iff])
    <;> grind [coverage, LetValue.safeToElim, Used.insert_iff, collectArg_iff]

theorem Decl.elimDeadVars_cov (decl : Decl .impure)
    : Decl.SetsFollow decl → Decl.CtorsCoveredR decl ∧ Decl.ReuseCovered decl
      → Decl.CtorsCoveredR (Decl.elimDeadVars decl)
        ∧ Decl.ReuseCovered (Decl.elimDeadVars decl) := by
  unfold Decl.SetsFollow Decl.CtorsCoveredR Decl.ReuseCovered Decl.elimDeadVars
  rcases hv : decl.value with c | e <;> simp only [DeclValue.mapCode]
  · exact fun hs hc => (Code.ed_elimDead c fun _ => false).cov.covered _ hs hc.1 hc.2
  · exact fun _ => id

end Lean.Compiler.LCNF.ElimDeadSpec
