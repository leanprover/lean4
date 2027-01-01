module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Syntactic facts about the output of `explicitRc` that `expandResetReuse` needs, from the same facts
about its input. The pass only inserts `inc` and `dec` and renames array accesses (`Code.RcIns`).
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

variable {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}

/--
`explicitRc` keeps a condition on the instructions that holds of `inc` and `dec` and that the
renaming of an array access preserves.
-/
theorem explicitRc_allH
    {H : Head → Prop}
    (hinc : ∀ x n chk p, H (.inc x n chk p)) (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    (hlet : ∀ x bn ty v v', RenameOk v v' → H (.let ⟨x, bn, ty, v⟩) → H (.let ⟨x, bn, ty, v'⟩))
    (hjp : ∀ j bn ps ps' ty,
      ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId)
        → ps'.toList.map (·.type) = ps.toList.map (·.type)
        → H (.jp j bn ps ty) → H (.jp j bn ps' ty))
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl) (hin : ∀ decl ∈ decls, Decl.AllH H decl)
    : ∀ decl ∈ decls', Decl.AllH H decl := by
  intro d' hd'
  obtain ⟨d, hd, f, rfl, hf⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  exact (hin d hd).mapCode fun c hv => (hf c hv).allH hinc hdec hlet hjp

mutual

theorem Code.RcIns.reusesSized {t : FVarId} {n : Nat} {c c' : Code .impure}
    : Code.RcIns c c' → Code.ReusesSized t n c → Code.ReusesSized t n c'
  | .inc h, hs
  | .dec h, hs => by
    have := Code.RcIns.reusesSized h hs; exact this
  | .let_ hr h, hs => by
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩
    · exact ⟨hs.1, Code.RcIns.reusesSized h hs.2⟩
    · exact ⟨trivial, Code.RcIns.reusesSized h hs.2⟩
  | .jp _ _ hb hk, hs =>
    ⟨Code.RcIns.reusesSized hb hs.1, Code.RcIns.reusesSized hk hs.2⟩
  | .cases h, hs =>
    Alts.RcIns.reusesSized h hs
  | .jmp, hs
  | .ret, hs
  | .returnValues, hs
  | .unreach, hs =>
    hs
  | .letValues h, hs
  | .uset h, hs
  | .sset h, hs => by
    have := Code.RcIns.reusesSized h hs; exact this

theorem Alts.RcIns.reusesSized {t : FVarId} {n : Nat} {as as' : List (Alt .impure)}
    : Alts.RcIns as as' → Alts.ReusesSized t n as → Alts.ReusesSized t n as'
  | .nil, hs => hs
  | .ctor hk ha, hs
  | .default hk ha, hs =>
    ⟨Code.RcIns.reusesSized hk hs.1, Alts.RcIns.reusesSized ha hs.2⟩

end

mutual

theorem Code.RcIns.resetsSized {c c' : Code .impure}
    : Code.RcIns c c' → Code.ResetsSized c → Code.ResetsSized c'
  | .inc h, hs
  | .dec h, hs => by
    have := Code.RcIns.resetsSized h hs; exact this
  | .let_ hr h, hs => by
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩
    · refine ⟨?_, Code.RcIns.resetsSized h hs.2⟩
      have h1 := hs.1
      split at h1
      · simp only [*]; exact Code.RcIns.reusesSized h h1
      · first | trivial | (split <;> simp_all)
    · exact ⟨trivial, Code.RcIns.resetsSized h hs.2⟩
  | .jp _ _ hb hk, hs =>
    ⟨Code.RcIns.resetsSized hb hs.1, Code.RcIns.resetsSized hk hs.2⟩
  | .cases h, hs =>
    Alts.RcIns.resetsSized h hs
  | .jmp, hs
  | .ret, hs
  | .returnValues, hs
  | .unreach, hs =>
    hs
  | .letValues h, hs
  | .uset h, hs
  | .sset h, hs => by
    have := Code.RcIns.resetsSized h hs; exact this

theorem Alts.RcIns.resetsSized {as as' : List (Alt .impure)}
    : Alts.RcIns as as' → Alts.ResetsSized as → Alts.ResetsSized as'
  | .nil, hs => hs
  | .ctor hk ha, hs
  | .default hk ha, hs =>
    ⟨Code.RcIns.resetsSized hk hs.1, Alts.RcIns.resetsSized ha hs.2⟩

end

/-- `explicitRc` keeps `Decl.ResetsSized`. -/
public theorem explicitRc_resetsSized
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, Decl.ResetsSized decl)
    : ∀ decl ∈ decls', Decl.ResetsSized decl := by
  intro d' hd'
  obtain ⟨d, hd, f, rfl, hf⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  have hi := hin d hd
  unfold Decl.ResetsSized at hi ⊢
  cases hv : d.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at hi
    simp only [DeclValue.mapCode]
    exact (hf c hv).resetsSized hi

/-- `explicitRc` keeps `Decl.ImpureTypesKnown`. -/
public theorem explicitRc_impureTypesKnown
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl)
    : ∀ decl ∈ decls', Decl.ImpureTypesKnown decl := by
  intro d' hd'
  obtain ⟨d, hd, f, rfl, hf⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  have hi := hin d hd
  refine ⟨
    hi.1,
    hi.2.1,
    hi.2.2.mapCode fun c hv => (hf c hv).allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) ?_ ?_
  ⟩
  · rintro _ _ _ _ _ (rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩) h
    · exact h
    · exact ⟨h.1, trivial⟩
  · intro _ _ ps ps' _ _ htys ⟨h1, h2⟩
    refine ⟨h1, fun p' hp' => ?_⟩
    have hm : p'.type ∈ ps.toList.map (·.type) := htys ▸ List.mem_map_of_mem hp'
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
    exact hpe ▸ h2 p hp

/-- `explicitRc` keeps `Decl.ReusesObject`. -/
public theorem explicitRc_reusesObject
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, Decl.ReusesObject decl)
    : ∀ decl ∈ decls', Decl.ReusesObject decl :=
  explicitRc_allH
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hr h => by
      rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩
      · exact h
      · intro _ _ _ _ _ hv; cases hv)
    (fun _ _ _ _ _ _ _ => id)
    hrun hpre hjps hin

end Lean.Compiler.LCNF.ExplicitRcModel
