module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRLemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames

/-!
Facts about the relation `Rel` between the inputs and the outputs of `insertResetReuse` that several
of its proofs share.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-! ## Binders -/

/-- The binders of `c₂` are unique and capture no free variable of `c₁`. -/
def RefineInv (c₁ c₂ : Code .impure) : Prop :=
  (Code.binders c₂).Nodup ∧ ∀ y, Code.fv c₁ y → y ∉ Code.binders c₂

theorem RefineInv.sub
    {c₁ c₂ k₁ k₂ : Code .impure}
    (hi : RefineInv c₁ c₂) (hb : (Code.binders k₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y ∨ y ∉ Code.binders k₂)
    : RefineInv k₁ k₂ :=
  ⟨hi.1.sublist hb, fun y hy hm => (hfv y hy).elim (fun h => hi.2 y h (hb.subset hm)) (· hm)⟩

/-! ## Modules -/

theorem Rel.name_eq {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.name = d₁.name :=
  congrArg (·.name) hr.eq

theorem Rel.params_size {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.params.size = d₁.params.size :=
  Params.BorrowEq.size_eq hr.params

theorem Rel.type_eq {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.type = d₁.type := by
  have := congrArg (·.type) hr.eq; simpa using this

theorem Rel.impureSigAgrees
    {d₁ d₂ : Decl .impure} {sig : Signature .impure}
    (hr : Rel d₁ d₂) (h : Impure.Decl.SigAgrees sig d₁)
    : Impure.Decl.SigAgrees sig d₂ :=
  ⟨h.1.trans hr.type_eq.symm, h.2.trans (Params.BorrowEq.types_eq hr.params).symm⟩

end Lean.Compiler.LCNF.ResetReuseSpec
