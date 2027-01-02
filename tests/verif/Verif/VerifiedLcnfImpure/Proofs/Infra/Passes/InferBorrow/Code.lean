module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq

/-! The outputs of `inferBorrow` (`Rel`) keep the names and arities of their inputs. -/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-! ## Modules -/

theorem Rel.name_eq {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.name = d₁.name :=
  congrArg (·.name) hr.eq

theorem Rel.params_size {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.params.size = d₁.params.size :=
  Params.BorrowEq.size_eq hr.params

theorem Rel.type_eq {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : d₂.type = d₁.type := by grind [Rel]

theorem Rel.impureSigAgrees
    {d₁ d₂ : Decl .impure} {sig : Signature .impure}
    (hr : Rel d₁ d₂) (h : Impure.Decl.SigAgrees sig d₁)
    : Impure.Decl.SigAgrees sig d₂ :=
  ⟨h.1.trans hr.type_eq.symm, h.2.trans (Params.BorrowEq.types_eq hr.params).symm⟩

end Lean.Compiler.LCNF.InferBorrowSpec
