module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.FixGo
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.ApplyF
import all Lean.Compiler.LCNF.Basic

/-!
A successful run of `inferBorrow` returns its input with the borrow annotations of the parameter
map of a state of the last step of the analysis (`inferBorrow_run_fix`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-- On success, a program returns some value in some state. -/
theorem triple_any {α : Type} (x : CompilerM α) (post : α → CompilerM.Assn)
    : ⦃fun c _ => ∀ a s', post a c s'⦄ x ⦃post; fun _ => True⦄ := by
  grind [CompilerM.triple_iff]

/--
A successful run of `inferBorrow` returns its input with the borrow annotations of the parameter map
of a state `st` of the last step of the analysis, in the state that the pass started in.
-/
theorem inferBorrow_run_fix
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    : ∃ st,
      StepFix decls ctx.phase.toPurity s st ∧ decls' = decls.map (Decl.applyF st.paramMap.map) := by
  have hinf := fun post => infer_fix decls s hwf hrc post
  have happ := fun map post => apply_eq decls hrc s map post
  have hchk := fun ds ov post => triple_any (checkExportAnnotations ds ov) post
  have hsave := fun (ds : Array (Decl .impure)) post =>
    triple_any (ds.forM (·.saveImpure) : CompilerM PUnit) post
  have : ⦃fun _ s₀ => s₀ = s⦄
      (do
          let (map, overridden) ← infer decls
          let decls' ← apply decls map
          checkExportAnnotations decls' overridden
          decls'.forM (·.saveImpure)
          return decls'
        : CompilerM (Array (Decl .impure)))
      ⦃
        fun r c _ =>
          ∃ st,
            StepFix decls c.phase.toPurity s st
              ∧ r = decls.map (Decl.applyF st.paramMap.map);
        fun _ => True
      ⦄ := by
    vcgen [hinf, happ, hchk, hsave]
    case vc1 => exact ⟨StoreEq.refl _, rfl⟩
    case vc2 => exact ⟨_, ‹StepFix decls _ s _›, rfl⟩
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      inferBorrow.run decls
      ⦃
        fun r c _ =>
          ∃ st,
            StepFix decls c.phase.toPurity s st
              ∧ r = decls.map (Decl.applyF st.paramMap.map);
        fun _ => True
      ⦄ :=
    ⟨fun c s₀ h => this.le_wp c s₀ h⟩
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.InferBorrowSpec
