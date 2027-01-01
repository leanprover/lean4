module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapM

/-!
`mapM` in `CompilerM` relates its input to its output pointwise when every step relates its
argument to its result, keeping an invariant of the state (an instance of `Array.mapM_pp`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF

theorem array_mapM_rel
    {α β : Type}
    (F : CompilerM.State → Prop) (R : α → β → Prop) (f : α → CompilerM β) (xs : Array α)
    (hf : ∀ x ∈ xs, ∀ post : β → CompilerM.Assn,
      ⦃fun c s => F s ∧ ∀ y s', R x y → F s' → post y c s'⦄ f x ⦃post⦄)
    (post : Array β → CompilerM.Assn)
    : ⦃fun c s => F s ∧ ∀ ys s', AlphaEqv.ListRel R xs.toList ys.toList → F s' → post ys c s'⦄
      xs.mapM f
      ⦃post⦄ :=
  ⟨fun c s h =>
    (Array.mapM_pp f ⊥
      (fun _ _ s => F s)
      (fun _ _ s => F s)
      (fun x _ _ y s' => R x y ∧ F s')
      (fun l _ _ ys s' => AlphaEqv.ListRel R l ys ∧ F s')
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h.2)
      (fun _ _ h => ⟨trivial, h⟩)
      (fun _ _ _ _ _ _ _ _ _ h h' => ⟨⟨h.1, h'.1⟩, h'.2⟩)
      xs
      (fun x hx post =>
        ⟨fun c s h => (hf x hx post).le_wp c s ⟨h.1, fun y s' hr hF => h.2 y s' ⟨hr, hF⟩⟩⟩)
      post).le_wp c s ⟨h.1, fun ys s' hr => h.2 ys s' hr.1 hr.2⟩⟩

end Lean.Compiler.LCNF
