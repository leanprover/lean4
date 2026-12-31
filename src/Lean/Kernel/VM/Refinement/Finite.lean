/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Recover the modulus from the source expression of a Fin numeral. -/

namespace Lean.Kernel.VM.Refinement.Finite
open Lean
open Soundness (slots slots_closed)

open Derive

-- Keep the width and proof opaque. A width inferred from a nested constructor
-- can occur several times in the elaborated numeral.
def finArgs : (e : Expr) → Option (Pattern2 e)
  | .app (.app (.app (.const ``OfNat.ofNat us) ty) lit)
      (.app (.app (.app (.const ``Fin.instOfNat vs) n) h) x) =>
    some ⟨x,n,.app (.app (.app (.const ``OfNat.ofNat us.length) (.hole 3)) (.hole 4))
      (.app (.app (.app (.const ``Fin.instOfNat vs.length) (.hole 1)) (.hole 2)) (.hole 0)),
      fun ρ => ⟨_,slots_closed (ρ.read_closed x) (ρ.read_closed n) (ρ.read_closed h)
        (ρ.read_closed ty) (ρ.read_closed lit) (ρ.read_closed x) (ρ.read_closed n), rfl, rfl, rfl⟩⟩
  | .app (.app (.app (.const op us) n) h) x => do
    guard (op == ``Fin.ofNat || op == ``Fin.Internal.ofNat)
    return ⟨x,n,.app (.app (.app (.const op us.length) (.hole 1)) (.hole 2)) (.hole 0),
      fun ρ => ⟨_,inst_closed ρ x n h,rfl,rfl,rfl⟩⟩
  | _ => none

def finSource (c : Context) {e : Expr} (shape : Pattern2 e) :
    Option (PLift (∀ (ρ : Locals) v,
      (ScalarType.nat.rep c).holds v (ρ.read (.app (.app (.const ``Nat.mod []) shape.a) shape.b)) →
      ((ScalarType.wrap Wrapper.fin .nat).rep c).holds v (ρ.read e))) := do
  match ctor : Derive.run c.env c.limit [] shape.pat with
  | some (.ctor ``Fin.mk (pat :: rest)) =>
    if eq : Wrapper.validFields Wrapper.fin pat rest ∧
        Derive.run c.env c.limit [] pat = some (.op ``Nat.mod [.hole 0, .hole 1]) then
      return ⟨by
        intro ρ v hv
        obtain ⟨σ,closed,hx,hy,src⟩ := shape.source ρ
        rw [src]
        have obj : Returns c (Soundness.fill σ shape.pat) []
            (.ctor ``Fin.mk (Soundness.fill σ pat :: rest.map (Soundness.fill σ))) :=
          .of_gives (Soundness.run_ok (ctx := c.model) closed
            (by simp [Soundness.holds]) ctor ⟨0,fun _ _ => rfl⟩)
        refine .inl ⟨_, _, obj, Wrapper.fields closed eq.1, ScalarType.observes hv ?_⟩
        intro v hv
        apply Returns.of_gives
        apply Soundness.run_ok (ctx := c.model) closed (by simp [Soundness.holds]) eq.2
        simp only [Soundness.job,List.map,Soundness.fill,hx,hy]
        exact hv.unapp.unapp.gives⟩
    else none
  | _ => none

end Lean.Kernel.VM.Refinement.Finite
