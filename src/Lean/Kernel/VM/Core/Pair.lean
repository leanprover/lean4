/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Run

/-! Emit a strict binary call with a proof specialized to the two operands. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}
  {a b e : Expr} {A B R : ScalarType}

def Output.strictPairWith (layouts : Layouts env)
    (name : Name) (f : Binary) (x : Output env Γ a ds) (y : Output env Γ b x.decls)
    (left : ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      NatCode (contextAt env p) p Γ x.code a A)
    (right : ∀ p : Program, HasFields p → Extends y.decls (linked p) →
      NatCode (contextAt env p) p Γ y.code b B)
    (ok : KeysOk env y.decls.imports.keys → ∀ (p : Program) (ρ : Locals),
      EnoughBytes (contextAt env p) → ∀ {v w s},
      (A.rep (contextAt env p)).holds (v,s) (ρ.read a) →
      (B.rep (contextAt env p)).holds (w,s) (ρ.read b) →
      (R.rep (contextAt env p)).holds (f v w,s) (ρ.read e))
    (origin : Origin .anonymous (.binary f) := .opaqueFn) :
    Output env Γ e ds :=
  let decl : Decl := ⟨name,2,3,0,.prim (.binary f) .anonymous origin,false⟩
  .scalar {y.decls.push decl with layouts} (.call y.decls.size #[x.code,y.code]) R
    (x.grows.trans (y.grows.trans (.push decl))) fun p fields hp => by
      obtain ⟨lt,atIndex⟩ := hp.last
      have before := (Extends.push decl).trans hp
      have lhs := left p fields (y.grows.trans before)
      have rhs := right p fields before
      apply NatCode.ofSucc
      intro vs ρ limit bindings d s valid
      refine Realizes.binaryPrim (f := f) valid lt ⟨_,_,by rw [atIndex]⟩
        (fun _ h => Realizes.demandOfEval (ty := A) h (lhs.ready limit bindings))
        (fun _ h => Realizes.demandOfEval (ty := B) h (rhs.ready limit bindings)) ?_
      intro v w st s' hv hw
      unfold binaryResult
      split
      · exact R.stuck _ _ _ _
      · split
        · exact R.stuck _ _ _ _
        · exact ok (before.needs p rfl).1.2.2.1 p ρ limit (ScalarType.restate hv s') hw

def Output.strictPair (name : Name) (f : Binary) (x : Output env Γ a ds) (y : Output env Γ b x.decls)
    (left : ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      NatCode (contextAt env p) p Γ x.code a A)
    (right : ∀ p : Program, HasFields p → Extends y.decls (linked p) →
      NatCode (contextAt env p) p Γ y.code b B)
    (ok : ∀ (p : Program) (ρ : Locals), EnoughBytes (contextAt env p) → ∀ {v w s},
      (A.rep (contextAt env p)).holds (v,s) (ρ.read a) →
      (B.rep (contextAt env p)).holds (w,s) (ρ.read b) →
      (R.rep (contextAt env p)).holds (f v w,s) (ρ.read e)) :
    Output env Γ e ds :=
  .strictPairWith y.decls.layouts name f x y left right fun _ => ok

end Lean.Kernel.VM.Core
