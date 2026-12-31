/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StringEq
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.StringRules

/-! Connect the string equality primitive to the active decision procedure. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {id : Nat} {n : Name}
  {Γ : List Slot} {a b : Expr} {x y : Code} {t : Spec.Term}

theorem StringEq.decision {v : Bool} (ok : StringEq.check c n)
    (result : Soundness.DecideListProof.Returns c.model t v) :
    (Integer.decision.rep c).holds (.dec v,s) t := by
  obtain ⟨pf,closed,ret⟩ := result
  simp only [StringEq.check,StringEq.boolean,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have known := ok.2 v (by cases v <;> simp)
  have bool : Returns c (.const (Derive.DecideList.boolName v) 0) [] (boolHead v) :=
    .of_gives (Soundness.run_ok (ctx := c.model) (σ := fun _ => .stuck) (fun _ _ _ => rfl)
      (by simp [Soundness.holds]) known ⟨0,fun _ _ => rfl⟩)
  refine .inl ⟨#[.bool v,.erased],?_,_,.of_gives ret,?_⟩
  · cases v <;> rfl
  · exact .cons (fun _ _ => rfl) (fun _ => .inl ⟨_,rfl,bool⟩)
      (.cons closed (fun _ => .inl rfl) .nil)

theorem NatCode.strEq (link : GeneralLink p id ``String.decEq 2)
    (ok : StringEq.check c n)
    (lhs : NatCode c p Γ x a .utf8) (rhs : NatCode c p Γ y b .utf8) :
    NatCode c p Γ (.call id #[x,y]) (.app (.app (.const n []) a) b) Integer.decision := by
  refine strictTwoAs link lhs rhs ?_
  intro t u _ ct cu v w store f hv hw hf
  rcases hv with ⟨x,eq,_,_,ret,hx⟩|⟨why,eq⟩
  · change v = .str x at eq
    subst v
    rcases hw with ⟨y,eq,_,_,other,hy⟩|⟨why,eq⟩
    · change w = .str y at eq
      subst w
      have raw : f.run #[.str x,.str y] =
          (if x == y then
            if 5 * x.utf8ByteSize < Spec.maxDataChecks then .dec true else .stuck ``String.decEq
           else .dec false) := ArrayEdit.linked hf rfl
      rw [raw]
      cases he : (x == y)
      · have result := StringEq.equality store ct cu ret other hx hy ok
          (by rintro rfl; simp at he)
        rw [he] at result
        exact StringEq.decision ok result
      · simp only [↓reduceIte]
        split
        · rename_i bound
          have result := StringEq.equality store ct cu ret other hx hy ok (fun _ => bound)
          rw [he] at result
          exact StringEq.decision ok result
        · exact .inr ⟨_,rfl⟩
    · change w = .stuck why at eq
      subst w
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement
