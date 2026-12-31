/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! A decision value carries a Boolean result and an erased proof field. -/

namespace Lean.Kernel.VM.Refinement.ForallFin
open Soundness (Closed)

def Decides (c : Context) (t : Spec.Term) (b : Bool) :=
  ∃ x pf, Closed x ∧ Closed pf ∧ Returns c t [] (.ctor ``Decidable.intro [x,pf]) ∧
    Returns c x [] (boolHead b)

variable {c : Context} {s : Store} {v : Value} {t : Spec.Term}

theorem Decides.rep {b : Bool} (res : Decides c t b) (s : Store) :
    (Integer.decision.rep c).holds (.dec b,s) t := by
  obtain ⟨_,_,cx,ch,obj,bit⟩ := res
  exact .inl ⟨#[.bool b,.erased],by cases b <;> rfl,_,obj,
    .cons cx (fun _ => .inl ⟨_,rfl,bit⟩) (.cons ch (fun _ => .inl rfl) .nil)⟩

theorem read (res : (Integer.decision.rep c).holds (v,s) t) :
    (∃ e, v = .stuck e) ∨ ∃ x h, v = .ctor ``Decidable.intro 0 #[x,h] ∧
      ((∃ e, x = .stuck e) ∨ ∃ b, x = .bool b ∧ Decides c t b) := by
  rcases res with ⟨⟨vs⟩,eq,us,obj,fields⟩ | bad
  · change RecordFields c [_ , _] vs us at fields
    cases fields with
    | cons cx x rest =>
      cases rest with
      | cons ch _ tail =>
        cases tail
        right
        refine ⟨_,_,eq,?_⟩
        rcases x s with ⟨b,e,h⟩ | bad
        · exact .inr ⟨b,e,_,_,cx,ch,obj,h⟩
        · exact .inl bad
  · exact .inl bad

end Lean.Kernel.VM.Refinement.ForallFin
