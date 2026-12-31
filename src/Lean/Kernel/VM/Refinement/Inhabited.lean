/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec

/-!
The default of an `Inhabited` instance is a data field. The validator
checks its code even when the instance is a cached constant.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

def ScalarType.inhabited (ty : ScalarType) : ScalarType :=
  .record ``Inhabited.mk 0 (.cons ty .nil)

theorem ScalarType.defaultField {c : Context} {s : Store} {ty : ScalarType} {inst : Spec.Term}
    {d : Value} (h : (ty.inhabited.rep c).holds (d,s) inst) (u : Store) :
    (∃ x t, d = .ctor ``Inhabited.mk 0 #[x] ∧ Returns c inst [] (.ctor ``Inhabited.mk [t]) ∧
      (ty.rep c).holds (x,u) t) ∨ ∃ reason, d = .stuck reason := by
  rcases h with ⟨vs,eq,ts,ret,fields⟩ | stuck
  · rcases vs with ⟨vs⟩
    change RecordFields c [ty.rep c] vs ts at fields
    cases fields with
    | cons cl head rest =>
      cases rest
      exact .inl ⟨_,_,eq,ret,head u⟩
  · exact .inr stuck

end Lean.Kernel.VM.Refinement
