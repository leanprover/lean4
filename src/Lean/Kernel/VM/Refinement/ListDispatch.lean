/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Case dispatch on ordinary and packed lists. -/

namespace Lean.Kernel.VM.Refinement.BRec
open Lean

variable {c : Context} {p : Program} {ty : ScalarType} {t : Spec.Term}
  {arms : Array Code}

def dispatchCode (i : Nat) (arms : Array Code) :=
  Code.cases ``List (.var i) #[``List.nil, ``List.cons] arms

theorem dispatchList {env : Array Value} {i : Nat} {x : Value}
    (stuck : ∀ n e, p.fields? n (.stuck e) = none)
    (chunk : ∀ vs i tail n fs, (Value.chunk vs i tail).consView = .ctor n 1 fs →
      p.fields? ``List (.chunk vs i tail) = some (n,fs))
    (get : env[i]! = x)
    (major : x = .ctor ``List.nil 0 #[] ∨ (∃ v w, x.consView = .ctor ``List.cons 1 #[v,w]) ∨ ∃ e, x = .stuck e)
    (nil : x = .ctor ``List.nil 0 #[] → Ready c p env arms[0]! ty t)
    (cons : ∀ v w, x.consView = .ctor ``List.cons 1 #[v,w] →
      Ready c p ((env.push v).push w) arms[1]! ty t) :
    Ready c p env (dispatchCode i arms) ty t := by
  intro d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [exposeSlot_demand]
    apply Realizes.tick
    intro live
    cases d with
    | zero =>
      simp only [dispatchCode, demand_step, bind_eq, exhausted, stuck] at live
      exact False.elim (live rfl)
    | succ d =>
      simp only [dispatchCode, demand_step, pure_bind, get] at live ⊢
      rcases major with rfl | ⟨v,w,view⟩ | ⟨e,rfl⟩
      · simp only [pure_bind, show 0 < #[``List.nil,``List.cons].size by decide, ite_true] at live ⊢
        exact nil rfl (d+1) (debit s) valid live
      · have result := cons v w view (d+1) (debit s) valid
        cases x <;> try contradiction
        case ctor =>
          change Value.ctor _ _ _ = Value.ctor _ _ _ at view
          cases view
          simp only [pure_bind,show 1 < #[``List.nil,``List.cons].size by decide,ite_true] at live ⊢
          exact result live
        case chunk =>
          have lookup : #[``List.nil,``List.cons].idxOf? ``List.cons = some 1 := by
            simp [List.idxOf?_cons]
          simp only [pure_bind,chunk _ _ _ _ _ view,lookup] at live ⊢
          exact result live
      · simp only [pure_bind, stuck]
        exact ⟨ty.stuck _ _ _ _, valid⟩

end Lean.Kernel.VM.Refinement.BRec
