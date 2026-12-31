/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
Extract and append both push the current source element onto an accumulator.
Symbolic reduction exposes the same `List.concat` through direct and monadic calls.
-/

namespace Lean.Kernel.VM.Refinement.Slice
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def checkRead (c : Context) (idx : Pattern) : Pattern → Bool
  | .app (.app (.app (.app (.const ``Array.getInternal 1) (.hole 0)) (.hole 4)) j) h =>
    decide (j = idx) && h.bounded 0
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem 3) _) _) _) _)
      (.app (.const ``Array.instGetElemNatLtSize 1) (.hole 0))) (.hole 4)) j) h =>
    decide (j = idx) && h.bounded 0 && ArrayAccess.array c ``Array.instGetElemNatLtSize
  | _ => false

def checkPush (c : Context) (idx p : Pattern) : Bool :=
  match Derive.run c.env c.limit [] p with
  | some (.ctor ``Array.mk [.app (.app (.app (.const ``List.concat 1) (.hole 0))
      (.app (.app (.const ``Array.toList 1) (.hole 0)) (.hole 3))) y]) =>
    y.bounded 0 && checkRead c idx y
  | _ => false

variable {c : Context} {P : ValueRep c} {s : Store} {xs ys : Array Value}
  {σ : Nat → Spec.Term} {n : Nat} {p idx : Pattern}

theorem checkedRead (ok : checkRead c idx p) (access : ArrayGet.check c ``Array.getInternal)
    (stable : AtHead P) (cl : ∀ i, Closed (σ i)) (ci : Closed (fill σ idx))
    (base : (ArrayRep P).holds (.array xs,s) (σ 4))
    (index : Returns c (fill σ idx) [] (.nat n)) (bound : n < xs.size) :
    P.holds (xs[n],s) (fill σ p) := by
  unfold checkRead at ok
  split at ok <;> try contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl,bd⟩ := ok
    exact ArrayGet.getInternal access stable (cl 0) (cl 4) ci (fill_closed cl bd) base index bound
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,bd⟩,get⟩ := ok
    exact ArrayAccess.getElem get stable (cl 0) (cl 4) ci (fill_closed cl bd) base index bound

theorem checkedPush (ok : checkPush c idx p)
    (get : ArrayGet.check c ``Array.getInternal) (add : ArrayEdit.check c ``Array.push .push)
    (stable : AtHead P) (cl : ∀ i, Closed (σ i)) (ci : Closed (fill σ idx))
    (base : (ArrayRep P).holds (.array xs,s) (σ 4)) (acc : (ArrayRep P).holds (.array ys,s) (σ 3))
    (index : Returns c (fill σ idx) [] (.nat n)) (bound : n < xs.size) :
    (ArrayRep P).holds (.array (ys.push xs[n]),s) (fill σ p) := by
  unfold checkPush at ok
  split at ok <;> try contradiction
  rename_i y head
  rw [Bool.and_eq_true] at ok
  have item := checkedRead ok.2 get stable cl ci base index bound
  have closed := fill_closed cl ok.1
  refine ⟨_, .of_gives (run_ok cl (by simp [holds]) head ⟨0,fun _ _ => rfl⟩),
    _, _, rfl, rfl, ?_, ArrayEdit.pushField add (cl 0) (cl 3) closed acc item⟩
  apply fill_closed cl
  exact ok.1

end Lean.Kernel.VM.Refinement.Slice
