/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ArrayExtract
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-! Compile minima and maxima after checking which operand the ordering instance returns. -/

namespace Lean.Kernel.VM.Core.Extremum
open Lean Refinement Derive
open Soundness (Closed slots fill run_ok)

def checks (c : Refinement.Context) (p : Pattern) (high : Bool) :=
  [false,true].all fun b =>
    decide (Derive.run c.env c.limit (Slice.test b) p = some (.call (if b = high then 2 else 1) []))

def pick (high : Bool) : Binary
  | .nat x, .nat y => if decide (x ≤ y) = high then .nat y else .nat x
  | _, _ => .stuck (if high then ``Max.max else ``Min.min)

theorem sound {c : Refinement.Context} {a b : Spec.Term} {p : Pattern}
    {high : Bool} {v w : Value} {s : Store} (ok : checks c p high)
    (ca : Closed a) (cb : Closed b)
    (l : (NatRep c).holds (v,s) a) (r : (NatRep c).holds (w,s) b) :
    (NatRep c).holds (pick high v w,s) (fill (slots a a b a a) p) := by
  rcases l with ⟨x,eq,bx,hx⟩|⟨why,eq⟩
  case inr =>
    change v = .stuck why at eq
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat x at eq
  subst v
  rcases r with ⟨y,eq,bound,hy⟩|⟨why,eq⟩
  case inr =>
    change w = .stuck why at eq
    subst w
    exact .inr ⟨_,rfl⟩
  change w = .nat y at eq
  subst w
  let σ := slots a a b a a
  have cl : ∀ i, Closed (σ i) := ArrayOps.slots_default ca cb ca ca
  have he : Returns c (bin ``Nat.ble a b) [] (boolHead (decide (x ≤ y))) :=
    Returns.binary (op := fun u v => Spec.bool (u ≤ v)) rfl hx hy rfl
  have hc : Soundness.holds c.model σ (Slice.test (decide (x ≤ y))) := by
    intro w hw
    simp only [Slice.test,List.mem_singleton] at hw
    subst w
    exact ⟨_,he.gives.unapp.unapp,fun _ => rfl⟩
  have rule := of_decide_eq_true (List.all_eq_true.mp ok (decide (x ≤ y)) (by cases decide (x ≤ y) <;> simp))
  rw [pick]
  split <;> rename_i h
  · rw [ite_eq_left h] at rule
    exact .inl ⟨_,rfl,bound,.of_gives (run_ok cl hc rule hy.gives)⟩
  · rw [ite_eq_right h] at rule
    exact .inl ⟨_,rfl,bx,.of_gives (run_ok cl hc rule hx.gives)⟩

variable {env : Decls} {e : Expr}

def choose (next : Lower env) (n : Name) (a b : Expr) (p : Pattern)
    (site : ∀ ρ : Locals, ρ.read e = fill (slots (ρ.read a) (ρ.read a) (ρ.read b)
      (ρ.read a) (ρ.read a)) p) : Option (Emitter env e) := do
  let high := n == ``Max.max || n == ``Nat.max
  if ok : checks (context env) p high then
    return fun Γ ds => do
      let x ← next Γ a ds
      let y ← next Γ b x.decls
      if h : x.data? = some .nat ∧ y.data? = some .nat then
        return .strictPair (R := .nat) n (pick high) x y (x.data h.1) (y.data h.2)
          fun q ρ _ _ _ _ l r => by
            rw [site]
            exact sound (c := contextAt env q) ok (ρ.read_closed _) (ρ.read_closed _) l r
      else none
  else none

def select (next : Lower env) (e : Expr) : Option (Emitter env e) :=
  match e with
  | .app (.app (.const n []) a) b =>
    choose next n a b (.app (.app (.const n 0) (.hole 1)) (.hole 2)) fun _ => rfl
  | .app (.app (.app (.app (.const n [_]) (.const ``Nat [])) (.const i [])) a) b =>
    let f := Pattern.app (.app (.const n 1) (.const ``Nat 0)) (.const i 0)
    choose next n a b (.app (.app f (.hole 1)) (.hole 2)) fun _ => rfl
  | _ => none

end Lean.Kernel.VM.Core.Extremum
