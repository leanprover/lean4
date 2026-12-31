/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
For a branch compiled to an unknown constant, the VM can only return a stuck
value. This includes calls with erased arguments whose body is such a constant.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

def Unavailable (p : Program) (code : Code) :=
  ∀ (c : Context) (ty : ScalarType) (env : Array Value) (t : Spec.Term) (d : Nat) (s : Store),
    Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s (eval p d env code) t

namespace Unavailable

variable {p : Program} {i : Nat}

theorem unknown (decl : ZeroArity p i) (op : p.decls[i]!.op = .unknown) :
    Unavailable p (.call i #[]) := by
  intro c ty env t d s valid
  refine Realizes.constant valid decl ?_ ty.independent
  intro k u prev
  rw [invoke.eq_def]
  cases k with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    intro _
    simp only [get_bind_eq, entry_eq p _ i decl.1, op]
    split <;> exact ⟨ty.stuck _ _ _ _,prev⟩

def erased : List Code → Bool
  | [] => true
  | .erased :: xs => erased xs
  | _ => false

theorem args {xs : List Code} {s : Store} {vs env : Array Value}
    {post : Array Value → Store → Prop} (c : Context) (ok : erased xs)
    (valid : Produced p s.constants s.memo) (strict : Strict vs)
    (next : ∀ values u, values.size = vs.size + xs.length → Produced p u.constants u.memo →
      post values u) : Arguments p env post s vs xs := by
  induction xs generalizing s vs with
  | nil => exact .nil (next _ _ rfl valid)
  | cons x xs ih =>
    cases x <;> try contradiction
    apply Arguments.erased c valid strict
    intro w prev strict
    refine ih ok prev strict ?_
    intro values u h valid
    exact next values u (by simp at h ⊢;omega) valid

theorem forward {xs : Array Code} {body : Code} (bound : i < p.decls.size)
    (op : p.decls[i]!.op = .body body) (ne : p.decls[i]!.arity ≠ 0)
    (size : xs.size = p.decls[i]!.arity) (empty : erased xs.toList) (call : Unavailable p body) :
    Unavailable p (.call i xs) := by
  intro c ty env t d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.evalBody bound op ne
    apply args (s := debit s) c empty valid .empty
    intro values u len prev
    refine ⟨by simpa [size] using len,fun k => call c ty _ t k _ ?_⟩
    rwa [countCall_constants, countCall_memo]

def check (p : Program) : Nat → (x : Code) → Option (PLift (Unavailable p x))
  | _, .call i #[] => do
    if ok : i < p.decls.size ∧ p.decls[i]!.arity = 0 then
      match op : p.decls[i]!.op with
      | .unknown => some ⟨unknown ok op⟩
      | _ => none
    else none
  | k+1, .call i args => do
    if ok : i < p.decls.size ∧ p.decls[i]!.arity ≠ 0 ∧ args.size = p.decls[i]!.arity ∧
        erased args.toList then
      match op : p.decls[i]!.op with
      | .body code =>
        let h ← check p k code
        return ⟨forward ok.1 op ok.2.1 ok.2.2.1 ok.2.2.2 h.down⟩
      | _ => none
    else none
  | _, _ => none

end Unavailable

-- A case split with an unavailable branch and no other branches cannot return data.
variable {c : Context} {p : Program} {Γ : List Slot} {ty : ScalarType}
  {x arm : Code} {e y : Expr}

theorem NatCode.impossible {ind ctor : Name} {input : ScalarType}
    (major : NatCode c p Γ x y input) (dead : Unavailable p arm) :
    NatCode c p Γ (.cases ind x #[ctor] #[arm]) e ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind (major.demand.sound limit slots d (debit s) valid) ?_ ?_
  · intro v
    repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
  intro v u h
  have blocked (reason : Name) : (Remember p (ty.rep c)).holds (stuck v reason,u) (ρ.read e) := by
    cases v <;> exact ⟨ty.stuck _ _ _ _,h.2⟩
  repeat' first
    | exact fun _ => blocked _
    | exact fun _ => ⟨ty.stuck _ _ _ _,h.2⟩
    | exact dead c ty _ _ d _ h.2
    | dsimp only
    | split
  all_goals
    simp_all [show #[ctor].size = 1 from rfl,Nat.lt_one_iff]
    first
      | exact dead c ty _ _ d _ h.2
      | rename_i name tag fs bound _
        have same : tag = 0 := by change tag < 1 at bound; omega
        subst tag
        exact dead c ty _ _ d _ h.2

end Lean.Kernel.VM.Refinement
