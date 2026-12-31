/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Refinement.FinFoldrRun
import all Lean.Kernel.VM.Refinement.FinFoldl

/-! Check the direction, index type and accumulator representation of a fold. -/

namespace Lean.Kernel.VM.Refinement
open Lean

theorem NatCode.indexFold {rev : Bool} {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn init : Code} {e f z target : Expr} {idx ty : ScalarType}
    (ok : ∀ (ρ : Locals), EnoughBytes c → ∀ n, Scalar.bounded n → Returns c (ρ.read e) [] (.nat n) →
      FinFoldr.Steps c idx (ρ.read f) rev 0 n (ρ.read z) (ρ.read target))
    (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 4)
    (op : p.decls[i]!.op = .body (.fold rev (.var 1) (.var 2) (.var 3)))
    (length : NatCode c p Γ x e .nat)
    (update : Callback c p Γ fn f (FinFoldr.inputs rev idx ty) ty)
    (initial : NatCode c p Γ init z ty) :
    NatCode c p Γ (.call i #[.erased,x,fn,init]) target ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  refine Realizes.evalBody bound op (by omega) ?_
  apply Arguments.erased (s := debit s) c valid .empty
  intro t prev strict
  apply Arguments.scalar (length.ready limit slots) prev strict
  intro v t after strict hv
  refine Arguments.cons (R := Remember p (CallbackRep c p (FinFoldr.inputs rev idx ty) ty))
    (term := ρ.read f) ?_ ?_
  · intro s' d eq
    exact update.sound limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact after)
  intro fn u hf
  apply Arguments.scalar (initial.ready limit slots) hf.2 (strict.push hf.1.1)
  intro acc w valid _ ha
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  exact FinFoldr.evalSteps (ok ρ limit) (ρ.read_closed z)
    (ScalarType.restate hv (countCall w i)) hf.1 (ScalarType.restate ha (countCall w i)) (by
      rw [countCall_constants, countCall_memo]; exact valid)

theorem NatCode.foldr {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn init : Code} {e a f z : Expr} {u : Level} {go : Derive.Pattern} {ty : ScalarType}
    (ok : FinFoldr.Rules c go) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 4)
    (op : p.decls[i]!.op = .body (.fold true (.var 1) (.var 2) (.var 3)))
    (length : NatCode c p Γ x e .nat)
    (update : Callback c p Γ fn f (FinFoldr.params ty) ty)
    (initial : NatCode c p Γ init z ty) :
    NatCode c p Γ (.call i #[.erased,x,fn,init])
      (.app (.app (.app (.app (.const ``Fin.foldr [u]) a) e) f) z) ty := by
  refine .indexFold (rev := true) (idx := ForallFin.finTy) ?_ bound arity op length update initial
  intro ρ limit n small value
  exact FinFoldr.sequence (h := .stuck) (b := true) ok limit (ρ.read_closed a)
    (ρ.read_closed e) (ρ.read_closed f) (ρ.read_closed z) (ρ.read_closed e)
    (by intro _ _; rfl) (fun _ => rfl) small value

theorem NatCode.foldl {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn init : Code} {e a f z : Expr} {u : Level} {go zero : Derive.Pattern} {ty : ScalarType}
    (ok : FinFoldl.Rules c go zero) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 4)
    (op : p.decls[i]!.op = .body (.fold false (.var 1) (.var 2) (.var 3)))
    (length : NatCode c p Γ x e .nat)
    (update : Callback c p Γ fn f (FinFoldr.inputs false ForallFin.finTy ty) ty)
    (initial : NatCode c p Γ init z ty) :
    NatCode c p Γ (.call i #[.erased,x,fn,init])
      (.app (.app (.app (.app (.const ``Fin.foldl [u]) a) e) f) z) ty := by
  refine .indexFold (rev := false) (idx := ForallFin.finTy) ?_ bound arity op length update initial
  intro ρ limit n small value
  refine FinFoldl.sequence (b := true) ok limit (ρ.read_closed a) (ρ.read_closed e)
    (ρ.read_closed f) (ρ.read_closed z) ?_ small value
  intro j _ u cu hu
  exact ⟨u,cu,by rw [Nat.zero_add]; exact hu,fun _ _ _ h => h⟩

end Lean.Kernel.VM.Refinement
