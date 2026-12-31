/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps

/-! Certificates for array operations, including the `GetElem` projection. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {id : Nat} {ty : ScalarType}
  {Γ : List Slot} {x y w : Code} {a b t h z : Expr} {u : Level}

theorem NatCode.replicate (link : GeneralLink p id ``Array.replicate 3)
    (ok : ArrayEdit.check c ``Array.replicate .replicate)
    (count : NatCode c p Γ x b .nat) (item : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``Array.replicate [u]) a) b) z) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayEdit.evalReplicate link ok limit (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed z)
    (count.ready limit slots) (item.ready limit slots) valid

theorem NatCode.push (link : GeneralLink p id ``Array.push 3)
    (ok : ArrayEdit.check c ``Array.push .push)
    (base : NatCode c p Γ x t (.array ty)) (item : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``Array.push [u]) a) t) z) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayEdit.evalPush link ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (base.ready limit slots) (item.ready limit slots) valid

theorem NatCode.pop (link : GeneralLink p id ``Array.pop 2)
    (ok : ArrayEdit.check c ``Array.pop .pop) (base : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.call id #[.erased,x])
      (.app (.app (.const ``Array.pop [u]) a) t) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayEdit.evalPop link ok (ρ.read_closed a) (ρ.read_closed t) (base.ready limit slots) valid

theorem NatCode.size (link : GeneralLink p id ``Array.size 2)
    (ok : ArrayEdit.checkSize c) (base : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.call id #[.erased,x])
      (.app (.app (.const ``Array.size [u]) a) t) .nat := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayEdit.evalLength link ok limit (ρ.read_closed a) (ρ.read_closed t) (base.ready limit slots) valid

theorem NatCode.set (link : GeneralLink p id ``Array.set 5)
    (ok : ArrayEdit.check c ``Array.set .set) (base : NatCode c p Γ x t (.array ty))
    (index : NatCode c p Γ y b .nat) (item : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,x,y,w,.erased])
      (.app (.app (.app (.app (.app (.const ``Array.set [u]) a) t) b) z) h) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayEdit.evalSet link ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b)
    (ρ.read_closed z) (ρ.read_closed h) (base.ready limit slots) (index.ready limit slots)
    (item.ready limit slots) valid

def ReadLink (p : Program) (i : Nat) :=
  i < p.decls.size ∧ Implements p.decls[i]!.op (.read 4 1 ArrayGet.read)

theorem NatCode.get (link : ReadLink p id) (ok : ArrayGet.check c ``Array.getInternal)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call id #[.erased,x,y,.erased])
      (.app (.app (.app (.app (.const ``Array.getInternal [u]) a) t) b) h) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayGet.evalGet ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b) (ρ.read_closed h)
    valid link.1 link.2
    (fun _ prev => Realizes.demandOfEval (ty := .array ty) prev (base.sound limit slots))
    (fun _ prev => Realizes.demandOfEval (ty := .nat) prev (index.sound limit slots))

theorem NatCode.getElem {coll idx elem valid : Expr} {u₁ u₂ u₃ : Level}
    (link : ReadLink p id) (ok : ArrayAccess.array c ``Array.instGetElemNatLtSize)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call id #[.erased,x,y,.erased])
      (.app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.app (.const ``Array.instGetElemNatLtSize [u]) a)) t) b) h) ty := by
  have check := ok
  simp only [ArrayAccess.array, Bool.and_eq_true] at check
  refine .expand ?_ (NatCode.get (a := a) (h := h) (u := u) link check.1.2 base index)
  intro ρ
  exact (ArrayAccess.arrayDispatch (coll := ρ.read coll) (idx := ρ.read idx)
    (elem := ρ.read elem) (valid := ρ.read valid) (h := ρ.read h) ok
    (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed b)).observes

def generalLink (p : Program) (i : Nat) (n : Name) (arity : Nat) :
    Option (GeneralLink p i n arity) :=
  if bound : i < p.decls.size then
    match hop : p.decls[i]!.op with
    | .prim (.general len mask f) key valid =>
      if ok : key = n ∧ n ≠ .anonymous ∧ len = arity ∧ p.decls[i]!.arity = arity ∧
          arity ≠ 0 then
        some ⟨bound, ok.2.2.2.1, ok.2.2.2.2, mask, f, ok.2.1, by
          obtain ⟨rfl, _, rfl, _⟩ := ok
          exact ⟨valid, hop⟩⟩
      else none
    | _ => none
  else none

def readLink (p : Program) (i : Nat) : Option (PLift (ReadLink p i)) :=
  if bound : i < p.decls.size then
    match hop : p.decls[i]!.op with
    | .prim f ``Array.getInternal valid =>
      some ⟨⟨bound, by
        cases Option.some.inj (ArrayGet.builtin.symm.trans (valid (by simp)))
        exact ⟨_, valid, hop⟩⟩⟩
    | _ => none
  else none

end Lean.Kernel.VM.Refinement
