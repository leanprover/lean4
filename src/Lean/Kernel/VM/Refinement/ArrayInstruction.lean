/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.ArrayUpdate
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.ListArray
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.ArrayUpdateCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps

/-! Discharge array calls from the registered opcode and the proofs for their live operands. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {Γ : List Slot} {i : Nat} {n : Name} {op : Prim}

/-- The declaration name determines the registered implementation. -/
theorem BuiltinAt.builtin (link : BuiltinAt p i n op) (name : n ≠ .anonymous) :
    builtin? n = some op := by
  obtain ⟨cert,_⟩ := link.entry
  exact cert.valid name

def BuiltinAt.generalForm (n : Name) (k : Nat) : Prop :=
  match builtin? n with
  | some (.general arity ..) => arity = k
  | _ => False

def BuiltinAt.general {k : Nat} (link : BuiltinAt p i n op) (name : n ≠ .anonymous)
    (pos : k ≠ 0) (form : generalForm n k) : GeneralLink p i n k := by
  unfold generalForm at form
  rw [link.builtin name] at form
  cases op with
  | general arity mask fn =>
    change arity = k at form
    subst arity
    exact ⟨link.bound,link.arity,pos,mask,fn,name,link.entry⟩
  | _ => exact False.elim form

theorem BuiltinAt.read {k offset : Nat} {fn : Value → Value → Value}
    (link : BuiltinAt p i n op) (name : n ≠ .anonymous)
    (lookup : builtin? n = some (.read k offset fn)) :
    i < p.decls.size ∧ Implements p.decls[i]!.op (.read k offset fn) := by
  cases Option.some.inj ((link.builtin name).symm.trans lookup)
  exact ⟨link.bound,n,link.entry⟩

/-- Only the runtime inputs are premises. Type arguments and bounds proofs
remain in the expression and their slots must be erased in the instruction. -/
inductive ArrayInstruction (c : Context) (child : Code → Expr → ScalarType → Prop) :
    Name → Array Code → Expr → ScalarType → Prop where
  | read {u a t b h x y ty} (ok : ArrayGet.check c ``Array.getInternal)
      (base : child x t (.array ty)) (index : child y b .nat) :
      ArrayInstruction c child ``Array.getInternal #[.erased,x,y,.erased]
        (mkApp4 (.const ``Array.getInternal [u]) a t b h) ty
  | elem {u₁ u₂ u₃ coll idx elem valid u a t b h x y ty}
      (ok : ArrayAccess.array c ``Array.instGetElemNatLtSize)
      (base : child x t (.array ty)) (index : child y b .nat) :
      ArrayInstruction c child ``Array.getInternal #[.erased,x,y,.erased]
        (mkApp8 (.const ``GetElem.getElem [u₁,u₂,u₃]) coll idx elem valid
          (.app (.const ``Array.instGetElemNatLtSize [u]) a) t b h) ty
  | getD {u a t b z x y w ty} (ok : ArrayDefault.check c ``Array.getD)
      (base : child x t (.array ty)) (index : child y b .nat) (other : child w z ty) :
      ArrayInstruction c child ``Array.getD #[.erased,x,y,w]
        (mkApp4 (.const ``Array.getD [u]) a t b z) ty
  | getBang {u a t b z x y w ty} (ok : ArrayDefault.checkBang c ``Array.get!Internal)
      (inst : child w z (ScalarType.inhabited ty)) (base : child x t (.array ty)) (index : child y b .nat) :
      ArrayInstruction c child ``Array.get!Internal #[.erased,w,x,y]
        (mkApp4 (.const ``Array.get!Internal [u]) a z t b) ty
  | elemBang {u₁ u₂ u₃ coll idx elem valid u a t b z x y w ty}
      (ok : ArrayDefault.checkBang c ``Array.get!Internal)
      (dispatch : ArrayAccess.bang c ``Array.instGetElem?NatLtSize)
      (inst : child w z (ScalarType.inhabited ty)) (base : child x t (.array ty)) (index : child y b .nat) :
      ArrayInstruction c child ``Array.get!Internal #[.erased,w,x,y]
        (mkApp8 (.const ``GetElem?.getElem! [u₁,u₂,u₃]) coll idx elem valid
          (.app (.const ``Array.instGetElem?NatLtSize [u]) a) z t b) ty
  | set {u a t b z h x y w ty} (ok : ArrayEdit.check c ``Array.set .set)
      (base : child x t (.array ty)) (index : child y b .nat) (item : child w z ty) :
      ArrayInstruction c child ``Array.set #[.erased,x,y,w,.erased]
        (mkApp5 (.const ``Array.set [u]) a t b z h) (.array ty)
  | update {u n a t b z x y w ty} (which : n = ``Array.set! ∨ n = ``Array.setIfInBounds)
      (ok : Update.check c n) (base : child x t (.array ty)) (index : child y b .nat)
      (item : child w z ty) :
      ArrayInstruction c child n #[.erased,x,y,w] (mkApp4 (.const n [u]) a t b z) (.array ty)
  | replicate {u a b z x y ty} (ok : ArrayEdit.check c ``Array.replicate .replicate)
      (count : child x b .nat) (item : child y z ty) :
      ArrayInstruction c child ``Array.replicate #[.erased,x,y]
        (mkApp3 (.const ``Array.replicate [u]) a b z) (.array ty)
  | push {u a t z x y ty} (ok : ArrayEdit.check c ``Array.push .push)
      (base : child x t (.array ty)) (item : child y z ty) :
      ArrayInstruction c child ``Array.push #[.erased,x,y]
        (mkApp3 (.const ``Array.push [u]) a t z) (.array ty)
  | pop {u a t x ty} (ok : ArrayEdit.check c ``Array.pop .pop) (base : child x t (.array ty)) :
      ArrayInstruction c child ``Array.pop #[.erased,x] (mkApp2 (.const ``Array.pop [u]) a t) (.array ty)
  | size {u a t x ty} (ok : ArrayEdit.checkSize c) (base : child x t (.array ty)) :
      ArrayInstruction c child ``Array.size #[.erased,x] (mkApp2 (.const ``Array.size [u]) a t) .nat
  | toList {u a t x ty} (ok : ArrayOps.toList c.model) (base : child x t (.array ty)) :
      ArrayInstruction c child ``Array.toList #[.erased,x] (mkApp2 (.const ``Array.toList [u]) a t) (.list ty)
  | toArray {u n a t x ty} (which : n = ``Array.mk ∨ n = ``List.toArray)
      (ok : Packed.checkArray c n) (base : child x t (.chunk ty)) :
      ArrayInstruction c child n #[.erased,x] (mkApp2 (.const n [u]) a t) (.array ty)

theorem ArrayInstruction.sound {program : Option Program} {child : Code → Expr → ScalarType → Prop} {args e ty}
    (link : BuiltinAt p i n op) (step : ArrayInstruction c child n args e ty)
    (ih : ∀ {x e ty}, child x e ty → NatCode {c with program} p Γ x e ty) :
    NatCode {c with program} p Γ (.call i args) e ty := by
  cases step with
  | read ok base idx => exact .get (link.read (by simp) ArrayGet.builtin) ok (ih base) (ih idx)
  | elem ok base idx => exact .getElem (link.read (by simp) ArrayGet.builtin) ok (ih base) (ih idx)
  | elemBang ok dispatch inst base idx =>
    exact .getElemBang (link.general (by simp) (by decide) rfl) ok dispatch (ih base) (ih idx) (ih inst)
  | getD ok base idx other =>
    exact .getD (link.general (by simp) (by decide) rfl) ok (ih base) (ih idx) (ih other)
  | getBang ok inst base idx =>
    exact .getBang (link.general (by simp) (by decide) rfl) ok (ih base) (ih idx) (ih inst)
  | set ok base idx item =>
    exact .set (link.general (by simp) (by decide) rfl) ok (ih base) (ih idx) (ih item)
  | update which ok base idx item =>
    rcases which with rfl | rfl <;>
      exact .update (link.general (by simp) (by decide) rfl) (by simp) ok (ih base) (ih idx) (ih item)
  | replicate ok count item =>
    exact .replicate (link.general (by simp) (by decide) rfl) ok (ih count) (ih item)
  | push ok base item => exact .push (link.general (by simp) (by decide) rfl) ok (ih base) (ih item)
  | pop ok base => exact .pop (link.general (by simp) (by decide) rfl) ok (ih base)
  | size ok base => exact .size (link.general (by simp) (by decide) rfl) ok (ih base)
  | toList ok base => exact .toList (link.general (by simp) (by decide) rfl) ok (ih base)
  | toArray which ok base =>
    rcases which with rfl | rfl <;>
      exact .toArray (link.general (by simp) (by decide) rfl) (by simp) ok (ih base)

end Lean.Kernel.VM.Refinement
