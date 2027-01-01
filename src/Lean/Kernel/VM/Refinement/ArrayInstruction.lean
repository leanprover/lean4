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
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.ListArray
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-! Discharge array calls from the registered opcode and the proofs for their live operands. -/

namespace Lean.Kernel.VM.Refinement
open Lean

namespace Update
open Derive
open Soundness (Closed slots fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def source (n : Name) : Pattern := .app (.app (ArrayOps.head n) (.hole 2)) (.hole 3)

def test (fits : Bool) : Case :=
  [⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) (.hole 2),ArrayDefault.size],
    if fits then ``Bool.true else ``Bool.false,[]⟩]

def check (c : Context) (name : Name) : Bool :=
  ArrayOps.check c.model .set && ArrayOps.toList c.model && ArrayEdit.checkSize c &&
  decide (Derive.run c.env c.limit (test true) (source name) =
    some (.ctor ``Array.mk [ArrayEdit.field .set])) &&
  decide (Derive.run c.env c.limit (test false) (source name) = some (.call 4 []))

theorem set {c : Context} {P : ValueRep c} {s : Store} {xs : Array Value}
    {a t b z : Spec.Term} {i : Nat} {n : Name} {x : Value}
    (ok : check c n) (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (index : Returns c b [] (.nat i)) (item : P.holds (x,s) z)
    (small : Spec.numBytes xs.size ≤ c.limit) (succ : Spec.numBytes (i+1) ≤ c.limit) :
    (ArrayRep P).holds (.array (xs.setIfInBounds i x),s) (apps (.const n 1) [a,t,b,z]) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨set,proj⟩,size⟩,yes⟩,no⟩ := ok
  let σ := slots a a b z t
  have cl : ∀ i, Closed (σ i) := ArrayOps.slots_default ca cb cz ct
  have condition : holds c.model σ (test (decide (i < xs.size))) := by
    have result := ArrayDefault.bounds (z := z) ca ct size base index small succ
    intro w hw
    simp only [test, List.mem_singleton] at hw
    subst w
    exact result _ (List.mem_singleton_self _)
  by_cases bound : i < xs.size
  · rw [decide_eq_true bound] at condition
    exact ⟨[fill σ (ArrayEdit.field .set)], .of_gives
      (run_ok cl condition yes ⟨0,fun _ _ => rfl⟩), _,_,rfl,rfl,
      fill_closed cl (p := ArrayEdit.field .set) rfl,
      ArrayEdit.setField set proj ca ct cb cz base index bound item⟩
  · rw [decide_eq_false bound] at condition
    rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt bound)]
    exact AtHead.array (fun _ hw => run_ok cl condition no hw) base

def write (n : Name) (v i x : Value) : Value :=
  match v,i with
  | .array xs, .nat i => .array (xs.setIfInBounds i x)
  | _, _ => .stuck n

theorem scalar {c : Context} {s : Store} {a t b z : Spec.Term} {n : Name}
    {v j x : Value} {ty : ScalarType}
    (name : Name) (ok : check c n) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (StoredArrayRep (ty.rep c)).holds (v,s) t)
    (index : (NatRep c).holds (j,s) b) (item : (ty.rep c).holds (x,s) z) :
    (StoredArrayRep (ty.rep c)).holds (write name v j x,s) (apps (.const n 1) [a,t,b,z]) := by
  rcases base with ⟨xs, eq, bound, array⟩ | ⟨why,eq⟩
  · change v = .array xs at eq
    subst v
    rcases index with ⟨i, eq, small, hi⟩ | ⟨why,eq⟩
    · change j = .nat i at eq
      subst j
      exact .inl ⟨xs.setIfInBounds i x,rfl,by simpa using bound,
        set ok ca ct cb cz array hi item (ArrayEdit.bytes limit bound) (ArrayDefault.succBytes limit small)⟩
    · change j = .stuck why at eq
      subst j
      exact .inr ⟨name,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨name,rfl⟩

end Update

theorem NatCode.update {c : Context} {p : Program} {id : Nat} {ty : ScalarType}
    {n : Name} {x y w : Code} {Γ : List Slot} {a t b z : Expr} {u : Level}
    (link : GeneralLink p id n 4)
    (which : n = ``Array.set! ∨ n = ``Array.setIfInBounds) (ok : Update.check c n)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat)
    (item : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,x,y,w])
      (.app (.app (.app (.app (.const n [u]) a) t) b) z) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (base.ready limit slots) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (index.ready limit slots) valid strict ?_
  intro j _ valid strict hj
  refine Arguments.scalar (item.ready limit slots) valid strict ?_
  intro r u valid strict hr
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  have impl : f.run #[.erased, v, j, r] = Update.write n v j r := by
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl
  change ((ScalarType.array ty).rep c).holds (f.run #[.erased, v, j, r], u) _
  rw [impl]
  exact Update.scalar n ok limit (ρ.read_closed a) (ρ.read_closed t)
    (ρ.read_closed b) (ρ.read_closed z)
    (ScalarType.restate (ty := .array ty) hv u)
    (ScalarType.restate (ty := .nat) hj u)
    (ScalarType.restate hr u)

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
