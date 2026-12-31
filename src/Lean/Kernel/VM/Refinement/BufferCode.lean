/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Literal byte arrays and the UTF-8 bytes of a string literal. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {ty lhs rhs : ScalarType}
  {Γ : List Slot} {a b : Expr} {x y : Code} {n : Name}

theorem NatCode.strictOne (link : GeneralLink p id n 1)
    (arg : NatCode c p Γ x a lhs)
    (result : ∀ ⦃t⦄, EnoughBytes c → Closed t → ∀ ⦃v s f⦄, (lhs.rep c).holds (v,s) t →
      builtin? n = some f → (ty.rep c).holds (f.run #[v],s) (.app (.const n 0) t)) :
    NatCode c p Γ (.call id #[x]) (.app (.const n []) a) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (arg.ready limit slots) valid .empty ?_
  intro v store valid strict hv
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  exact result limit (ρ.read_closed a) hv hf

theorem NatCode.strictTwoAs {fn : Name} (link : GeneralLink p id n 2)
    (left : NatCode c p Γ x a lhs) (right : NatCode c p Γ y b rhs)
    (result : ∀ ⦃t u⦄, EnoughBytes c → Closed t → Closed u → ∀ ⦃v w s f⦄,
      (lhs.rep c).holds (v,s) t → (rhs.rep c).holds (w,s) u → builtin? n = some f →
      (ty.rep c).holds (f.run #[v,w],s) (apps (.const fn 0) [t,u])) :
    NatCode c p Γ (.call id #[x,y]) (.app (.app (.const fn []) a) b) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (left.ready limit slots) valid .empty ?_
  intro v _ valid strict hv
  refine Arguments.scalar (right.ready limit slots) valid strict ?_
  intro w store valid strict hw
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  exact result limit (ρ.read_closed a) (ρ.read_closed b) (ScalarType.restate hv store) hw hf

theorem NatCode.strictTwo (link : GeneralLink p id n 2)
    (left : NatCode c p Γ x a lhs) (right : NatCode c p Γ y b rhs)
    (result : ∀ ⦃t u⦄, EnoughBytes c → Closed t → Closed u → ∀ ⦃v w s f⦄,
      (lhs.rep c).holds (v,s) t → (rhs.rep c).holds (w,s) u → builtin? n = some f →
      (ty.rep c).holds (f.run #[v,w],s) (apps (.const n 0) [t,u])) :
    NatCode c p Γ (.call id #[x,y]) (.app (.app (.const n []) a) b) ty :=
  strictTwoAs link left right result

theorem NatCode.str {v : String} (bound : v.toUTF8.size ≤ maxItems) :
    NatCode c p Γ (.lit (.strVal v)) (.lit (.strVal v)) .string := by
  apply NatCode.ofSucc
  intro env ρ _ _ d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  exact fun _ => ⟨.inl ⟨v,rfl,bound,⟨1,rfl⟩⟩,valid⟩

theorem NatCode.bytes {v : ByteArray} (bound : v.size ≤ maxItems) :
    NatCode c p Γ (.lit (.byteArrayVal v)) (.lit (.byteArrayVal v)) .bytes := by
  apply NatCode.ofSucc
  intro env ρ _ _ d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  exact fun _ => ⟨.inl ⟨v,rfl,bound,_,⟨1,rfl⟩,.literal⟩,valid⟩

namespace Bytes

def width : Unsigned.Width := ⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩
abbrev byte := width.ty
abbrev rep (c : Context) := byte.rep c

def checkString (c : Context) (name : Name) : Bool :=
  ArrayAccess.first c ``String.ofByteArray ``String &&
  decide (Derive.run c.env c.limit [] (.app (.const name 0) (.hole 4)) =
    some (.jump (.proj ``String 0 (.hole 4))))

theorem namedField {t : Spec.Term} {ind : Name} {v : Spec.Value}
    (eq : Derive.run c.env c.limit [] (.app (.const n 0) (.hole 4)) =
      some (.jump (.proj ind 0 (.hole 4))))
    (ct : Closed t) (h : Returns c (.proj ind 0 t) [] v) :
    Returns c (.app (.const n 0) t) [] v :=
  .of_gives (run_ok (ctx := c.model) (σ := fun _ => t) (fun _ => ct)
    (by simp [Soundness.holds]) eq h.gives)

theorem stringField {t : Spec.Term} {v : String} {head : Spec.Value}
    (ok : ArrayAccess.first c ``String.ofByteArray ``String) (ret : Returns c t [] head)
    (data : Encoding (rep c) v head) :
    ∃ out, Returns c (.proj ``String 0 t) [] out ∧ Buffer (rep c) v.toUTF8 out := by
  cases data with
  | literal =>
    obtain ⟨k,hk⟩ := ret.eventually
    exact ⟨_,⟨k+1,by simp [Spec.eval,Spec.step,hk k (Nat.le_refl k),Spec.project]⟩,.literal⟩
  | bytes _ _ src buf => exact ⟨_,ArrayAccess.project ok ret src,buf⟩

theorem stringView {t : Spec.Term} {v : String} {head : Spec.Value} (ok : checkString c n)
    (ct : Closed t) (ret : Returns c t [] head) (data : Encoding (rep c) v head) :
    ∃ out, Returns c (.app (.const n 0) t) [] out ∧ Buffer (rep c) v.toUTF8 out := by
  simp only [checkString,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,field,buf⟩ := stringField ok.1 ret data
  exact ⟨_,namedField ok.2 ct field,buf⟩

theorem string {t : Spec.Term} {v : String} {head : Spec.Value} (ok : checkString c n)
    (ct : Closed t) (ret : Returns c t [] head) (data : Encoding (rep c) v head)
    (bound : v.toUTF8.size ≤ maxItems) :
    (BytesRep (rep c)).holds (.bytes v.toUTF8,s) (.app (.const n 0) t) :=
  .inl ⟨_,rfl,bound,stringView ok ct ret data⟩

end Bytes

theorem NatCode.strField (fields : FieldRules p)
    (ok : ArrayAccess.first c ``String.ofByteArray ``String) (src : NatCode c p Γ x a .utf8) :
    NatCode c p Γ (.proj ``String 0 x) (.proj ``String 0 a) .bytes := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind (src.demand.sound limit slots d _ valid) ?_ ?_
  · intro v
    split
    · exact .pure _
    · split <;> exact .pure _
  intro v store hv _
  obtain ⟨h, prev⟩ := hv
  rcases h with ⟨text,eq,sz,_,ret,data⟩ | ⟨why,eq⟩
  · change v = .str text at eq
    subst v
    simp only [fields.string]
    exact ⟨.inl ⟨_,rfl,sz,Bytes.stringField ok ret data⟩,prev⟩
  · change v = .stuck why at eq
    subst v
    simp only [fields.stuck]
    exact ⟨ScalarType.bytes.stuck _ _ _ _,prev⟩

theorem NatCode.strProj (fields : FieldRules p)
    (ok : Bytes.checkString c n) (src : NatCode c p Γ x a .utf8) :
    NatCode c p Γ (.proj ``String 0 x) (.app (.const n []) a) .bytes := by
  simp only [Bytes.checkString,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact .expand (b := .proj ``String 0 a) (fun ρ _ => Bytes.namedField ok.2 (ρ.read_closed a))
    (.strField fields ok.1 src)

theorem NatCode.strBytes (link : GeneralLink p id n 1)
    (which : n = ``String.toUTF8 ∨ n = ``String.toByteArray)
    (ok : Bytes.checkString c n) (src : NatCode c p Γ x a .utf8) :
    NatCode c p Γ (.call id #[x]) (.app (.const n []) a) .bytes := by
  refine strictOne link src ?_
  intro t _ ct v store f hv hf
  rcases hv with ⟨text,eq,sz,_,ret,data⟩ | ⟨why,eq⟩
  · change v = .str text at eq
    subst v
    rw [show f.run #[.str text] = .bytes text.toUTF8 by
      rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl]
    exact Bytes.string ok ct ret data sz
  · change v = .stuck why at eq
    subst v
    rw [show f.run #[.stuck why] = .stuck n by
      rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl]
    exact .inr ⟨_,rfl⟩

end Lean.Kernel.VM.Refinement
