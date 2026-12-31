/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Data.Int.DivMod.Lemmas
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.IntegerNeg
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.IntegerPower

/-! Correctness of the primitive integer instructions and natural-literal conversion. -/

namespace Lean.Kernel.VM.Refinement.Integer
open Lean

inductive Unary where
  | make (neg : Bool)
  | get (abs : Bool)
  | negative

def Unary.name : Unary → Name
  | .make neg => ctor neg
  | .get abs => unbox abs
  | .negative => ``Int.neg

def Unary.fn : Unary → Value → Value
  | .make neg => fun v => match v with
    | .nat x => op neg x
    | _ => .stuck `expectedNat
  | .get abs => fun v => match v with
    | .int x => read abs x
    | _ => .stuck `expectedInt
  | .negative => negate

def Unary.dom : Unary → ScalarType
  | .make _ => .nat
  | .get _ | .negative => .int

def Unary.cod : Unary → ScalarType
  | .make _ | .negative => .int
  | .get _ => .nat

def Unary.check (c : Context) : Unary → Bool
  | .make neg => checkCtor c neg
  | .get abs => checkRead c abs
  | .negative => checkNeg c false

theorem Unary.builtin (u : Unary) : builtin? u.name = some (.unary u.fn) := by
  cases u with
  | make neg => cases neg <;> rfl
  | get abs => cases abs <;> rfl
  | negative => rfl

theorem Unary.semantic {u : Unary} {c : Context} {t : Spec.Term} {v : Value} {s : Store}
    (ok : Unary.check c u) (limit : EnoughBytes c) (closed : Soundness.Closed t)
    (arg : (u.dom.rep c).holds (v,s) t) :
    (u.cod.rep c).holds (unaryResult u.fn v,s) (.app (.const u.name 0) t) := by
  cases u with
  | make neg => exact construct ok closed arg
  | get abs => exact project ok limit closed arg
  | negative => exact negation ok limit (Locals.empty.push _ closed) (.bvar 0) v arg

theorem Unary.direct {u : Unary} {c : Context} {s : Store} {v : Value} {t : Spec.Term}
    (ok : Unary.check c u) (limit : EnoughBytes c) (closed : Soundness.Closed t)
    (arg : (u.dom.rep c).holds (v,s) t) :
    (u.cod.rep c).holds (u.fn v,s) (.app (.const u.name 0) t) := by
  have result := semantic ok limit closed arg
  unfold unaryResult at result
  split at result
  · cases u <;> exact ScalarType.stuck _ _ _ _ _
  · exact result

theorem unary {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x : Code} {e : Expr} {u : Unary} (ok : Unary.check c u)
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (.unary u.fn))
    (arg : NatCode c p Γ x e u.dom) :
    NatCode c p Γ (.call i #[x]) (.app (.const u.name []) e) u.cod := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := u.dom) h (arg.ready limit bindings)) ?_
  exact fun v s h => Unary.semantic ok limit (ρ.read_closed e) h

def unary? : Name → Option Unary
  | ``Int.ofNat => some (.make false)
  | ``Int.negSucc => some (.make true)
  | ``Int.toNat => some (.get false)
  | ``Int.natAbs => some (.get true)
  | ``Int.neg => some .negative
  | _ => none

end Lean.Kernel.VM.Refinement.Integer

namespace Lean.Kernel.VM.Refinement.Integer.Arithmetic
open Lean

def Binary.eval (op : Binary) (i j : Int) : Value :=
  match op with
  | .add | .mul => Scalar.integer (op.fn i j)
  | _ => .int (op.fn i j)

def Binary.run (op : Binary) := Scalar.intBinary op.eval

theorem Binary.eval_eq (op : Binary) {i j : Int} (hi : Scalar.bounded i.natAbs)
    (hj : Scalar.bounded j.natAbs) : op.eval i j = Scalar.integer (op.fn i j) := by
  cases op with
  | add | mul => rfl
  | emod =>
    have fit : Scalar.bounded (i % j).natAbs := by
      by_cases zero : j = 0
      · simpa [zero] using hi
      have nn := Int.emod_nonneg i zero
      have lt := Int.emod_lt i zero
      exact bounded_of_le hj (by omega)
    exact (ite_eq_left fit).symm
  | ediv => exact (ite_eq_left (bounded_of_le hi (Int.natAbs_ediv_le_natAbs i j))).symm
  | tdiv => exact (ite_eq_left (bounded_of_le hi (Int.natAbs_tdiv_le_natAbs i j))).symm
  | tmod =>
    have fit : Scalar.bounded (i.tmod j).natAbs := by
      rw [Int.natAbs_tmod]
      exact bounded_of_le hi (Nat.mod_le ..)
    exact (ite_eq_left fit).symm

def lookup (key : Name) : Option {op : Binary // builtin? key = some op.run} :=
  match key with
  | ``Int.add => some ⟨.add,rfl⟩
  | ``Int.mul => some ⟨.mul,rfl⟩
  | ``Int.ediv => some ⟨.ediv,rfl⟩
  | ``Int.tdiv => some ⟨.tdiv,rfl⟩
  | ``Int.tmod => some ⟨.tmod,rfl⟩
  | ``Int.emod => some ⟨.emod,rfl⟩
  | _ => none

def apply (op : Binary) : Value → Value → Value
  | .int x, .int y => op.eval x y
  | _, _ => .stuck `expectedInt

theorem sound {c : Context} {op : Binary} {f : Expr} (checked : validate c op f)
    (ρ : Locals) {t u : Spec.Term} {v w : Value} {s : Store} (limit : EnoughBytes c)
    (ct : Soundness.Closed t) (cu : Soundness.Closed u)
    (hv : (IntRep c).holds (v,s) t) (hw : (IntRep c).holds (w,s) u) :
    (IntRep c).holds (apply op v w,s) (.app (.app (ρ.read f) t) u) := by
  rcases hv with ⟨i, e, bi, _, ca, hi, fi⟩ | ⟨r,e⟩
  · change v = .int i at e
    subst v
    rcases hw with ⟨j, e, bj, _, cb, hj, fj⟩ | ⟨r,e⟩
    · change w = .int j at e
      subst w
      change (ScalarType.int.rep c).holds (op.eval i j, s) _
      rw [op.eval_eq bi bj]
      by_cases good : Scalar.bounded (op.fn i j).natAbs
      · obtain ⟨q,cl,h,fq⟩ := validated ρ limit checked ct cu ca cb
          (Order.field_bound bi) (Order.field_bound bj) hi fi hj fj
        exact .inl ⟨op.fn i j,ite_eq_left good,good,q,cl,h,fq (Nat.le_of_lt (Order.field_bound good))⟩
      · exact .inr ⟨`scalarLimit,ite_eq_right good⟩
    · change w = .stuck r at e
      subst w
      exact ScalarType.int.stuck _ _ _ _
  · change v = .stuck r at e
    subst v
    exact ScalarType.int.stuck _ _ _ _

theorem binary {c : Context} {op : Binary} {n : Name} {f : Value → Value → Value}
    (checked : validate c op (.const n [])) (eq : op.run = .binary f) :
    Fusion.Binary c n f .int .int := by
  change Prim.binary (apply op) = Prim.binary f at eq
  cases Prim.binary.inj eq
  exact fun _ _ _ _ _ limit ct cu hv hw => sound checked Locals.empty limit ct cu hv hw

def add : Expr :=
  let ty := Expr.const ``Int []
  .app (.app (.app (.app (.const ``HAdd.hAdd [.zero,.zero,.zero]) ty) ty) ty)
    (.app (.app (.const ``instHAdd [.zero]) ty) (.const ``Int.instAdd []))

def subBody : Spec.Term :=
  .lam (.lam (.app (.app (Spec.term add) (.var 1))
    (Spec.read (negSource true (.bvar 0)) 2 (fun _ => .stuck))))

def subtract : Value → Value → Value
  | .int x, .int y => Scalar.integer (x-y)
  | _, _ => .stuck `expectedInt

-- Check that the overloaded operator in Int.sub resolves to Int.add.
-- The two primitives can then use the same arithmetic certificate.
abbrev resolves (c : Context) : Prop :=
  Order.view c [] (.app (.app (operator 0 add) (.hole 4)) (.hole 5)) = some (.binary ``Int.add)

theorem add_ok {c : Context} {t u : Spec.Term}
    (ok : resolves c) (ct : Soundness.Closed t) (cu : Soundness.Closed u) :
    Observes c (.app (.app (Spec.term add) t) u) (bin ``Int.add t u) := by
  intro v hv
  obtain ⟨k,hk⟩ := hv.unapp.unapp.eventually
  have closed := Soundness.slots_closed ct cu ct cu ct cu ct
  exact Order.view_ok closed (by simp [Soundness.holds]) ok ⟨k,fun m hm => hk (m+1) (by omega)⟩

theorem sub {c : Context} (check : validate c .add (.const ``Int.add [])) (alias : resolves c)
    (neg : checkNeg c true)
    (defn : Definition c.env ``Int.sub 0 subBody) :
    Fusion.Binary c ``Int.sub subtract .int .int := by
  intro s x y t u limit ct cu hv hw
  let ρ := Locals.empty.push u cu
  have inv := negation neg limit ρ (.bvar 0) y hw
  have sum := sound check ρ limit ct (ρ.read_closed (negSource true (.bvar 0))) hv inv
  have red := Reduces.pair (x := t) (y := u) (defn.reduces (c := c) rfl)
  apply (IntRep c).expand red
  have same : subtract x y = apply .add x (unaryResult negate y) := by
    cases x <;> try rfl
    cases y <;> rfl
  rw [same]
  simp only [Spec.term,add,negSource,Spec.read,Spec.subst,ite_true,BEq.rfl,ct u 0,
    show 0 < (2 : Nat) from by decide,show (0 == (1 : Nat)) = false from rfl, Bool.false_eq_true,ite_false]
  exact ScalarType.observes (ty := .int) sum
    (add_ok alias ct (ρ.read_closed (negSource true (.bvar 0))))

def addition (c : Context) : Option (PLift (validate c .add (.const ``Int.add []) = true)) :=
  if ok : validate c .add (.const ``Int.add []) then some ⟨ok⟩ else none

def subtraction (c : Context) (base := addition c) :
    Option (PLift (Fusion.Binary c ``Int.sub subtract .int .int)) := do
  let ⟨sum⟩ ← base
  let defn ← Definition.checkBody c.env ``Int.sub 0 subBody
  if ok : resolves c ∧ checkNeg c true then return ⟨sub sum ok.1 ok.2 defn.down⟩
  else none

theorem code {c : Context} {p : Program} {Γ : List Slot}
    {i : Nat} {x y : Code} {f a b : Expr} {op : Binary}
    (checked : validate c op f)
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op op.run)
    (lhs : NatCode c p Γ x a .int) (rhs : NatCode c p Γ y b .int) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app f a) b) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .int) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .int) h (rhs.ready limit bindings)) ?_
  intro v w s₁ s₂ hv hw
  unfold binaryResult
  split
  · exact ScalarType.int.stuck _ _ _ _
  · split
    · exact ScalarType.int.stuck _ _ _ _
    · exact sound checked ρ limit (ρ.read_closed a) (ρ.read_closed b)
        (ScalarType.restate (ty := .int) hv s₂) hw

end Lean.Kernel.VM.Refinement.Integer.Arithmetic

namespace Lean.Kernel.VM.Refinement.Integer
open Lean

theorem intLiteral {c : Context} (type index a : Expr)
    (proj : Definition c.env ``OfNat.ofNat 1 (.lam (.lam (.lam (.proj ``OfNat 0 (.var 0))))))
    (inst : Definition c.env ``instOfNat 0 (.lam (.app (.app (.app (.const ``OfNat.mk 1)
      (.const ``Int 0)) (.var 0)) (.app (.const ``Int.ofNat 0) (.var 0)))))
    (layout : Layout c.env ``OfNat.mk ``OfNat 1 2 1) (ρ : Locals) :
    Observes c (ρ.read (.app (.app (.app (.const ``OfNat.ofNat [.zero]) type) index)
      (.app (.const ``instOfNat []) a))) (ρ.read (.app (.const ``Int.ofNat []) a)) := by
  let t := ρ.read a
  let i := Spec.Term.app (.const ``instOfNat 0) t
  let v := Spec.Term.app (.const ``Int.ofNat 0) t
  let ty := Spec.Term.const ``Int 0
  have hp : Reduces c (.app (.app (.app (.const ``OfNat.ofNat 1) (ρ.read type)) (ρ.read index)) i)
      (.proj ``OfNat 0 i) :=
    ((((((proj.reduces rfl).app (ρ.read type)).trans Reduces.raw).app (ρ.read index)).trans
      Reduces.raw).app i).trans Reduces.raw
  obtain ⟨info, lookup, arity, ind, params, fields⟩ := layout
  have hi : Reduces c i (apps (.const ``OfNat.mk 1) ([ty,t] ++ [v])) :=
    ((inst.reduces rfl).app t).trans Reduces.raw
  have ctor := Returns.ctor (c := c) (params := [ty,t]) (fields := [v]) rfl lookup arity
    params.symm fields.symm
  exact (hp.trans (Reduces.proj (hi ctor) lookup ind (i := 0) (u := v) rfl)).observes

theorem orderBuiltin (strict : Bool) :
    builtin? (Order.name strict) = some (.binary (Integer.compare (Order.answer strict))) := by
  cases strict <;> rfl

end Lean.Kernel.VM.Refinement.Integer
