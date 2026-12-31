/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
Derive the reductions of `OfNat.ofNat` and `Decidable.decide` from the
declarations in the environment. The two ignored fields of `Decidable.intro`
are the proposition and a proof. Neither is used by the projection.
-/

namespace Lean.Kernel.VM.Refinement

def Definition (env : Decls) (n : Name) (k : Nat) (body : Spec.Term) :=
  ∃ d, env.find? n = some (.defnInfo d) ∧ d.levelParams.length = k ∧
    d.safety = .safe ∧ Spec.term d.value = body

def Layout (env : Decls) (n s : Name) (k params fields : Nat) :=
  ∃ info, env.find? n = some (.ctorInfo info) ∧ info.levelParams.length = k ∧
    info.induct = s ∧ info.numParams = params ∧ info.numFields = fields

structure Numerals (env : Decls) : Prop where
  proj : Definition env ``OfNat.ofNat 1 (.lam (.lam (.lam (.proj ``OfNat 0 (.var 0)))))
  inst : Definition env ``instOfNatNat 0 (.lam (.app (.app (.app (.const ``OfNat.mk 1)
    (.const ``Nat 0)) (.var 0)) (.var 0)))
  ctor : Layout env ``OfNat.mk ``OfNat 1 2 1

def numExpr (n : Nat) := Expr.app (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat []))
  (.lit (.natVal n))) (.app (.const ``instOfNatNat []) (.lit (.natVal n)))

structure Decisions (env : Decls) : Prop where
  proj : Definition env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  aliasEq : Definition env ``instDecidableEqNat 0 (.const ``Nat.decEq 0)
  eq : ∃ prop proof, Definition env ``Nat.decEq 0 (.lam (.lam (.app (.app (.app
    (.const ``Decidable.intro 0) prop) (bin ``Nat.beq (.var 1) (.var 0))) proof)))
  le : ∃ prop proof, Definition env ``Nat.decLe 0 (.lam (.lam (.app (.app (.app
    (.const ``Decidable.intro 0) prop) (bin ``Nat.ble (.var 1) (.var 0))) proof)))
  lt : Definition env ``Nat.decLt 0 (.lam (.lam
    (bin ``Nat.decLe (.app (.const ``Nat.succ 0) (.var 1)) (.var 0))))
  ctor : Layout env ``Decidable.intro ``Decidable 0 1 2

inductive Decision : Expr → Name → Expr → Expr → Prop where
  | eq {x y} : Decision (.app (.app (.const ``Nat.decEq []) x) y) ``Nat.beq x y
  | aliasEq {x y} : Decision (.app (.app (.const ``instDecidableEqNat []) x) y) ``Nat.beq x y
  | le {x y} : Decision (.app (.app (.const ``Nat.decLe []) x) y) ``Nat.ble x y
  | lt {x y} : Decision (.app (.app (.const ``Nat.decLt []) x) y) ``Nat.ble
      (.app (.const ``Nat.succ []) x) y

variable {c : Context} {n m : Name} {k : Nat} {b x y : Spec.Term}

theorem Definition.reduces (h : Definition c.env n k b)
    (prim : Spec.primitive? c.env c.limit n k = none) : Reduces c (.const n k) b := by
  obtain ⟨d, lookup, arity, safe, rfl⟩ := h
  exact Reduces.delta prim lookup arity safe

theorem Reduces.raw : Reduces c (.app (.lam b) x) (Spec.subst b x) := by
  intro args v h
  obtain ⟨d, hd⟩ := h
  exact Returns.app ⟨d+1, hd⟩

theorem Reduces.pair (h : Reduces c (.const n 0) (.lam (.lam b))) :
    Reduces c (bin n x y) (Spec.subst (Spec.subst b x 1) y) :=
  (((h.app x).trans Reduces.raw).app y).trans Reduces.raw

theorem Numerals.readOf (std : Numerals c.env) (ρ : Locals) (n : Nat) (type : Expr) :
    Reduces c (ρ.read (.app (.app (.app (.const ``OfNat.ofNat [.zero]) type) (.lit (.natVal n)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal n))))) (.lit (.natVal n)) := by
  let t := Spec.Term.lit (.natVal n)
  let a := Spec.Term.const ``Nat 0
  let i := Spec.Term.app (.const ``instOfNatNat 0) t
  have proj : Reduces c (.app (.app (.app (.const ``OfNat.ofNat 1) (ρ.read type)) t) i)
      (.proj ``OfNat 0 i) :=
    ((((((std.proj.reduces rfl).app (ρ.read type)).trans Reduces.raw).app t).trans Reduces.raw).app i).trans
      Reduces.raw
  obtain ⟨info, lookup, arity, ind, hp, hf⟩ := std.ctor
  have inst : Reduces c i (apps (.const ``OfNat.mk 1) ([a,t] ++ [t])) :=
    ((std.inst.reduces rfl).app t).trans Reduces.raw
  have ctor := Returns.ctor (c := c) (params := [a,t]) (fields := [t]) rfl lookup arity
    hp.symm hf.symm
  exact proj.trans (Reduces.proj (inst ctor) lookup ind rfl)

theorem Numerals.read (std : Numerals c.env) (ρ : Locals) (n : Nat) :
    Reduces c (ρ.read (numExpr n)) (.lit (.natVal n)) :=
  std.readOf ρ n (.const ``Nat [])

theorem Decisions.project (std : Decisions c.env)
    (h : ∃ prop proof, Definition c.env n 0 (.lam (.lam (.app (.app (.app
      (.const ``Decidable.intro 0) prop) (bin m (.var 1) (.var 0))) proof))))
    (prim : Spec.primitive? c.env c.limit n 0 = none)
    (closed : Soundness.Closed x) :
    ∃ pf, Returns c (bin n x y) [] (.ctor ``Decidable.intro [bin m x y, pf]) := by
  obtain ⟨prop, proof, defn⟩ := h
  have unfold := Reduces.pair (x := x) (y := y) (defn.reduces prim)
  simp only [bin, Spec.subst, BEq.rfl, ite_true, show (0 == (1 : Nat)) = false from rfl,
    Bool.false_eq_true, ite_false, closed y 0] at unfold
  obtain ⟨info, lookup, arity, _, hp, hf⟩ := std.ctor
  exact ⟨_, unfold (Returns.ctor (params := [_]) (fields := [_,_]) rfl lookup arity hp.symm hf.symm)⟩

theorem Decision.view {inst a b : Expr} (dec : Decision inst n a b) (std : Decisions c.env)
    (ρ : Locals) :
    ∃ pf, Returns c (ρ.read inst) [] (.ctor ``Decidable.intro [bin n (ρ.read a) (ρ.read b), pf]) := by
  cases dec with
  | eq => exact std.project std.eq rfl (ρ.read_closed _)
  | aliasEq =>
    obtain ⟨pf, h⟩ := std.project (y := ρ.read b) std.eq rfl (ρ.read_closed a)
    exact ⟨pf, (((std.aliasEq.reduces rfl).app (ρ.read a)).app (ρ.read b)) h⟩
  | le => exact std.project std.le rfl (ρ.read_closed _)
  | @lt a b =>
    have red := Reduces.pair (x := ρ.read a) (y := ρ.read b) (std.lt.reduces rfl)
    simp only [bin, Spec.subst, BEq.rfl, ite_true, show (0 == (1 : Nat)) = false from rfl,
      Bool.false_eq_true, ite_false, ρ.read_closed a (ρ.read b) 0] at red
    obtain ⟨pf, h⟩ := std.project (y := ρ.read b) std.le rfl
      (ρ.read_closed (.app (.const ``Nat.succ []) a))
    exact ⟨pf, red h⟩

theorem Decision.read {inst a b : Expr} (dec : Decision inst n a b) (std : Decisions c.env)
    (ρ : Locals) (prop : Expr) :
    Reduces c (ρ.read (.app (.app (.const ``Decidable.decide []) prop) inst))
      (bin n (ρ.read a) (ρ.read b)) := by
  have proj : Reduces c (bin ``Decidable.decide (ρ.read prop) (ρ.read inst))
      (.proj ``Decidable 0 (ρ.read inst)) := Reduces.pair (std.proj.reduces rfl)
  obtain ⟨pf, view⟩ := dec.view std ρ
  obtain ⟨info, lookup, _, ind, _⟩ := std.ctor
  exact proj.trans (Reduces.proj view lookup ind rfl)

end Lean.Kernel.VM.Refinement
