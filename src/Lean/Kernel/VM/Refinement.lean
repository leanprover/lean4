/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.SpecProofs
import all Lean.Kernel.VM.DeriveProofs

/-!
# Relating eager values to call-by-name evaluation

A slot contains a value in the VM. Its specification is the original closed
term. For example, after evaluating the right-hand side of a let, the body
uses the value in the slot and the specification substitutes the original
right-hand side. Every use of the slot can reuse the same proof.

`Reduces` is closed under application in function position. This is enough
for functions returned by other computations. We do not replace arguments
by equivalent terms. In particular, `Spec.eqRec` inspects argument syntax.
-/

namespace Lean.Kernel.VM.Refinement
open Soundness (Closed read_closed read_push push)

structure Context where
  env : Decls
  limit : Nat := 134217728
  program : Option Program := none

def Returns (c : Context) (t : Spec.Term) (args : List Spec.Term) (v : Spec.Value) : Prop :=
  ∃ fuel, Spec.eval c.env c.limit fuel t args = some v

variable {c : Context} {t u r : Spec.Term} {args : List Spec.Term} {v : Spec.Value}

theorem Returns.eventually (h : Returns c t args v) :
    ∃ k, ∀ n ≥ k, Spec.eval c.env c.limit n t args = some v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun _ hn => Spec.eval_mono _ _ hn _ _ hk⟩

theorem Returns.app {x : Spec.Term} (h : Returns c t (x :: args) v) :
    Returns c (.app t x) args v := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, hn⟩

theorem Returns.unapp {x : Spec.Term} (h : Returns c (.app t x) args v) :
    Returns c t (x :: args) v := by
  obtain ⟨_|n, hn⟩ := h
  · contradiction
  exact ⟨n, hn⟩

def apps (t : Spec.Term) (xs : List Spec.Term) := xs.foldl Spec.Term.app t

theorem Returns.apps_iff (xs : List Spec.Term) :
    Returns c (apps t xs) args v ↔ Returns c t (xs ++ args) v := by
  induction xs generalizing t with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    change Returns c (apps (.app t x) xs) args v ↔ Returns c t (x :: (xs ++ args)) v
    rw [ih]
    exact ⟨Returns.unapp, Returns.app⟩

def Reduces (c : Context) (t u : Spec.Term) : Prop :=
  ∀ ⦃args v⦄, Returns c u args v → Returns c t args v

theorem Reduces.refl : Reduces c t t := fun _ _ h => h

theorem Reduces.trans (h : Reduces c t u) (g : Reduces c u r) : Reduces c t r :=
  fun _ _ hv => h (g hv)

theorem Reduces.app (h : Reduces c t u) (x : Spec.Term) :
    Reduces c (.app t x) (.app u x) :=
  fun _ _ hv => (h hv.unapp).app

theorem Reduces.applyMany (h : Reduces c t u) (xs : List Spec.Term) :
    Reduces c (apps t xs) (apps u xs) :=
  fun _ _ hv => (Returns.apps_iff xs).mpr (h ((Returns.apps_iff xs).mp hv))

structure Locals where
  subst : Nat → Spec.Term
  closed : ∀ i, Closed (subst i)

def Locals.empty : Locals := ⟨fun _ => .stuck, fun _ _ _ => rfl⟩

def Locals.read (ρ : Locals) (e : Expr) := Spec.read e 0 ρ.subst

def Locals.push (ρ : Locals) (x : Spec.Term) (hx : Closed x) : Locals :=
  ⟨Soundness.push ρ.subst x, by intro i; cases i with
    | zero => exact hx
    | succ i => exact ρ.closed i⟩

theorem Locals.read_closed (ρ : Locals) (e : Expr) : Closed (ρ.read e) :=
  Soundness.read_closed _ _ ρ.closed

def Locals.bind (ρ : Locals) (e : Expr) := ρ.push (ρ.read e) (ρ.read_closed e)

variable {ρ : Locals} {a b d : Expr} {name : Name} {bi : BinderInfo} {nd : Bool}

theorem Reduces.beta {x : Spec.Term} (hx : Closed x) :
    Reduces c (.app (ρ.read (.lam name d b bi)) x) ((ρ.push x hx).read b) := by
  intro args v h
  obtain ⟨n, hn⟩ := h
  apply Returns.app
  refine ⟨n+1, ?_⟩
  simp only [Spec.eval, Locals.read, Spec.read, Spec.step, read_push b ρ.subst ρ.closed]
  exact hn

theorem Reduces.letE :
    Reduces c (ρ.read (.letE name d a b nd)) ((ρ.bind a).read b) := by
  intro args v h
  obtain ⟨n, hn⟩ := h
  refine ⟨n+1, ?_⟩
  simp only [Spec.eval, Locals.read, Spec.read, Spec.step, read_push b ρ.subst ρ.closed]
  exact hn

theorem Reduces.delta {n : Name} {k : Nat} {defn : DefinitionVal}
    (prim : Spec.primitive? c.env c.limit n k = none)
    (lookup : c.env.find? n = some (.defnInfo defn))
    (arity : defn.levelParams.length = k) (safe : defn.safety = .safe) :
    Reduces c (.const n k) (Spec.term defn.value) := by
  intro args v h
  obtain ⟨fuel, hf⟩ := h
  refine ⟨fuel+1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, prim, lookup, ConstantInfo.levelParams,
    ConstantInfo.toConstantVal, arity, safe, guard, hf]
  rfl

theorem Reduces.proj {n s : Name} {i : Nat} {fields : List Spec.Term} {info : ConstructorVal}
    (obj : Returns c t [] (.ctor n fields)) (lookup : c.env.find? n = some (.ctorInfo info))
    (ind : info.induct = s) (field : fields[i]? = some u) :
    Reduces c (.proj s i t) u := by
  intro args v h
  obtain ⟨k, hk⟩ := obj.eventually
  obtain ⟨l, hl⟩ := h.eventually
  refine ⟨max k l + 1, ?_⟩
  simp [Spec.eval, Spec.step, hk _ (Nat.le_max_left k l), Spec.project, lookup,
    ind, guard, field, hl _ (Nat.le_max_right k l)]

theorem Returns.ctor {n : Name} {k : Nat} {info : ConstructorVal}
    {params fields : List Spec.Term}
    (prim : Spec.primitive? c.env c.limit n k = none)
    (lookup : c.env.find? n = some (.ctorInfo info))
    (arity : info.levelParams.length = k) (hp : params.length = info.numParams)
    (hf : fields.length = info.numFields) :
    Returns c (apps (.const n k) (params ++ fields)) [] (.ctor n fields) := by
  apply (Returns.apps_iff _).mpr
  refine ⟨1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, prim, lookup, ConstantInfo.levelParams,
    ConstantInfo.toConstantVal, arity, guard, ← hp, hf]

theorem Reduces.recursor {n ctor : Name} {k : Nat} {r : RecursorVal} {ind : InductiveVal}
    {u : Level} {rule : RecursorRule} {xs fields : List Spec.Term}
    (prim : Spec.primitive? c.env c.limit n k = none)
    (lookup : c.env.find? n = some (.recInfo r)) (arity : r.levelParams.length = k)
    (major : xs[r.getMajorIdx]? = some t)
    (induct : c.env.find? r.getMajorInduct = some (.inductInfo ind))
    (sort : ind.type.getForallBody = .sort u) (can : Spec.canReduceRec r ind u)
    (obj : Returns c t [] v) (view : Spec.unpack ind v = some (ctor, fields))
    (find : r.rules.find? (·.ctor == ctor) = some rule) (len : rule.nfields = fields.length) :
    Reduces c (apps (.const n k) xs) (apps (Spec.term rule.rhs)
      (xs.take r.getFirstIndexIdx ++ fields ++ xs.drop (r.getMajorIdx + 1))) := by
  intro args value h
  have bound := (List.getElem?_eq_some_iff.mp major).choose
  have first : r.getFirstIndexIdx ≤ xs.length :=
    Nat.le_trans (Nat.le_add_right _ r.numIndices) (Nat.le_of_lt bound)
  obtain ⟨a, ha⟩ := obj.eventually
  obtain ⟨b, hb⟩ := ((Returns.apps_iff _).mp h).eventually
  apply (Returns.apps_iff _).mpr
  refine ⟨max a b + 1, ?_⟩
  specialize hb _ (Nat.le_max_right a b)
  simp only [List.append_assoc] at hb
  simp [Spec.eval, Spec.step, Spec.constant, prim, lookup, ConstantInfo.levelParams,
    ConstantInfo.toConstantVal, arity, guard, Spec.recursor, List.getElem?_append_left bound,
    major, induct, sort, can, ha _ (Nat.le_max_left a b), view, Spec.branch, find, len,
    List.take_append_of_le_length first, List.drop_append_of_le_length bound, hb]

/-- A representation may impose further conditions on the runtime state.
For example, we can take `α` to be a pair of a VM value and its final store. -/
structure Rep (c : Context) (α : Type) where
  holds : α → Spec.Term → Prop
  expand : ∀ ⦃t u x⦄, Reduces c t u → holds x u → holds x t

variable {α β γ : Type} {P : Rep c β} {Q : Rep c γ}

def Rep.head (c : Context) (accept : α → Spec.Value → Prop) : Rep c α where
  holds x t := ∃ v, Returns c t [] v ∧ accept x v
  expand _ _ _ red h := by
    obtain ⟨v, hv, ha⟩ := h
    exact ⟨v, red hv, ha⟩

def Rep.ctor (c : Context) (n : Name) (fields : α → List Spec.Term → Prop) : Rep c α where
  holds x t := ∃ fs, Returns c t [] (.ctor n fs) ∧ fields x fs
  expand _ _ _ red h := by
    obtain ⟨fs, hv, hf⟩ := h
    exact ⟨fs, red hv, hf⟩

def Rep.lazy (force : α → β → Prop) (P : Rep c β) : Rep c α where
  holds x t := ∀ ⦃y⦄, force x y → P.holds y t
  expand _ _ _ red h _ hy := P.expand red (h hy)

def Rep.arrow (apply : α → β → γ → Prop) (P : Rep c β) (Q : Rep c γ) : Rep c α where
  holds f t := ∀ ⦃x y u⦄, Closed u → P.holds x u → apply f x y → Q.holds y (.app t u)
  expand _ _ _ red h _ _ u hu hx he := Q.expand (red.app u) (h hu hx he)

theorem Rep.lambda {apply : α → β → γ → Prop} {f : α}
    (body : ∀ ⦃x y u⦄ (hu : Closed u), P.holds x u → apply f x y →
      Q.holds y ((ρ.push u hu).read b)) :
    (Rep.arrow apply P Q).holds f (ρ.read (.lam name d b bi)) :=
  fun _ _ _ hu hx he => Q.expand (Reduces.beta hu) (body hu hx he)

theorem Rep.app {apply : α → β → γ → Prop} {f : α} {x : β} {y : γ}
    (fn : (Rep.arrow apply P Q).holds f (ρ.read b))
    (arg : P.holds x (ρ.read a)) (call : apply f x y) :
    Q.holds y (ρ.read (.app b a)) :=
  fn (ρ.read_closed a) arg call

theorem Rep.letE {rhs : Expr} {v : β} {y : γ} (arg : P.holds v (ρ.read rhs))
    (body : P.holds v (ρ.read rhs) → Q.holds y ((ρ.bind rhs).read b)) :
    Q.holds y (ρ.read (.letE name d rhs b nd)) :=
  Q.expand Reduces.letE (body arg)

theorem Rep.proj {n s : Name} {i : Nat} {info : ConstructorVal} {x : α} {y : β}
    {fields : α → List Spec.Term → Prop}
    (obj : (Rep.ctor c n fields).holds x t) (lookup : c.env.find? n = some (.ctorInfo info))
    (ind : info.induct = s)
    (select : ∀ fs, fields x fs → ∃ u, fs[i]? = some u ∧ P.holds y u) :
    P.holds y (.proj s i t) := by
  obtain ⟨fs, hv, hf⟩ := obj
  obtain ⟨u, hi, hu⟩ := select fs hf
  exact P.expand (Reduces.proj hv lookup ind hi) hu

theorem Returns.evalBool {e : Expr}
    (closed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (h : Returns c (Spec.term e) [] v) :
    ∃ fuel, Spec.evalBool c.env e fuel c.limit = Spec.observe (some v) := by
  obtain ⟨fuel, hf⟩ := h
  exact ⟨fuel, by simp only [Spec.evalBool, closed, Bool.false_eq_true, ite_false, hf]⟩

end Lean.Kernel.VM.Refinement
