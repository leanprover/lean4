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
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
A saturated call binds the evaluated arguments to the slots of the body.
The specification substitutes the original arguments, including those
erased by the compiler. A slot used as data relates a value to its source term.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

inductive Bindings (c : Context) (p : Program) (Γ : List Slot) :
    List Slot → Expr → List Code → List Expr → List Slot → Expr → Prop where
  | nil {Δ t} : Bindings c p Γ Δ t [] [] Δ t
  | cons {Δ Δ' t b body n a bi x e xs es slot} (head : Parameter c p Γ x e slot)
      (specialized : ∀ ρ σ : Locals,
        (σ.push (ρ.read e) (ρ.read_closed e)).read body = (σ.push (ρ.read e) (ρ.read_closed e)).read b)
      (rest : Bindings c p Γ (slot :: Δ) body xs es Δ' t) :
      Bindings c p Γ Δ (.lam n a b bi) (x::xs) (e::es) Δ' t

variable {c : Context} {p : Program} {Γ Δ Δ' : List Slot} {ρ σ : Locals}
  {env xs : Array Value} {s : Store} {fn t e : Expr} {args : Array Code} {es : List Expr}

theorem Bindings.arguments {inputs : List Code} {post : Array Value → Store → Prop}
    (bindings : Bindings c p Γ Δ fn inputs es Δ' t)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (frame : Slots c p Δ xs σ)
    (valid : Produced p s.constants s.memo)
    (next : ∀ (σ' : Locals) (vs : Array Value) (u : Store), Produced p u.constants u.memo →
      vs.size = xs.size + inputs.length → Slots c p Δ' vs σ' →
      Reduces c (apps (σ.read fn) (es.map ρ.read)) (σ'.read t) → post vs u) :
    Arguments p env post s xs inputs := by
  induction bindings generalizing xs s σ with
  | nil => exact .nil (next σ xs s valid rfl frame .refl)
  | @cons _ _ _ _ _ _ _ _ x e _ _ slot head specialized _ ih =>
    refine Arguments.cons (R := Remember p (slot.rep c p)) (term := ρ.read e) ?_ ?_
    · intro s' d eq
      apply head.sound limit slots
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rwa [eq]
    intro v u hv
    have cl := ρ.read_closed e
    apply ih (frame.pushParameter cl head.plain hv.1) hv.2
    intro σ' vs w ok len fields red
    rw [specialized ρ σ] at red
    refine next σ' vs w ok ?_ fields (((Reduces.beta cl).applyMany _).trans red)
    simp only [Array.size_push] at len
    simp only [List.length_cons]
    omega

structure SafeDefinition (c : Context) (n : Name) (k : Nat) (d : DefinitionVal) : Prop where
  primitive : Spec.primitive? c.env c.limit n k = none
  lookup : c.env.find? n = some (.defnInfo d)
  arity : d.levelParams.length = k
  safe : d.safety = .safe

theorem SafeDefinition.unfold {n : Name} {k : Nat} {d : DefinitionVal} (h : SafeDefinition c n k d) :
    Reduces c (.const n k) (Spec.term d.value) :=
  .delta h.primitive h.lookup h.arity h.safe

theorem Parameter.callClosed {i : Nat} {code : Code} {slot : Slot}
    (source : ∀ ρ : Locals, Reduces c (ρ.read e) (apps (Spec.term fn) (es.map ρ.read)))
    (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body code) (arity : args.size = p.decls[i]!.arity)
    (ne : p.decls[i]!.arity ≠ 0) (bindings : Bindings c p Γ [] fn args.toList es Δ t)
    (body : Parameter c p Δ code t slot) :
    Parameter c p Γ (.call i args) e slot := by
  refine ⟨body.plain,?_⟩
  intro env ρ limit slots depth s valid
  cases depth with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ depth =>
    refine Realizes.expand (Realizes.evalBody bound entry ne ?_) (source ρ)
    apply bindings.arguments (s := debit s) limit slots (.empty c) valid
    intro σ vs u prev len frame red
    refine ⟨by simpa [arity] using len, fun k => Realizes.expand ?_ red⟩
    apply body.sound limit frame
    rwa [countCall_constants, countCall_memo]

theorem Parameter.forward {n : Name} {k i : Nat} {d : DefinitionVal} {code : Code} {slot : Slot}
    (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (decl : SafeDefinition c n k d) (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body code) (arity : args.size = p.decls[i]!.arity)
    (ne : p.decls[i]!.arity ≠ 0) (bindings : Bindings c p Γ [] d.value args.toList es Δ t)
    (body : Parameter c p Δ code t slot) :
    Parameter c p Γ (.call i args) e slot :=
  Parameter.callClosed (fun ρ => by rw [source]; exact decl.unfold.applyMany _) bound entry arity ne bindings body

theorem NatCode.definition {n : Name} {k i : Nat} {d : DefinitionVal} {code : Code} {ty}
    (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (decl : SafeDefinition c n k d) (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body code) (arity : args.size = p.decls[i]!.arity)
    (ne : p.decls[i]!.arity ≠ 0) (bindings : Bindings c p Γ [] d.value args.toList es Δ t)
    (body : NatCode c p Δ code t ty) :
    NatCode c p Γ (.call i args) e ty := by
  exact (Parameter.forward (slot := .value ty) source decl bound entry arity ne bindings
    ⟨rfl,body.sound⟩).sound |> NatCode.mk

end Lean.Kernel.VM.Refinement
