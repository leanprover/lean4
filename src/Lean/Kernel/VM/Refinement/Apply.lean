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
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Curry
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
The VM evaluates all operands before entering a definition. When more operands
are supplied than the declaration binds, it applies the returned value to
the remaining operands.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {Γ Δ : List Slot} {ρ : Locals}
  {env xs : Array Value} {args : Array Code} {e f b : Expr} {i d : Nat} {ty ret : ScalarType}
  {code : Code} {es us : List Expr} {inputs rest : List Code} {types : FieldTypes}

theorem append {post : Array Value → Store → Prop}
    (first : Arguments p env (fun vs u => Arguments p env post u vs rest) s xs inputs) :
    Arguments p env post s xs (inputs ++ rest) := by
  induction first with
  | nil result => exact result
  | cons head _ ih => exact .cons head ih

-- The prefix may include delayed and ignored operands. Only the new suffix
-- needs to satisfy the callback's parameter representations.
theorem suffix {post : Array Value → Store → Prop}
    (items : Components c p Γ types inputs es) (limit : EnoughBytes c)
    (slots : Slots c p Γ env ρ) (prev : Produced p s.constants s.memo)
    (next : ∀ (vs : List Value) u, Produced p u.constants u.memo →
      vs.length = inputs.length → RecordFields c (types.reps c) vs (es.map ρ.read) →
      post (xs ++ vs.toArray) u) :
    Arguments p env post s xs inputs := by
  induction items generalizing s xs with
  | nil => exact .nil (by simpa using next [] s prev rfl .nil)
  | adapt _ _ convert ih =>
    apply ih prev
    exact fun vs u ok len args => next vs u ok len (convert args)
  | @cons ty _ x t _ _ head _ ih =>
    refine Arguments.cons (R := Remember p (ty.rep c)) (term := ρ.read t) ?_ ?_
    · intro u k eq
      apply head.sound limit slots
      change Produced p u.toMemory.constants u.toMemory.memo
      rwa [eq]
    intro v z hv
    apply ih hv.2
    intro vs w ok len fields
    have result := next (v::vs) w ok (by simpa) (.cons (ρ.read_closed t) (ScalarType.restate hv.1) fields)
    rwa [List.toArray_cons,← Array.append_assoc] at result

  | @entry all types x e xs es slot field _ layout capture head _ ih =>
    rw [layout] at next
    refine Arguments.cons (R := Remember p (slot.rep c p)) (term := ρ.read e) ?_ ?_
    · intro u k eq
      apply head.sound limit slots
      change Produced p u.toMemory.constants u.toMemory.memo
      rwa [eq]
    intro v z hv
    apply ih hv.2
    intro vs w ok len fields
    have item := (capture hv.1).2
    have result := next (v::vs) w ok (by simpa) (.cons (ρ.read_closed e) item fields)
    rwa [List.toArray_cons,← Array.append_assoc] at result

theorem ordinaryCall {P : ValueRep c} {t : Spec.Term}
    (bound : i < p.decls.size) (slow : Ignored.ordinary args.size p.decls[i]!.op)
    (active : p.decls[i]!.arity ≠ 0 ∨ args.size ≠ 0)
    (kind : args.size ≠ p.decls[i]!.arity ∨ ∃ op, Implements p.decls[i]!.op op)
    (values : Arguments p env (fun vs u => Realizes P u (call p d i vs) t)
      (debit s) #[] args.toList) :
    Realizes P s (eval p (d+1) env (.call i args)) t := by
  intro live
  rw [Ignored.fallbackOf bound active slow kind] at live ⊢
  by_cases zero : s.left = 0
  · rw [bind_eq,tick_zero s zero] at live; exact False.elim (live zero)
  simp only [bind_eq,tick_pos s zero,ite_true] at live ⊢
  exact Realizes.evalArgs (args := args) (d := d) values ((NoRefuel.call _ _ _ _).start live) live

/-- The body may run after further operands have been evaluated. The proof
therefore quantifies over any store with a valid execution history. -/
def Invocation (c : Context) (p : Program) (Γ : List Slot) (i : Nat) (code : Code)
    (inputs : List Code) (e : Expr) (P : ValueRep c) :=
  ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ {post : Array Value → Store → Prop} {s : Store},
    Produced p s.constants s.memo →
    (∀ vs u, Produced p u.constants u.memo → vs.size = p.decls[i]!.arity →
      (∀ k w, Produced p w.constants w.memo → Realizes (Remember p P) w (eval p k vs code) (ρ.read e)) →
      post vs u) →
    Arguments p env post s #[] inputs

theorem Invocation.definitionTo {P : ValueRep c} {n : Name} {k : Nat} {decl : DefinitionVal}
    (src : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (safe : SafeDefinition c n k decl) (len : inputs.length = p.decls[i]!.arity)
    (bindings : Bindings c p Γ [] decl.value inputs es Δ b)
    (fn : ∀ {env ρ}, EnoughBytes c → Slots c p Δ env ρ → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p P) s (eval p d env code) (ρ.read b)) :
    Invocation c p Γ i code inputs e P := by
  intro env ρ limit slots post s valid next
  apply bindings.arguments (s := s) limit slots (.empty c) valid
  intro σ vs u prev size frame red
  apply next vs u prev (by simpa [len] using size)
  intro k z ok
  rw [src ρ]
  exact (fn limit frame k z ok).expand ((safe.unfold.applyMany _).trans red)

theorem Invocation.definition {n : Name} {k : Nat} {decl : DefinitionVal}
    (src : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (safe : SafeDefinition c n k decl) (len : inputs.length = p.decls[i]!.arity)
    (bindings : Bindings c p Γ [] decl.value inputs es Δ b)
    (fn : Callback c p Δ code b types ret) :
    Invocation c p Γ i code inputs e (CallbackRep c p types ret) :=
  Invocation.definitionTo src safe len bindings fn.sound

theorem Invocation.evaluate {P : ValueRep c}
    (call : Invocation c p Γ i code args.toList e P)
    (bound : i < p.decls.size) (entry : p.decls[i]!.op = .body code)
    (ne : p.decls[i]!.arity ≠ 0) (limit : EnoughBytes c) (slots : Slots c p Γ env ρ)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s (eval p d env (.call i args)) (ρ.read e) := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.evalBody bound entry ne
    apply call (s := debit s) limit slots valid
    intro vs u prev len body
    exact ⟨len,fun k => body k _ (by rwa [countCall_constants, countCall_memo])⟩

-- After checking the first group of arguments we can evaluate the call in
-- any later store. This covers both primitive calls and ordinary bodies.
structure Saturated (c : Context) (p : Program) (Γ : List Slot) (i : Nat)
    (inputs : List Code) (e : Expr) (P : ValueRep c) : Prop where
  ordinary : ∀ arity, Ignored.ordinary arity p.decls[i]!.op
  run : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ {post : Array Value → Store → Prop} {s : Store},
    Produced p s.constants s.memo →
    (∀ vs u, Produced p u.constants u.memo → vs.size = p.decls[i]!.arity →
      (∀ k w, Produced p w.constants w.memo → Realizes (Remember p P) w (call p k i vs) (ρ.read e)) →
      post vs u) →
    Arguments p env post s #[] inputs

theorem Invocation.saturate {P : ValueRep c}
    (fn : Invocation c p Γ i code inputs f P)
    (bound : i < p.decls.size) (entry : p.decls[i]!.op = .body code)
    (indep : Independent P) :
    Saturated c p Γ i inputs f P := by
  refine ⟨fun _ => by rw [entry]; rfl,?_⟩
  intro env ρ limit slots post s valid continue'
  apply fn limit slots valid
  intro vs u prev size body
  apply continue' vs u prev size
  intro d z ok
  by_cases zero : p.decls[i]!.arity = 0
  · have empty := Array.eq_empty_of_size_eq_zero (size.trans zero)
    subst vs
    exact Realizes.callCached ok ⟨bound,zero⟩ (CorrectBody.invoke ⟨bound,zero,entry⟩ body)
      indep.cacheable
  · exact Realizes.callBody bound entry size zero
      (fun j => body j _ (by rwa [countCall_constants,countCall_memo]))

theorem Saturated.primitive {P : ValueRep c}
    (fn : Saturated c p Γ i args.toList f P)
    (bound : i < p.decls.size) (nz : p.decls[i]!.arity ≠ 0)
    (entry : ∃ op, Implements p.decls[i]!.op op)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s (eval p d env (.call i args)) (ρ.read f) := by
  cases d
  · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  rename_i d
  apply ordinaryCall bound (fn.ordinary _) (.inl nz) (.inr entry)
  apply fn.run (s := debit s) limit slots valid
  exact fun _ _ curr _ call => call d _ curr

-- Separate the declaration call from how its result consumes the remaining operands.
theorem Saturated.resume {P Q : ValueRep c}
    (more : ∀ {v : Value} {t : Spec.Term} {vs : Array Value} {ts : List Spec.Term} {s : Store} {k : Nat},
      P.holds (v,s) t → RecordFields c (types.reps c) vs.toList ts →
      Produced p s.constants s.memo → Realizes (Remember p Q) s (apply p k v vs) (apps t ts))
    (fn : Saturated c p Γ i inputs f P)
    (src : ∀ ρ : Locals, ρ.read e = apps (ρ.read f) (us.map ρ.read))
    (bound : i < p.decls.size)
    (prefixSize : inputs.length = p.decls[i]!.arity)
    (extra : p.decls[i]!.arity < args.size) (split : args.toList = inputs ++ rest)
    (items : Components c p Γ types rest us)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p Q) s (eval p d env (.call i args)) (ρ.read e) := by
  cases d
  · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  rename_i d
  rw [src ρ]
  apply ordinaryCall bound (fn.ordinary _) (.inr (by omega)) (.inl (Nat.ne_of_gt extra))
  rw [split]
  apply append
  apply fn.run (s := debit s) limit slots valid
  intro vs u prev size body
  apply suffix items limit slots prev
  intro ws z ok count fields
  have nonempty : ws.toArray.size ≠ 0 := by
    have := congrArg List.length split
    simp [prefixSize] at this
    rw [List.size_toArray,count]
    omega
  cases d with
  | zero => rw [call.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.callOver bound nonempty size.symm (body d _ ok)
    intro v t h
    exact more h.1 fields h.2

theorem Saturated.overapply
    (fn : Saturated c p Γ i inputs f (CallbackRep c p types ret))
    (src : ∀ ρ : Locals, ρ.read e = apps (ρ.read f) (us.map ρ.read))
    (bound : i < p.decls.size)
    (prefixSize : inputs.length = p.decls[i]!.arity)
    (extra : p.decls[i]!.arity < args.size) (split : args.toList = inputs ++ rest)
    (items : Components c p Γ types rest us) :
    NatCode c p Γ (.call i args) e ret := by
  constructor
  intro env ρ limit slots d s valid
  apply Saturated.resume _ fn src bound prefixSize extra split items limit slots valid
  · exact fun h fields ok => h.2 _ _ fields _ ok _

theorem Saturated.method {first : FieldTypes} {out result : MethodResult}
    (fn : Saturated c p Γ i inputs f ((MethodResult.more first out).rep c p))
    (src : ∀ ρ : Locals, ρ.read e = apps (ρ.read f) (us.map ρ.read))
    (bound : i < p.decls.size)
    (prefixSize : inputs.length = p.decls[i]!.arity)
    (extra : p.decls[i]!.arity < args.size) (split : args.toList = inputs ++ rest)
    (call : Invokes types (.more first out) result)
    (items : Components c p Γ types rest us) :
    Parameter c p Γ (.call i args) e result.slot := by
  refine ⟨by cases result <;> rfl,?_⟩
  intro env ρ limit slots d s valid
  rw [show result.slot.rep c p = result.rep c p by cases result <;> rfl]
  apply Saturated.resume _ fn
    src bound prefixSize extra split items limit slots valid
  · exact fun h fields ok => call h fields ok

theorem Callback.memo (decl : MemoBody p i code) (fn : Callback c p Γ code e types ret) :
    Callback c p Γ (.memo i code) e types ret := by
  constructor
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    exact Realizes.memo valid decl (fn.sound limit slots) (fun _ _ _ h _ => h)

end Lean.Kernel.VM.Refinement
