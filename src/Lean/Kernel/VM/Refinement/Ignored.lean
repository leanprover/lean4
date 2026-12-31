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
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
Some calls retain type or function arguments that are never inspected. Such
arguments still execute and can populate caches. An ignored slot records only
cache preservation. Reading it as a scalar requires a separate certificate.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

structure Parameter (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr)
    (slot : Slot) : Prop where
  plain : slot.plain
  sound : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p (slot.rep c p)) s (eval p d env x) (ρ.read e)

variable {c : Context} {p : Program} {Γ : List Slot} {slot : Slot} {v : Value}
  {env : Array Value} {ρ : Locals} {t : Spec.Term} {s : Store} {x : Code} {e : Expr}
  {i : Nat} {xs : Array Code}

theorem Parameter.var (ok : slot.plain) (h : Γ[i]? = some slot) :
    Parameter c p Γ (.var (Γ.length-1-i)) (.bvar i) slot := by
  refine ⟨ok,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.var
    simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    exact ⟨slots.valid _ _ h _,valid⟩

theorem Parameter.methodVar {args : FieldTypes} {out : MethodResult} {unused : Nat}
    (h : Γ[i]? = some (.method args out unused)) :
    Parameter c p Γ (.var (Γ.length-1-i)) (.bvar i) (.method args out) :=
  ⟨rfl,(Parameter.var (c := c) (p := p) (slot := .method args out unused) rfl h).sound⟩

abbrev Ignored (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr) :=
  Parameter c p Γ x e .ignored

namespace Ignored

theorem trivial (ok : match x with | .var _ | .lam .. | .delay _ => True | _ => False) :
    Ignored c p Γ x e := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    cases x <;> first | contradiction | exact fun _ => ⟨True.intro,valid⟩

theorem independent (c : Context) (p : Program) : Independent (Slot.ignored.rep c p) :=
  fun _ _ _ _ _ => True.intro

theorem closed {body : Code} (decl : Nullary p i body) (h : Ignored c p [] body e) :
    Ignored c p Γ (.call i #[]) e := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid
  refine Realizes.nullary valid decl ?_ (independent c p)
  exact fun k t prev => h.sound limit (Slots.noVars c _) k t prev

theorem constant {op : Prim} (decl : ZeroArity p i) (entry : Implements p.decls[i]!.op op) :
    Ignored c p Γ (.call i #[]) e := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid
  refine Realizes.constant valid decl ?_ (independent c p)
  exact fun k t prev => Realizes.invokeMaskedOp decl.1 entry Strict.empty.atMask
    (fun _ _ h => ⟨True.intro,h⟩) (fun _ _ h => ⟨True.intro,h⟩) prev

def StrictInputs (c : Context) (p : Program) (Γ : List Slot) (xs : List Code) :=
  ∀ x ∈ xs, ∃ e ty, NatCode c p Γ x e ty

theorem inputs {xs : List Code} {vs : Array Value} (h : StrictInputs c p Γ xs)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo)
    (strict : Strict vs) :
    Arguments p env (fun ws u => ws.size = vs.size + xs.length ∧ Strict ws ∧ Produced p u.constants u.memo)
      s vs xs := by
  induction xs generalizing s vs with
  | nil => exact .nil ⟨rfl,strict,valid⟩
  | cons x xs ih =>
    obtain ⟨e,ty,item⟩ := h x (by simp)
    apply Arguments.scalar (item.ready limit slots) valid strict
    intro v u prev hs _
    have rest := ih (fun y hy => h y (by simp [hy])) prev hs
    simp only [Array.size_push, show vs.size + 1 + xs.length = vs.size + (xs.length + 1) by omega] at rest
    exact rest

def ordinary (n : Nat) : Op → Bool
  | .prim (.binary ..) .. => n != 2
  | .prim (.unary ..) .. => n != 1
  | .prim (.ternary ..) .. => n != 3
  | .prim (.read k ..) .. => n != k
  | _ => true

theorem fallbackOf {d : Nat} (bound : i < p.decls.size)
    (active : p.decls[i]!.arity ≠ 0 ∨ xs.size ≠ 0) (slow : ordinary xs.size p.decls[i]!.op)
    (noBody : xs.size ≠ p.decls[i]!.arity ∨ ∃ op, Implements p.decls[i]!.op op) :
    eval p (d+1) env (.call i xs) s = (do
      unless ← tick do return .stuck `fuel
      let vs ← evalArgs p d env xs
      call p d i vs : EvalM Value) s := by
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  simp only [bind_eq]
  generalize tick s = pair
  obtain ⟨b,t⟩ := pair
  cases b
  · rfl
  have skip : (xs.isEmpty && p.decls[i]!.arity == 0) = false := by
    rcases active with ne | ne <;> simp [Array.isEmpty,ne]
  simp only [ite_true, entry_eq p _ i bound, get_bind_eq, skip, Bool.false_eq_true, ite_false]
  generalize h : p.decls[i]!.op = op at slow noBody ⊢
  cases op <;> try simp only [ite_self, ignore_get]
  · have ne := noBody.resolve_right (by rintro ⟨_,_,_,h⟩; cases h)
    simp [ne,ignore_get]
  · have ne := noBody.resolve_right (by rintro ⟨_,_,_,h⟩; cases h)
    simp [ne,ignore_get]
  · rename_i prim key cert
    cases prim <;> simp only [ordinary,bne_iff_ne] at slow <;> simp [slow]

theorem fallback {d : Nat} (bound : i < p.decls.size)
    (active : p.decls[i]!.arity ≠ 0) (slow : ordinary xs.size p.decls[i]!.op)
    (noBody : xs.size ≠ p.decls[i]!.arity ∨ ∃ op, Implements p.decls[i]!.op op) :
    eval p (d+1) env (.call i xs) s = (do
      unless ← tick do return .stuck `fuel
      let vs ← evalArgs p d env xs
      call p d i vs : EvalM Value) s :=
  fallbackOf bound (.inl active) slow noBody

theorem call (bound : i < p.decls.size) (active : p.decls[i]!.arity ≠ 0)
    (slow : ordinary xs.size p.decls[i]!.op)
    (target : xs.size < p.decls[i]!.arity ∨
      (xs.size = p.decls[i]!.arity ∧ ∃ op, Implements p.decls[i]!.op op))
    (args : StrictInputs c p Γ xs.toList) : Ignored c p Γ (.call i xs) e := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    intro live
    rw [fallback bound active slow (target.imp Nat.ne_of_lt And.right)] at live ⊢
    by_cases zero : s.left = 0
    · rw [bind_eq,tick_zero s zero] at live; exact False.elim (live zero)
    simp only [bind_eq,tick_pos s zero,ite_true] at live ⊢
    rw [← show debit s = {s with left := s.left - 1} from rfl]
    obtain ⟨len,strict,prev⟩ := Realizes.evalArgs (s := debit s) (d := d) (args := xs)
      (inputs args limit slots valid Strict.empty) ((NoRefuel.call _ _ _ _).start live)
    rw [Array.size_empty, Nat.zero_add, Array.length_toList] at len
    rcases target with short | ⟨sat,_op,entry⟩
    · cases d with
      | zero => rw [Lean.Kernel.VM.call.eq_def] at live; exact False.elim (live rfl)
      | succ d =>
        rw [Lean.Kernel.VM.call.eq_def]
        simp only [entry_eq p _ _ bound,get_bind_eq,len,short,ite_true]
        exact ⟨True.intro,prev⟩
    · exact Realizes.callSaturated bound (sat.symm.trans len.symm) (by omega)
        (fun k => Realizes.invokeMaskedOp bound entry strict.atMask
          (fun _ _ h => ⟨True.intro,h⟩) (fun _ _ h => ⟨True.intro,h⟩) prev) live

-- Partial application captures operands without forcing them. Reading an
-- ignored variable can transfer a thunk, even when its payload is unknown.
def passive : Code → Bool
  | .var _ | .lam .. | .delay _ | .erased | .lit .. => true
  | _ => false

theorem captured (c : Context) {xs : List Code} {vs : Array Value}
    (h : xs.all passive) (valid : Produced p s.constants s.memo) :
    Arguments p env (fun ws u => ws.size = vs.size + xs.length ∧ Produced p u.constants u.memo)
      s vs xs := by
  induction xs generalizing s vs with
  | nil => exact .nil ⟨rfl,valid⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine Arguments.cons (R := Remember p (Slot.ignored.rep c p)) (term := .stuck) ?_ ?_
    · intro u k eq
      have prev : Produced p u.constants u.memo := by
        change Produced p u.toMemory.constants u.toMemory.memo
        rwa [eq]
      cases k with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ k =>
        rw [eval.eq_def]
        apply Realizes.tick
        obtain ⟨hx,_⟩ := h
        cases x <;> try cases hx
        all_goals first | exact fun _ => ⟨True.intro,prev⟩ | cases ‹Literal› <;> exact fun _ => ⟨True.intro,prev⟩
    · intro v u hv
      have rest := ih (vs := vs.push v) h.2 hv.2
      simp only [Array.size_push,Nat.add_right_comm vs.size 1] at rest
      exact rest

theorem pap (bound : i < p.decls.size) (slow : ordinary xs.size p.decls[i]!.op)
    (short : xs.size < p.decls[i]!.arity) (args : xs.toList.all passive) :
    Ignored c p Γ (.call i xs) e := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    intro live
    rw [fallback bound (by omega) slow (.inl (Nat.ne_of_lt short))] at live ⊢
    by_cases zero : s.left = 0
    · rw [bind_eq,tick_zero s zero] at live; exact False.elim (live zero)
    simp only [bind_eq,tick_pos s zero,ite_true] at live ⊢
    rw [← show debit s = {s with left := s.left - 1} from rfl]
    obtain ⟨len,prev⟩ := Realizes.evalArgs (s := debit s) (d := d) (args := xs)
      (captured c args valid) ((NoRefuel.call _ _ _ _).start live)
    rw [Array.size_empty, Nat.zero_add, Array.length_toList] at len
    cases d with
    | zero => rw [Lean.Kernel.VM.call.eq_def] at live; exact False.elim (live rfl)
    | succ d =>
      rw [Lean.Kernel.VM.call.eq_def]
      simp only [entry_eq p _ _ bound,get_bind_eq,len,short,ite_true]
      exact ⟨True.intro,prev⟩

end Ignored
end Lean.Kernel.VM.Refinement
