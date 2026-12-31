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
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Scalar

/-! Check partial applications by combining captured arguments with the operands at each use. -/

namespace Lean.Kernel.VM.Refinement.Callback
open Lean

variable {c : Context} {p : Program} {s : Store} {Γ Δ : List Slot} {xs : Array Code}
  {env : Array Value} {e b t : Expr} {i d : Nat} {args : FieldTypes} {ret : ScalarType}
  {body : Code} {n : Name} {es : List Expr}

theorem captureTo {t : Spec.Term} {out : ValueRep c} (bound : i < p.decls.size)
    (short : xs.size < p.decls[i]!.arity) (slow : Ignored.ordinary xs.size p.decls[i]!.op)
    (ne : Cases.count args ≠ 0)
    (params : Arguments p env (fun vs u => vs.size = xs.size ∧ Produced p u.constants u.memo ∧
      ∀ (ws : Array Value) us, RecordFields c (args.reps c) ws.toList us →
        ∀ s' : Store, Produced p s'.constants s'.memo → ∀ k,
          Realizes (Remember p out) s' (call p k i (vs ++ ws)) (apps t us))
      (debit s) #[] xs.toList) :
    Realizes (Remember p (Takes c p args out)) s (eval p d env (.call i xs)) t := by
  intro live
  cases d with
  | zero => rw [eval.eq_def] at live; exact False.elim (live rfl)
  | succ d =>
    rw [Ignored.fallback bound (by omega) slow (.inl (Nat.ne_of_lt short))] at live ⊢
    by_cases zero : s.left = 0
    · rw [bind_eq,tick_zero s zero] at live; exact False.elim (live zero)
    simp only [bind_eq,tick_pos s zero,ite_true] at live ⊢
    rw [← show debit s = {s with left := s.left - 1} from rfl] at live ⊢
    obtain ⟨len,prev,callable⟩ := Realizes.evalArgs (d := d) (args := xs) params
      ((NoRefuel.call _ _ _ _).start live)
    cases d with
    | zero => rw [call.eq_def] at live; exact False.elim (live rfl)
    | succ d =>
      rw [call.eq_def]
      simp only [entry_eq p _ _ bound,get_bind_eq,len,short,ite_true]
      refine ⟨⟨(fun _ h => by cases h), ?_⟩,prev⟩
      intro ws us fields s' valid k
      change Realizes _ s' (apply p k (.pap i (evalArgs p (d+1) env xs (debit s)).1) ws) _
      have size : ws.size ≠ 0 := by
        intro h
        have nil := Array.eq_empty_of_size_eq_zero h
        subst ws
        cases args <;> first | contradiction | cases fields
      match k with
      | 0 => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
      | 1 =>
        rw [apply.eq_def]
        simp only [Array.isEmpty,decide_eq_true_eq,size,ite_false,force.eq_def]
        exact fun live => False.elim (live rfl)
      | k+2 =>
        rw [apply.eq_def]
        simp only [Array.isEmpty,decide_eq_true_eq,size,ite_false,force_pap,pure_bind]
        exact callable ws us fields s' valid (k+1)

theorem capture {t : Spec.Term} (bound : i < p.decls.size)
    (short : xs.size < p.decls[i]!.arity) (slow : Ignored.ordinary xs.size p.decls[i]!.op)
    (ne : Cases.count args ≠ 0)
    (params : Arguments p env (fun vs u => vs.size = xs.size ∧ Produced p u.constants u.memo ∧
      ∀ (ws : Array Value) us, RecordFields c (args.reps c) ws.toList us →
        ∀ s' : Store, Produced p s'.constants s'.memo → ∀ k,
          Realizes (Remember p (ret.rep c)) s' (call p k i (vs ++ ws)) (apps t us))
      (debit s) #[] xs.toList) :
    Realizes (Remember p (CallbackRep c p args ret)) s (eval p d env (.call i xs)) t := by
  exact captureTo (out := ret.rep c) bound short slow ne params

theorem definitionTo {out : ValueRep c} {k : Nat} {defn : DefinitionVal}
    (program : c.program = some p) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (decl : SafeDefinition c n k defn) (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body body) (short : xs.size < p.decls[i]!.arity)
    (arity : Cases.count args = p.decls[i]!.arity - xs.size)
    (bindings : Bindings c p Γ [] defn.value xs.toList es Δ t)
    (front : strip (Cases.count args) t = some b)
    (code : ∀ {env ρ}, EnoughBytes c → Slots c p (Cases.frame Δ args true) env ρ →
      ∀ d s, Produced p s.constants s.memo → Realizes (Remember p out) s (eval p d env body) (ρ.read b))
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (Takes c p args out)) s (eval p d env (.call i xs)) (ρ.read e) := by
  rw [source ρ]
  refine captureTo bound short (by rw [entry]; rfl) (by omega) ?_
  apply bindings.arguments (s := debit s) limit slots (.empty c) valid
  intro σ vs u prev len frame red
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at len
  refine ⟨len,prev,?_⟩
  intro ws us fields s' good k
  obtain ⟨size,τ,beta,frm⟩ := bindWith (methods := true) (fun _ => program) s' frame fields front
  rw [Array.length_toList] at size
  rw [Array.toArray_toList] at frm
  have reduce := (((decl.unfold.applyMany _).trans red).applyMany us).trans (Reduces.betaMany beta)
  refine Realizes.expand (Realizes.callBody bound entry ?_ (by omega) ?_) reduce
  · rw [Array.size_append]; omega
  · exact fun _ => code limit frm _ _ (by rwa [countCall_constants, countCall_memo])

theorem definition {k : Nat} {defn : DefinitionVal}
    (program : c.program = some p) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (decl : SafeDefinition c n k defn) (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body body) (short : xs.size < p.decls[i]!.arity)
    (arity : Cases.count args = p.decls[i]!.arity - xs.size)
    (bindings : Bindings c p Γ [] defn.value xs.toList es Δ t)
    (front : strip (Cases.count args) t = some b)
    (code : NatCode c p (Cases.frame Δ args true) body b ret) :
    Callback c p Γ (.call i xs) e args ret := by
  exact ⟨fun limit slots _ _ valid => definitionTo (out := ret.rep c) program source decl bound
    entry short arity bindings front code.sound limit slots valid⟩

variable {input second : ScalarType}

theorem unary {f : Value → Value}
    (op : ∀ {s : Store} {x : Value} {a : Spec.Term}, EnoughBytes c → Soundness.Closed a →
      (input.rep c).holds (x,s) a → (ret.rep c).holds (f x,s) (.app (.const n 0) a))
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.unary f))
    (arity : p.decls[i]!.arity = 1) :
    Callback c p Γ (.call i #[]) (.const n []) (.cons input .nil) ret := by
  constructor
  intro env ρ limit slots d s valid
  refine capture bound (by rw [arity]; simp) (by obtain ⟨_,_,h⟩ := entry; rw [h]; rfl)
    (by simp [Cases.count]) (.nil ⟨rfl,valid,?_⟩)
  rintro ⟨ws⟩ us fields s' good k
  change RecordFields c [_] ws us at fields
  cases fields with
  | @cons _ x _ _ _ _ ca lhs rest =>
    cases rest
    have strict := Strict.empty.push (ScalarType.notThunk (ty := input) (lhs s'))
    refine Realizes.callSaturated (xs := #[x]) bound arity (by simp) (fun _ =>
      Realizes.invokePrim bound entry strict ?_ good)
    exact op limit ca (lhs s')

theorem binaryCall {x y : Value} {a b : Spec.Term} {f : Value → Value → Value}
    (op : Fusion.BinaryAt c n f input second ret)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (arity : p.decls[i]!.arity = 2) (limit : EnoughBytes c)
    (ca : Soundness.Closed a) (cb : Soundness.Closed b)
    (lhs : (input.rep c).holds (x,s) a) (rhs : (second.rep c).holds (y,s) b)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ret.rep c)) s (call p d i #[x,y]) (bin n a b) := by
  have strict : Strict #[x,y] := (Strict.empty.push (ScalarType.notThunk (ty := input) lhs)).push
    (ScalarType.notThunk (ty := second) rhs)
  refine Realizes.callSaturated (xs := #[x,y]) bound arity (by simp) (fun k =>
    Realizes.invokePrim bound entry strict ?_ valid)
  change (ret.rep c).holds (f x y,s) _
  exact op limit ca cb lhs rhs

theorem binary {f : Value → Value → Value} (op : Fusion.BinaryAt c n f input second ret)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (arity : p.decls[i]!.arity = 2) :
    Callback c p Γ (.call i #[]) (.const n []) (.cons input (.cons second .nil)) ret := by
  constructor
  intro env ρ limit slots d s valid
  refine capture bound (by rw [arity]; simp) (by obtain ⟨_,_,h⟩ := entry; rw [h]; rfl)
    (by simp [Cases.count]) (.nil ⟨rfl,valid,?_⟩)
  rintro ⟨ws⟩ us fields s' good k
  change RecordFields c [_,_] ws us at fields
  cases fields with
  | cons ca lhs rest =>
    cases rest with
    | cons cb rhs rest =>
      cases rest
      exact binaryCall op bound entry arity limit ca cb (lhs s') (rhs s') good

theorem left {x : Code} {f : Value → Value → Value} (op : Fusion.BinaryAt c n f input second ret) (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op (.binary f)) (arity : p.decls[i]!.arity = 2)
    (arg : NatCode c p Γ x e input) :
    Callback c p Γ (.call i #[x]) (.app (.const n []) e) (.cons second .nil) ret := by
  constructor
  intro env ρ limit slots d s valid
  refine capture bound (by rw [arity]; simp) (by obtain ⟨_,_,h⟩ := entry; rw [h]; rfl)
    (by simp [Cases.count]) ?_
  apply Arguments.scalar (s := debit s) (arg.ready limit slots) valid Strict.empty
  intro v t after _ lhs
  refine .nil ⟨rfl,after,?_⟩
  rintro ⟨ws⟩ us fields s' good k
  change RecordFields c [_] ws us at fields
  cases fields with
  | cons cb rhs rest =>
    cases rest
    exact binaryCall op bound entry arity limit (ρ.read_closed e) cb (ScalarType.restate (ty := input) lhs s') (rhs s') good

end Lean.Kernel.VM.Refinement.Callback
