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
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Arity
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
Applying fewer arguments than required returns a closure. Prove that
supplying the rest later is equivalent to supplying all operands at once.
-/
namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {env xs ys : Array Value}
  {Γ : List Slot} {e fn : Expr} {i n d : Nat} {inputs : Array Code} {code : Code}
  {args first rest : FieldTypes} {ret : ScalarType} {vs : List Value} {ts us : List Spec.Term}
  {t : Spec.Term} {v : Value}

theorem RecordFields.count (items : RecordFields c (args.reps c) vs ts) :
    vs.length = Cases.count args := by
  induction vs generalizing args ts with
  | nil => cases args <;> cases items; rfl
  | cons v vs ih =>
    cases args <;> cases items
    all_goals rename_i fields; exact congrArg Nat.succ (ih fields)

theorem RecordFields.append {ps qs : List (ValueRep c)} {ws : List Value}
    (a : RecordFields c ps vs ts) (b : RecordFields c qs ws us) :
    RecordFields c (ps ++ qs) (vs ++ ws) (ts ++ us) := by
  induction a with
  | nil => exact b
  | cons closed value _ ih => exact .cons closed value ih

structure Split (args first rest : FieldTypes) : Prop where
  length : Cases.count args = Cases.count first + Cases.count rest
  fields : ∀ c, args.reps c = first.reps c ++ rest.reps c

def splitSignature (args : FieldTypes) (n : Nat) :
    Option {types : FieldTypes × FieldTypes // Split args types.1 types.2} := do
  match (dependent := true) n,args with
  | 0,args => return ⟨(.nil,args),⟨by simp [Cases.count],fun _ => rfl⟩⟩
  | _+1,.nil => none
  | k+1,.cons ty args =>
    let ⟨⟨a,b⟩,ok⟩ ← splitSignature args k
    return ⟨(.cons ty a,b),⟨by
      have h : Cases.count args = Cases.count a + Cases.count b := ok.length
      simp only [Cases.count,h]
      omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩

  | k+1,.saturated arg ret args =>
    let ⟨⟨a,b⟩,ok⟩ ← splitSignature args k
    return ⟨(.saturated arg ret a,b),⟨by
      have h : Cases.count args = Cases.count a + Cases.count b := ok.length
      simp only [Cases.count,h]
      omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩
  | k+1,.method arg ret args =>
    let ⟨⟨a,b⟩,ok⟩ ← splitSignature args k
    return ⟨(.method arg ret a,b),⟨by
      have h : Cases.count args = Cases.count a + Cases.count b := ok.length
      simp only [Cases.count,h]
      omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩

theorem readyFn (body : Code) (captured : Array Value)
    (tail : ys.size ≠ 0) (short : xs.size < n) :
    apply p (d+2) (.fn (n - xs.size) body (captured ++ xs)) ys =
    apply p (d+2) (.fn n body captured) (xs ++ ys) := by
  rw [apply.eq_def,apply.eq_def]
  have lt : ys.size < n - xs.size ↔ xs.size + ys.size < n := by omega
  have eq : (ys.size == n - xs.size) = (xs.size + ys.size == n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  have drop : xs.extract n (xs.size + ys.size) = #[] :=
    Array.extract_eq_empty_of_le (by omega)
  simp only [Array.isEmpty, Array.size_append, decide_eq_true_eq, tail,
    show xs.size + ys.size ≠ 0 by omega, ite_false, force_fn, pure_bind, lt, eq,
    Nat.sub_sub, Array.extract_append, Array.extract_eq_self_of_le (Nat.le_of_lt short),
    drop, Array.empty_append, Nat.zero_sub, Nat.add_sub_cancel_left, Array.append_assoc]

theorem curryTo {out : MethodResult} (split : Split args first rest)
    (pos : Cases.count first ≠ 0) (more : Cases.count rest ≠ 0)
    (cb : (ExactTo c p (args.reps c) (Cases.count args) (out.rep c p)).holds (v,s) t)
    (items : RecordFields c (first.reps c) xs.toList ts)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ExactTo c p (rest.reps c) (Cases.count rest) (out.rep c p))) s (apply p d v xs) (apps t ts) := by
  have count : xs.size = Cases.count first := by simpa using items.count
  have nonempty : xs.size ≠ 0 := count ▸ pos
  have short : xs.size < Cases.count args := by rw [split.length,count]; omega
  have resume : ∀ ws : Array Value, ∀ us, RecordFields c (rest.reps c) ws.toList us →
      ∀ u : Store, Produced p u.constants u.memo → ∀ k,
      Realizes (Remember p (out.rep c p)) u (apply p k v (xs ++ ws)) (apps (apps t ts) us) := by
    intro ws us fields u prev k
    have result := cb.1.2 (xs ++ ws) (ts ++ us)
      (by rw [split.fields,Array.toList_append]; exact items.append fields) u prev k
    simpa [apps] using result
  match d with
  | 0 => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
  | 1 =>
    rw [apply.eq_def]
    simp only [Array.isEmpty,decide_eq_true_eq,nonempty,ite_false,force.eq_def]
    exact fun live => False.elim (live rfl)
  | d+2 =>
    obtain ⟨_,enough⟩ := cb
    change Remaining p (Cases.count args) v at enough
    cases enough with
    | stuck why =>
      rw [apply.eq_def]
      dsimp only
      rw [ite_eq_right (by simp [Array.isEmpty,nonempty])]
      rw [force.eq_def]
      exact fun _ => ⟨Callback.blocked (.more rest out) c p _ _ _,valid⟩
    | @lambda n body captured le =>
      have lt : xs.size < n := Nat.lt_of_lt_of_le short le
      apply Realizes.applyUnder nonempty lt
      refine ⟨⟨⟨fun _ h => by contradiction,?_⟩,?_⟩,valid⟩
      case refine_2 =>
        exact .lambda _ _ (by have := split.length; omega)
      intro ws us fields u prev k
      have sz : ws.size = Cases.count rest := by simpa using fields.count
      have tail : ws.size ≠ 0 := by omega
      match k with
      | 0 => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
      | 1 =>
        rw [apply.eq_def]
        simp only [Array.isEmpty,decide_eq_true_eq,tail,ite_false,force.eq_def]
        exact fun live => False.elim (live rfl)
      | k+2 =>
        rw [readyFn body captured tail lt]
        exact resume ws us fields u prev (k+2)
    | partialApp j pre bound arity =>
      intro _
      rw [apply.eq_def]
      simp only [Array.isEmpty,decide_eq_true_eq,nonempty,ite_false,force_pap,pure_bind]
      rw [call.eq_def]
      simp only [entry_eq p _ _ bound,get_bind_eq,Array.size_append,
        show pre.size + xs.size < p.decls[j]!.arity by omega,ite_true]
      refine ⟨⟨⟨fun _ h => by contradiction,?_⟩,.partialApp j (pre ++ xs) bound ?_⟩,valid⟩
      case refine_2 => rw [Array.size_append,count,Nat.add_assoc,← split.length]; exact arity
      intro ws us fields u prev k
      have sz : ws.size = Cases.count rest := by simpa using fields.count
      have tail : ws.size ≠ 0 := by omega
      match k with
      | 0 => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
      | 1 =>
        rw [apply.eq_def]
        simp only [Array.isEmpty,decide_eq_true_eq,tail,ite_false,force.eq_def]
        exact fun live => False.elim (live rfl)
      | k+2 =>
        change Realizes _ u (apply p (k+2) (.pap j (pre ++ xs)) ws) _
        have result := resume ws us fields u prev (k+2)
        rw [apply.eq_def] at result ⊢
        simp only [Array.isEmpty,decide_eq_true_eq,Array.size_append,tail,
          show xs.size + ws.size ≠ 0 by omega,ite_false,force_pap,pure_bind,Array.append_assoc] at result ⊢
        exact result

theorem curry (split : Split args first rest)
    (pos : Cases.count first ≠ 0) (more : Cases.count rest ≠ 0)
    (cb : (ExactCallbackRep c p args ret).holds (v,s) t)
    (items : RecordFields c (first.reps c) xs.toList ts)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ExactCallbackRep c p rest ret)) s (apply p d v xs) (apps t ts) :=
  curryTo (out := .data ret) split pos more cb items valid

end Lean.Kernel.VM.Refinement
