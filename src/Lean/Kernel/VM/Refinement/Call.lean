/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
A saturated definition call starts the body with its arguments as the frame.
For a lifted lambda the frame starts with the captured variables. The VM
fills the remaining slots on application.
-/

namespace Lean.Kernel.VM.Refinement

variable {c : Context} {P : ValueRep c} {p : Program} {s : Store} {ρ : Locals}
  {future : Future} {fields : Fields} {d i : Nat} {xs env : Array Value}
  {body : Code} {e : Expr} {t : Spec.Term} {args : Array Code}

theorem Realizes.callBody (bound : i < p.decls.size) (op : p.decls[i]!.op = .body body) (arity : xs.size = p.decls[i]!.arity)
    (ne : p.decls[i]!.arity ≠ 0)
    (next : ∀ k, Realizes P (countCall s i) (eval p k xs body) t) :
    Realizes P s (call p d i xs) t := by
  refine Realizes.callSaturated bound arity.symm (arity ▸ ne) ?_
  intro k
  cases k with
  | zero =>
    rw [invoke.eq_def]
    exact fun live => False.elim (live rfl)
  | succ k =>
    unfold Realizes
    rw [invoke_body bound op]
    exact next k

theorem Realizes.evalBody (bound : i < p.decls.size) (op : p.decls[i]!.op = .body body) (ne : p.decls[i]!.arity ≠ 0)
    (values : Arguments p env (fun vs s' => vs.size = p.decls[i]!.arity ∧
      ∀ k, Realizes P (countCall s' i) (eval p k vs body) t) (debit s) #[] args.toList) :
    Realizes P s (eval p (d+1) env (.call i args)) t := by
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, op, beq_iff_eq, ne, Bool.and_eq_true, and_false, ite_false, bind_eq,
    show ∀ s, (get : EvalM Store) s = (s,s) from fun _ => rfl] at live ⊢
  split at live
  · rename_i h
    rw [ite_eq_left h]
    obtain ⟨_, next⟩ := Realizes.evalArgs (d := d) values ((NoRefuel.eval _ _ _ _).start live)
    simp only [countCall, h.2, Bool.not_true, Bool.false_eq_true, ite_false] at next
    exact next d live
  · rename_i h
    rw [ite_eq_right h]
    obtain ⟨len, next⟩ := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
    exact Realizes.callBody bound op len ne next live

theorem Realizes.definition {n : Name} {k : Nat} {defn : DefinitionVal} {ts : List Spec.Term}
    (prim : Spec.primitive? c.env c.limit n k = none)
    (lookup : c.env.find? n = some (.defnInfo defn))
    (arity : defn.levelParams.length = k) (safe : defn.safety = .safe)
    (bound : i < p.decls.size) (op : p.decls[i]!.op = .body body) (ne : p.decls[i]!.arity ≠ 0)
    (beta : Beta .empty defn.value ts t)
    (values : Arguments p env (fun vs s' => vs.size = p.decls[i]!.arity ∧
      ∀ k, Realizes P (countCall s' i) (eval p k vs body) t) (debit s) #[] args.toList) :
    Realizes P s (eval p (d+1) env (.call i args)) (apps (.const n k) ts) :=
  (Realizes.evalBody bound op ne values).expand
    (((Reduces.delta prim lookup arity safe).applyMany ts).trans (Reduces.betaMany beta))

theorem Realizes.capture (bound : i < p.decls.size) (op : p.decls[i]!.op = .body body)
    (short : args.size < p.decls[i]!.arity) (nonempty : ∀ ys s' us, fields ys s' us → ys.size ≠ 0)
    (values : Arguments p env (fun vs s' => vs.size = args.size ∧
      ∀ ys s'' us, future s' s'' → fields ys s'' us →
      (vs ++ ys).size = p.decls[i]!.arity ∧ ∃ t, Beta ρ e us t ∧
        ∀ k, Realizes P (countCall s'' i) (eval p k (vs ++ ys) body) t)
      (debit s) #[] args.toList) :
    Realizes (ArrowMany p future fields P) s (eval p (d+1) env (.call i args)) (ρ.read e) := by
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  have ne : p.decls[i]!.arity ≠ 0 := by omega
  simp only [entry_eq p _ i bound, op, beq_iff_eq, ne, Bool.and_eq_true, and_false, ite_false, bind_eq,
    Nat.ne_of_lt short, false_and, show ∀ s, (get : EvalM Store) s = (s,s) from fun _ => rfl] at live ⊢
  obtain ⟨len, next⟩ := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  cases d with
  | zero =>
    rw [call.eq_def] at live
    exact False.elim (live rfl)
  | succ k =>
    refine Realizes.callPap bound (by rw [len]; exact short) ?_ nonempty live
    intro ys s' us j later hfields _
    obtain ⟨arity, result, beta, h⟩ := next ys s' us later hfields
    exact (Realizes.callBody bound op arity ne h).expand (Reduces.betaMany beta)

end Lean.Kernel.VM.Refinement
