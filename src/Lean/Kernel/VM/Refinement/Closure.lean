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
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
The VM stores arguments in evaluation order. The specification pushes one
closed argument at a time into the substitution. A partial application
retains a prefix of the arguments until a later call supplies the rest.
-/

namespace Lean.Kernel.VM.Refinement
open Soundness (Closed)

inductive Beta : Locals → Expr → List Spec.Term → Spec.Term → Prop where
  | nil {ρ : Locals} {e} : Beta ρ e [] (ρ.read e)
  | cons {ρ : Locals} {e ts t u name dom bi} (closed : Closed t) (rest : Beta (ρ.push t closed) e ts u) :
      Beta ρ (.lam name dom e bi) (t :: ts) u

variable {c : Context} {P Q : ValueRep c} {p : Program} {s : Store} {ρ : Locals}
  {future : Future} {fields : Fields} {d n i : Nat} {env xs ys : Array Value}
  {body x : Code} {e : Expr} {t u : Spec.Term} {ts us : List Spec.Term}

theorem Reduces.betaMany (h : Beta ρ e ts u) : Reduces c (apps (ρ.read e) ts) u := by
  induction h with
  | nil => exact .refl
  | cons closed _ ih => exact ((Reduces.beta closed).applyMany _).trans ih

def ArrowMany (p : Program) (future : Future) (A : Fields) (Q : ValueRep c) : ValueRep c where
  holds result t := ∀ xs s' ts k, future result.2 s' → A xs s' ts →
    Realizes Q s' (apply p k result.1 xs) (apps t ts)
  expand _ _ _ red h xs s' ts k later args :=
    (h xs s' ts k later args).expand (red.applyMany ts)

theorem force_fn :
    force p (d+1) (.fn n body env) = pure (.fn n body env) := by
  rw [force.eq_def]

theorem force_pap :
    force p (d+1) (.pap i xs) = pure (.pap i xs) := by
  rw [force.eq_def]

theorem Realizes.applySaturated (nonempty : xs.size ≠ 0)
    (result : ∀ k, Realizes P s (eval p (k+1) (env ++ xs) body) t) :
    Realizes P s (apply p d (.fn xs.size body env) xs) t := by
  rw [apply.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    simp only [Array.isEmpty, decide_eq_true_eq, nonempty, ite_false]
    cases k with
    | zero =>
      intro live
      simp only [bind_eq, force.eq_def] at live
      exact False.elim (live rfl)
    | succ k =>
      simp only [force_fn, pure_bind, Nat.lt_irrefl, ite_false, BEq.rfl, ite_true]
      exact result k

theorem Realizes.lambdaMany
    (next : ∀ xs s' ts, future (debit s) s' → fields xs s' ts →
      xs.size = n ∧ n ≠ 0 ∧ ∃ u, Beta ρ e ts u ∧
        ∀ k, Realizes Q s' (eval p (k+1) (env ++ xs) body) u) :
    Realizes (ArrowMany p future fields Q) s (eval p (d+1) env (.lam n body)) (ρ.read e) := by
  rw [eval.eq_def]
  apply Realizes.tick
  intro _ xs s' ts k later args
  obtain ⟨len, nonempty, u, beta, h⟩ := next xs s' ts later args
  subst n
  exact (Realizes.applySaturated nonempty h).expand (Reduces.betaMany beta)

theorem Realizes.applyUnder (positive : xs.size ≠ 0) (short : xs.size < n)
    (next : P.holds (.fn (n - xs.size) body (env ++ xs), s) t) :
    Realizes P s (apply p (d+2) (.fn n body env) xs) t := by
  intro _
  rw [apply.eq_def]
  simp only [Array.isEmpty, decide_eq_true_eq, positive, ite_false, force_fn, pure_bind, short, ite_true]
  exact next

theorem Realizes.applyOver (extra : ys.size ≠ 0)
    (first : Realizes P s (eval p (d+1) (env ++ xs) body) t)
    (next : ∀ v s', P.holds (v, s') t → Realizes Q s' (apply p (d+1) v ys) u) :
    Realizes Q s (apply p (d+2) (.fn xs.size body env) (xs ++ ys)) u := by
  rw [apply.eq_def]
  have pos : xs.size + ys.size ≠ 0 := by omega
  have ne : ys ≠ #[] := by intro h; exact extra (by rw [h]; rfl)
  have ge : ¬xs.size + ys.size < xs.size := by omega
  simp only [Array.isEmpty, Array.size_append, decide_eq_true_eq, pos, ite_false]
  simp [force_fn, ne, ge]
  exact Realizes.bind first (fun _ => .apply _ _ _ _) next

theorem Realizes.callPap (bound : i < p.decls.size) (short : xs.size < p.decls[i]!.arity)
    (next : ∀ ys s' us k, future s s' → fields ys s' us → ys.size ≠ 0 →
      Realizes P s' (call p (k+1) i (xs ++ ys)) (apps t us))
    (nonempty : ∀ ys s' us, fields ys s' us → ys.size ≠ 0) :
    Realizes (ArrowMany p future fields P) s (call p (d+1) i xs) t := by
  rw [call.eq_def]
  simp only [entry_eq p _ i bound, ignore_get, short, ite_true]
  intro _ ys s' us k later args
  change Realizes P s' (apply p k (.pap i xs) ys) (apps t us)
  have pos := nonempty ys s' us args
  rw [apply.eq_def]
  cases k with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    simp only [Array.isEmpty, decide_eq_true_eq, pos, ite_false]
    cases k with
    | zero =>
      intro live
      simp only [bind_eq, force.eq_def] at live
      exact False.elim (live rfl)
    | succ k =>
      simp only [force_pap, pure_bind]
      exact next ys s' us k later args pos

theorem Realizes.callOver (bound : i < p.decls.size) (extra : ys.size ≠ 0) (arity : p.decls[i]!.arity = xs.size)
    (first : Realizes P s (call p d i xs) t)
    (next : ∀ v s', P.holds (v, s') t → Realizes Q s' (apply p d v ys) u) :
    Realizes Q s (call p (d+1) i (xs ++ ys)) u := by
  rw [call.eq_def]
  have gt : xs.size + ys.size > xs.size := by omega
  have ge : ¬xs.size + ys.size < xs.size := by omega
  simp [entry_eq p _ i bound, ignore_get, arity, gt, ge]
  exact Realizes.bind first (fun _ => .apply _ _ _ _) next

theorem Realizes.appMany {args : Array Code}
    (fn : Realizes (ArrowMany p future fields P) (debit s) (eval p d env x) t)
    (arg : ∀ v s', (ArrowMany p future fields P).holds (v, s') t →
      let out := evalArgs p d env args s'
      out.2.left ≠ 0 → future s' out.2 ∧ fields out.1 out.2 ts) :
    Realizes P s (eval p (d+1) env (.app x args)) (apps t ts) := by
  rw [eval_app]
  apply Realizes.tick
  refine Realizes.bind fn (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
  intro v s' hf live
  rw [bind_eq] at live ⊢
  obtain ⟨later, values⟩ := arg v s' hf ((NoRefuel.apply _ _ _ _).start live)
  exact hf _ _ _ _ later values live

/-- The immediate cases of `evalArgs` skip the fuel debit of `eval`. The
proof for each argument is uniform in the available fuel and depth. -/
inductive Arguments (p : Program) (env : Array Value) (post : Array Value → Store → Prop) :
    Store → Array Value → List Code → Prop where
  | nil {vs store} (done : post vs store) : Arguments p env post store vs []
  | cons {vs store a tail} {ctx : Context} {R : ValueRep ctx} {term}
      (head : ∀ (s' : Store) k, s'.toMemory = store.toMemory →
        Realizes R s' (eval p k env a) term)
      (rest : ∀ v s', R.holds (v, s') term → Arguments p env post s' (vs.push v) tail) :
      Arguments p env post store vs (a :: tail)

theorem Realizes.evalArgs {args : Array Code} {post : Array Value → Store → Prop}
    (h : Arguments p env post s #[] args.toList) :
    let out := Lean.Kernel.VM.evalArgs p d env args s
    out.2.left ≠ 0 → post out.1 out.2 := by
  rw [Lean.Kernel.VM.evalArgs.eq_def]
  unfold PackedCtor.inputs PackedCtor.one
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    simp only [← Array.forIn_toList, Array.emptyWithCapacity_eq, bind_pure]
    generalize args.toList = inputs at h ⊢
    generalize (#[] : Array Value) = vs at h ⊢
    induction h with
    | nil done => exact fun _ => done
    | @cons vs store a tail ctx R term head rest ih =>
      rw [List.forIn_cons]
      split <;> intro live
      case h_4 =>
        simp only [bind_eq] at live ⊢
        apply ih _ _ _ live
        apply head store k rfl
        refine NoRefuel.start (NoRefuel.forInList ?_) live
        intro a vs
        split <;> first | exact .pure _ | exact .bind (.eval _ _ _ _) (fun _ => .pure _)
      all_goals
        simp only [pure_bind] at live ⊢
        apply ih _ store _ live
        have h := head {store with left := store.left+1} (k+1) rfl
        unfold Realizes at h
        rw [eval.eq_def] at h
        simp only [bind_eq, tick_pos {store with left := store.left+1} (Nat.succ_ne_zero _),
          ite_true, Nat.add_sub_cancel] at h
        apply h
        refine NoRefuel.start (NoRefuel.forInList ?_) live
        intro a vs
        split <;> first | exact .pure _ | exact .bind (.eval _ _ _ _) (fun _ => .pure _)

end Lean.Kernel.VM.Refinement
