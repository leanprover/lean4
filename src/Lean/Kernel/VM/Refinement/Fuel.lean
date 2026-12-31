/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run

/-! Once a VM action exhausts the fuel, the enclosing decision must return `.undef`. -/

namespace Lean.Kernel.VM.Refinement

def NoRefuel (m : EvalM α) := ∀ s, s.left = 0 → (m s).2.left = 0

theorem NoRefuel.pure (x : α) : NoRefuel (pure x) := fun _ h => h

theorem NoRefuel.exhausted (x : α) : NoRefuel (exhausted x) := fun _ _ => rfl

theorem NoRefuel.get : NoRefuel (get : EvalM Store) := fun _ h => h

theorem NoRefuel.modify (f : Store → Store) (hf : ∀ s, (f s).left = s.left) :
    NoRefuel (modify f) := fun s h => (hf s).trans h

theorem NoRefuel.bind {x : EvalM α} {k : α → EvalM β}
    (hx : NoRefuel x) (hk : ∀ a, NoRefuel (k a)) : NoRefuel (x >>= k) :=
  fun s h => hk (x s).1 _ (hx s h)

theorem NoRefuel.forInList {xs : List α} {b : β} {f : α → β → EvalM (ForInStep β)}
    (h : ∀ a v, NoRefuel (f a v)) : NoRefuel (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact .pure b
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply NoRefuel.bind (h a b)
    intro step
    cases step
    · exact .pure _
    · exact ih

theorem NoRefuel.forInArray {xs : Array α} {b : β} {f : α → β → EvalM (ForInStep β)}
    (h : ∀ a v, NoRefuel (f a v)) : NoRefuel (forIn xs b f) := by
  rw [← Array.forIn_toList]
  exact forInList h

theorem NoRefuel.forInRange {r : Std.Legacy.Range} {b : β} {f : Nat → β → EvalM (ForInStep β)}
    (h : ∀ a v, NoRefuel (f a v)) : NoRefuel (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forInList h

theorem bind_eq (m : EvalM α) (k : α → EvalM β) (s : Store) :
    (m >>= k) s = k (m s).1 (m s).2 := rfl

theorem get_bind_eq (k : Store → EvalM β) (s : Store) :
    (get >>= k) s = k s s := rfl

theorem ignore_get (x : EvalM α) : ((get : EvalM Store) >>= fun _ => x) = x := rfl

theorem tick_zero (s : Store) (h : s.left = 0) : tick s = (false, s) := by
  simp [tick, get_bind_eq, h]
  rfl

theorem tick_pos (s : Store) (h : s.left ≠ 0) : tick s = (true, {s with left := s.left - 1}) := by
  simp [tick, get_bind_eq, h]
  rfl

theorem NoRefuel.eval (p : Program) (d : Nat) (env : Array Value) (x : Code) :
    NoRefuel (eval p d env x) := by
  intro s h
  rw [eval.eq_def]
  cases d
  · rfl
  · simp only [bind_eq, tick_zero s h, Bool.false_eq_true, ite_false]
    exact h

theorem NoRefuel.force (p : Program) (d : Nat) (x : Value) :
    NoRefuel (force p d x) := by
  intro s h
  rw [force.eq_def]
  cases d
  · rfl
  cases x <;> try exact h
  simp only [get_bind_eq]
  rename_i i
  cases s.heap[i]! <;> try exact h
  rename_i arity _ _
  cases arity
  · simp only [bind_eq, tick_zero s h, Bool.false_eq_true, ite_false]
    exact h
  · exact h

local macro "no_refuel" : tactic => `(tactic|
  repeat' first
    | exact NoRefuel.pure _
    | exact NoRefuel.get
    | exact NoRefuel.exhausted _
    | exact NoRefuel.eval _ _ _ _
    | exact NoRefuel.force _ _ _
    | exact NoRefuel.modify _ (fun _ => rfl)
    | refine NoRefuel.bind ?_ (fun _ => ?_)
    | refine NoRefuel.forInArray (fun _ _ => ?_)
    | refine NoRefuel.forInRange (fun _ _ => ?_)
    | dsimp only
    | split)

theorem NoRefuel.evalArgs (p : Program) (d : Nat) (env : Array Value) (args : Array Code) :
    NoRefuel (evalArgs p d env args) := by
  rw [evalArgs.eq_def]
  unfold PackedCtor.inputs PackedCtor.one
  no_refuel

theorem NoRefuel.demand (p : Program) (d : Nat) (env : Array Value) (x : Code) :
    NoRefuel (demand p d env x) := by
  rw [demand_step]
  no_refuel

theorem NoRefuel.strictFields (p : Program) (d mask : Nat) (args : Array Value) (start : Nat) :
    NoRefuel (strictFields p d mask args start) := by
  rw [strictFields.eq_def]
  no_refuel

theorem NoRefuel.invoke (p : Program) (d id : Nat) (args : Array Value) :
    NoRefuel (invoke p d id args) := by
  rw [invoke.eq_def]
  no_refuel
  all_goals exact NoRefuel.strictFields _ _ _ _ _

theorem NoRefuel.apply_call (p : Program) (d : Nat) :
    (∀ v xs, NoRefuel (apply p d v xs)) ∧ (∀ i xs, NoRefuel (call p d i xs)) := by
  induction d with
  | zero =>
    constructor
    · intro v xs
      rw [apply.eq_def]
      exact .exhausted _
    · intro i xs
      rw [call.eq_def]
      exact .exhausted _
  | succ d ih =>
    constructor
    · intro v xs
      rw [apply.eq_def]
      no_refuel
      all_goals first | exact ih.1 _ _ | exact ih.2 _ _
    · intro i xs
      rw [call.eq_def]
      no_refuel
      all_goals first | exact ih.1 _ _ | exact ih.2 _ _ | exact NoRefuel.invoke _ _ _ _

theorem NoRefuel.apply (p : Program) (d : Nat) (v : Value) (xs : Array Value) :
    NoRefuel (apply p d v xs) := (apply_call p d).1 v xs

theorem NoRefuel.call (p : Program) (d i : Nat) (xs : Array Value) :
    NoRefuel (call p d i xs) := (apply_call p d).2 i xs

theorem NoRefuel.start {m : EvalM α} {s : Store} (h : NoRefuel m)
    (endPos : (m s).2.left ≠ 0) : s.left ≠ 0 := fun hs => endPos (h s hs)

end Lean.Kernel.VM.Refinement
