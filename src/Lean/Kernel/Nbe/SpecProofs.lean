/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import Init.Data.Option.Lemmas

/-!
Successful evaluation by substitution is preserved by increasing the fuel.
-/

namespace Lean.Kernel.Nbe.Spec

def Refines {α : Type} (x y : Option α) := ∀ ⦃v⦄, x = some v → y = some v

theorem Refines.refl {α : Type} {x : Option α} : Refines x x := fun _ h => h

theorem Refines.bind {α β : Type} {x y : Option α} {k l : α → Option β} (h : Refines x y)
    (next : ∀ a, Refines (k a) (l a)) : Refines (x >>= k) (y >>= l) := by
  intro b hb
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp hb
  exact Option.bind_eq_some_iff.mpr ⟨_,h ha,next a hb⟩

abbrev Extends (f g : Eval) := ∀ t ts, Refines (f t ts) (g t ts)

variable {f g : Eval} {env : Decls} {limit : Nat}

theorem sameData_mono (h : Extends f g) (k : Nat) (xs ys : List Term)
    (he : sameData env f k xs ys) : sameData env g k xs ys := by
  induction k generalizing xs ys with
  | zero => cases xs <;> cases ys <;> exact he
  | succ k ih =>
    cases xs <;> cases ys <;> try exact he
    rw [sameData] at he ⊢
    split at he <;> try contradiction
    rename_i a b ha hb
    rw [h _ _ ha, h _ _ hb]
    split at he <;> try contradiction
    rename_i hc
    simp [hc, ih _ _ he]

theorem isQuot_mono (h : Extends f g) (y : Term) (he : isQuot f y) : isQuot g y := by
  unfold isQuot at *
  split at he <;> try contradiction
  rename_i hq
  rw [h _ _ hq]

theorem eqRec_mono (h : Extends f g) (ts : List Term) :
    Refines (eqRec env f ts) (eqRec env g ts) := by
  unfold eqRec
  split <;> try exact .refl
  intro b hb
  simp only [guard, Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
  split at hb <;> try contradiction
  rename_i hd
  rw [ite_eq_left (hd.imp (fun hp => hp.imp_right (fun hq => hq.imp_right (isQuot_mono h _)))
    (sameData_mono h _ _ _))]
  exact h _ _ hb

theorem binary_mono (h : Extends f g) (op : Nat → Nat → Option Value) (ts : List Term) :
    Refines (binary op f ts) (binary op g ts) := by
  unfold binary
  split <;> try exact .refl
  refine (h _ _).bind ?_
  intro a
  split <;> first | exact .refl | exact (h _ _).bind fun _ => .refl

theorem unfoldBytes_mono (h : Extends f g) (name : Name) (ts : List Term) :
    Refines (unfoldBytes env f name ts) (unfoldBytes env g name ts) := by
  unfold unfoldBytes
  split <;> first | exact .refl | exact Refines.refl.bind fun _ => h _ _

theorem primitive_mono (h : Extends f g) (name : Name) (arity : Nat) {op}
    (ho : primitive? env limit name arity = some op) (ts : List Term) :
    Refines (op f ts) (op g ts) := by
  unfold primitive? at ho
  split at ho <;> try contradiction
  all_goals try (cases ho; first | exact .refl | exact binary_mono h _ _)
  all_goals first
    | split at ho <;> cases ho; exact eqRec_mono h _
    | cases ho; dsimp only; split <;> try exact .refl
  all_goals
    refine (h _ _).bind ?_
    intro x
    split <;> first | exact .refl | exact unfoldBytes_mono h _ _ | exact (h _ _).bind fun _ => .refl

theorem branch_mono (h : Extends f g) (r : RecursorVal) (ts : List Term)
    (name : Name) (fs : List Term) :
    Refines (branch f r ts name fs) (branch g r ts name fs) :=
  Refines.refl.bind fun _ => Refines.refl.bind fun _ => h _ _

theorem recursor_mono (h : Extends f g) (r : RecursorVal) (ts : List Term) :
    Refines (recursor env f r ts) (recursor env g r ts) := by
  unfold recursor
  refine Refines.refl.bind fun _ => ?_
  split <;> try exact .refl
  split <;> try exact .refl
  refine Refines.refl.bind fun _ => (h _ _).bind fun _ => Refines.refl.bind fun _ => ?_
  exact branch_mono h _ _ _ _

theorem constant_mono (h : Extends f g) (name : Name) (arity : Nat) (ts : List Term) :
    Refines (constant env limit f name arity ts) (constant env limit g name arity ts) := by
  unfold constant
  split
  · rename_i op ho
    exact primitive_mono h _ _ ho _
  refine Refines.refl.bind fun _ => Refines.refl.bind fun _ => ?_
  split <;> first | exact .refl | exact Refines.refl.bind fun _ => h _ _ | exact recursor_mono h _ _ | skip
  split <;> try exact .refl
  refine (h _ _).bind fun _ => ?_
  split <;> first | exact .refl | exact h _ _

theorem project_mono (h : Extends f g) (s : Name) (i : Nat) (ts : List Term) (v : Value) :
    Refines (project env f s i ts v) (project env g s i ts v) := by
  cases v <;> try exact .refl
  rw [project, project]
  split <;> first | exact .refl | exact Refines.refl.bind fun _ => Refines.refl.bind fun _ => h _ _

theorem eval_mono (env : Decls) (limit : Nat) {n m : Nat} (le : n ≤ m) :
    Extends (eval env limit n) (eval env limit m) := by
  induction n generalizing m with
  | zero => intro t ts v h; contradiction
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      have h := ih (Nat.le_of_succ_le_succ le)
      intro t ts
      rw [eval, eval]
      cases t <;> first | exact .refl | exact h _ _ | exact constant_mono h _ _ _ |
        exact (h _ _).bind (project_mono h _ _ _) | (rename_i l; cases l <;> exact .refl) | cases ts <;> first | exact .refl | exact h _ _

end Lean.Kernel.Nbe.Spec
