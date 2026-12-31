/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.Symbolic

/-! Validate the array wrapper and its underlying list operation separately. -/

namespace Lean.Kernel.VM.Refinement.ArrayEdit
open Lean Derive
open Soundness (Closed Gives slots slots_closed fill fill_closed run_ok holds)
open ArrayOps (Spine)

def source (n : Name) : ArrayOps.Op → Pattern
  | .replicate => .app (.app (.app (.const n 1) (.hole 0)) (.hole 2)) (.hole 3)
  | .set => .app (.app (.app (ArrayOps.head n) (.hole 2)) (.hole 3)) (.hole 5)
  | .push => .app (ArrayOps.head n) (.hole 3)
  | .pop => ArrayOps.head n

def field (op : ArrayOps.Op) : Pattern :=
  (ArrayOps.start op).replace (fun i => if i == 4 then ArrayOps.head ``Array.toList else .hole i)

def check (c : Context) (name : Name) (op : ArrayOps.Op) : Bool :=
  ArrayOps.check c.model op && ArrayOps.toList c.model &&
    decide (Derive.run c.env c.limit [] (source name op) = some (.ctor ``Array.mk [field op]))

variable {c : Context} {P : ValueRep c} {s : Store} {op : ArrayOps.Op}
  {name : Name} {xs : Array Value} {a t b z h : Spec.Term} {x : Value} {i : Nat}

theorem wrap (ok : check c name op) {σ : Nat → Spec.Term} (cl : ∀ i, Closed (σ i))
    (list : Spine c.model (fun x u => P.holds (x,s) u) xs.toList none (fill σ (field op))) :
    (ArrayRep P).holds (.array xs, s) (fill σ (source name op)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have bounded : (field op).bounded 0 := by cases op <;> rfl
  refine ⟨[fill σ (field op)], .of_gives ?_, xs, _, rfl, rfl, fill_closed cl bounded, list⟩
  exact run_ok cl (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩

abbrev view (a t : Spec.Term) : Spec.Term := .app (.app (.const ``Array.toList 1) a) t

theorem project (ok : ArrayOps.toList c.model) (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs, s) t) :
    Spine c.model (fun x u => P.holds (x,s) u) xs.toList none (view a t) := by
  obtain ⟨ts, ret, ys, u, eq, rfl, _, spine⟩ := base
  cases eq
  exact spine.lift (ArrayOps.projection ok ca ct ret.gives)

theorem replicate (ok : check c ``Array.replicate .replicate)
    (ca : Closed a) (cb : Closed b) (cz : Closed z)
    (count : Returns c b [] (.nat i)) (small : numBytes i ≤ c.limit)
    (item : P.holds (x,s) z) :
    (ArrayRep P).holds (.array (.replicate i x),s) (apps (.const ``Array.replicate 1) [a,b,z]) := by
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1
  obtain ⟨p, bd, eq, inv, _⟩ := ArrayOps.checked valid
  apply wrap ok (σ := slots a a b z a) (ArrayOps.slots_default ca cb cz ca)
  rw [Array.toList_replicate]
  exact Spine.replicate ca cb cz item count.gives small bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)

theorem setField (ok : ArrayOps.check c.model .set) (proj : ArrayOps.toList c.model)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (index : Returns c b [] (.nat i)) (bound : i < xs.size) (item : P.holds (x,s) z) :
    Spine c.model (fun x u => P.holds (x,s) u) (xs.setIfInBounds i x).toList none
      (fill (slots a a b z t) (field .set)) := by
  have sp := project proj ca ct base
  obtain ⟨p, bd, eq, inv, _⟩ := ArrayOps.checked ok
  have cv : Closed (view a t) := fun y d => by simp [view, Spec.subst, ca y d, ct y d]
  rw [Array.toList_setIfInBounds]
  exact sp.setAux ca cv cb cz item index.gives (by simpa) bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)

theorem set (ok : check c ``Array.set .set)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z) (ch : Closed h)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (index : Returns c b [] (.nat i)) (bound : i < xs.size) (item : P.holds (x,s) z) :
    (ArrayRep P).holds (.array (xs.setIfInBounds i x),s) (apps (.const ``Array.set 1) [a,t,b,z,h]) := by
  apply wrap ok (σ := slots a a b z t h) (slots_closed ca ca cb cz ct ch (fun _ _ => rfl))
  simp only [check, Bool.and_eq_true] at ok
  exact setField ok.1.1 ok.1.2 ca ct cb cz base index bound item

theorem pushField (ok : check c ``Array.push .push) (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (item : P.holds (x,s) z) :
    Spine c.model (fun x u => P.holds (x,s) u) (xs.push x).toList none
      (fill (slots a a a z t) (field .push)) := by
  simp only [check, Bool.and_eq_true] at ok
  have sp := project ok.1.2 ca ct base
  obtain ⟨p, bd, eq, inv, hn⟩ := ArrayOps.checked ok.1.1
  have cv : Closed (view a t) := fun y d => by simp [view, Spec.subst, ca y d, ct y d]
  rw [Array.toList_push]
  exact sp.pushAux ca cv cz item (hn rfl) bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)

theorem push (ok : check c ``Array.push .push) (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (item : P.holds (x,s) z) :
    (ArrayRep P).holds (.array (xs.push x),s) (apps (.const ``Array.push 1) [a,t,z]) := by
  apply wrap ok (σ := slots a a a z t) (ArrayOps.slots_default ca ca cz ct)
  exact pushField ok ca ct cz base item

theorem pop (ok : check c ``Array.pop .pop) (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t) :
    (ArrayRep P).holds (.array xs.pop,s) (apps (.const ``Array.pop 1) [a,t]) := by
  apply wrap ok (σ := slots a a a a t) (ArrayOps.slots_default ca ca ca ct)
  simp only [check, Bool.and_eq_true] at ok
  have sp := project ok.1.2 ca ct base
  obtain ⟨p, bd, eq, inv, _⟩ := ArrayOps.checked ok.1.1
  have cv : Closed (view a t) := fun y d => by simp [view, Spec.subst, ca y d, ct y d]
  rw [Array.toList_pop]
  exact sp.popAux ca cv bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)

theorem linked {f : Prim} {args : Array Value} {v : Value}
    (link : builtin? name = some f)
    (computed : (builtin? name).map (fun op => op.run args) = some v) : f.run args = v := by
  rw [link] at computed
  exact Option.some.inj computed

variable {f : Prim}

theorem runReplicate (link : builtin? ``Array.replicate = some f)
    (ok : check c ``Array.replicate .replicate) (ca : Closed a) (cb : Closed b) (cz : Closed z)
    (count : Returns c b [] (.nat i)) (small : numBytes i ≤ c.limit)
    (item : P.holds (x,s) z) (bound : i ≤ maxItems) :
    (ArrayRep P).holds (f.run #[.erased, .nat i, x], s)
      (apps (.const ``Array.replicate 1) [a,b,z]) := by
  have eq : f.run #[.erased, .nat i, x] =
      (if i ≤ maxItems then .array (.replicate i x) else .stuck ``Array.replicate) :=
    linked link rfl
  rw [eq, ite_eq_left bound]
  exact replicate ok ca cb cz count small item

theorem runSet_eq (link : builtin? ``Array.set = some f) :
    f.run #[.erased, .array xs, .nat i, x, .erased] =
      (if i < xs.size then .array (xs.setIfInBounds i x) else .stuck ``Array.set) := linked link rfl

theorem runSet (link : builtin? ``Array.set = some f)
    (ok : check c ``Array.set .set) (ca : Closed a) (ct : Closed t)
    (cb : Closed b) (cz : Closed z) (ch : Closed h)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (index : Returns c b [] (.nat i)) (bound : i < xs.size) (item : P.holds (x,s) z) :
    (ArrayRep P).holds (f.run #[.erased, .array xs, .nat i, x, .erased],s)
      (apps (.const ``Array.set 1) [a,t,b,z,h]) := by
  rw [runSet_eq link, ite_eq_left bound]
  exact set ok ca ct cb cz ch base index bound item

theorem runPush (link : builtin? ``Array.push = some f)
    (ok : check c ``Array.push .push) (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (item : P.holds (x,s) z)
    (bound : xs.size < maxItems) :
    (ArrayRep P).holds (f.run #[.erased, .array xs, x],s)
      (apps (.const ``Array.push 1) [a,t,z]) := by
  have eq : f.run #[.erased, .array xs, x] =
      (if xs.size < maxItems then .array (xs.push x) else .stuck ``Array.push) := linked link rfl
  rw [eq, ite_eq_left bound]
  exact push ok ca ct cz base item

theorem runPop (link : builtin? ``Array.pop = some f)
    (ok : check c ``Array.pop .pop) (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t) :
    (ArrayRep P).holds (f.run #[.erased, .array xs],s)
      (apps (.const ``Array.pop 1) [a,t]) := by
  have eq : f.run #[.erased, .array xs] = .array xs.pop := linked link rfl
  rw [eq]
  exact pop ok ca ct base

def sizeBody := Spec.Term.lam (.lam (.app (.app (.const ``List.length 1) (.var 1))
  (view (.var 1) (.var 0))))

def sizeShape : Spec.Term → Bool
  | .lam (.lam (.app (.app (.const ``List.length 1) (.var 1))
      (.app (.app (.const ``Array.toList 1) (.var 1)) (.var 0)))) => true
  | _ => false

theorem sizeShape_ok {u : Spec.Term} (h : sizeShape u) : u = sizeBody := by
  unfold sizeShape at h
  split at h
  · rfl
  · contradiction

def checkSize (c : Context) : Bool :=
  match c.env.find? ``Array.size with
  | some (.defnInfo d) =>
    d.safety == .safe && d.levelParams.length == 1 && sizeShape (Spec.term d.value) &&
    ArrayOps.toList c.model &&
    decide (Loop.detect? c.env c.limit ``List.length 1 = some .length)
  | _ => false

theorem runSize (link : builtin? ``Array.size = some f) (ok : checkSize c)
    (ca : Closed a) (ct : Closed t) (base : (ArrayRep P).holds (.array xs,s) t)
    (bound : numBytes xs.size ≤ c.limit) :
    ∃ n, f.run #[.erased, .array xs] = .nat n ∧
      Returns c (apps (.const ``Array.size 1) [a,t]) [] (.nat n) := by
  refine ⟨xs.size, linked link rfl, ?_⟩
  unfold checkSize at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨safe, arity⟩, shape⟩, proj⟩, detect⟩ := ok
  have sp := project proj ca ct base
  have cv : Closed (view a t) := fun y d => by simp [view, Spec.subst, ca y d, ct y d]
  obtain ⟨_, p, spec, hn, hs, _⟩ := Soundness.detect_ok (ctx := c.model) detect
  have len := sp.lengthAux ca cv (by simpa using bound) spec hn hs (by intro _ _; rfl)
  have lengthReturns : Returns c (apps (.const ``List.length 1) [a,view a t]) [] (.nat xs.size) :=
    .of_gives (by rw [Array.length_toList] at len; exact len)
  apply (Returns.apps_iff _).mpr
  have safety : d.safety = .safe := by
    cases he : d.safety <;> rw [he] at safe <;> first | rfl | contradiction
  apply Reduces.delta (defn := d) (by rfl) hd arity safety
  rw [sizeShape_ok shape]
  obtain ⟨k, hk⟩ := lengthReturns
  refine ⟨k+2, ?_⟩
  change Spec.eval c.env c.limit k (apps (.const ``List.length 1)
    [Spec.subst a t 0, view (Spec.subst a t 0) t]) [] = _
  rw [ca t 0]
  exact hk

end Lean.Kernel.VM.Refinement.ArrayEdit
