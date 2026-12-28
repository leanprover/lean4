/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.Nbe
import Init.ByCases
import Init.Data.Array.Bootstrap
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Init.System.ST
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.CompilerProofs
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs

/-!
Correctness of the optimized evaluator in `Lean.Kernel.Nbe`.

`run_eq` relates the explicit-stack machine to the recursive evaluator `Machine.eval`.
`Fast.execute_correct` proves that the optimized machine preserves its results,
including remaining fuel and cache contents. The exported evaluator can also
stop early when the kernel's resource checks fail.
-/

namespace Lean.Kernel.Nbe

open Machine hiding evalBool

abbrev Stack := List (Key × Hint × (Value → Action))

-- A single machine step with the pending continuations made explicit.
def run (ctx : Context) : Nat → Action → Stack → Heap → Result
  | 0, _, _, _ => none
  | fuel+1, a, ks, cache =>
    match a with
    | .stuck => none
    | .done v => match ks with
      | [] => some (v, fuel, cache)
      | (key, p, k) :: ks => run ctx fuel (k v) ks (cache.write (place key p cache.next v) v)
    | .eval c args => run ctx fuel (step ctx cache.cells c args) ks cache
    | .delay c k => run ctx fuel (k (.shared cache.next c)) ks cache.advance
    | .force c k =>
      let c := c.forDemand ctx
      run ctx fuel (.eval c []) ((c.key, c.hint, k) :: ks) cache

def resume (ctx : Context) (ks : Stack) : Result → Result
  | none => none
  | some (v, n, cache) => match ks with
    | [] => some (v, n, cache)
    | (key, p, k) :: ks => run ctx n (k v) ks (cache.write (place key p cache.next v) v)

theorem run_eq (ctx : Context) (n : Nat) (a : Action) (ks : Stack) (cache : Heap) :
    run ctx n a ks cache = resume ctx ks (Machine.eval ctx n a cache) := by
  induction n using Nat.strongRecOn generalizing a ks cache with
  | ind n ih =>
    cases n with
    | zero => (rw [Machine.eval]; rfl)
    | succ n =>
      cases a with
      | stuck => (rw [Machine.eval]; rfl)
      | done v => cases ks <;> (rw [Machine.eval]; rfl)
      | eval c args =>
        rw [Machine.eval]
        exact ih n (Nat.lt_succ_self _) (step ctx cache.cells c args) ks cache
      | delay c k =>
        rw [Machine.eval]
        exact ih n (Nat.lt_succ_self _) (k (.shared cache.next c)) ks cache.advance
      | force c k =>
        change run ctx n (.eval (c.forDemand ctx) []) (((c.forDemand ctx).key, (c.forDemand ctx).hint, k) :: ks) cache = _
        rw [Machine.eval, ih n (Nat.lt_succ_self _)]
        dsimp only
        cases h : Machine.eval ctx n (.eval (c.forDemand ctx) []) cache with
        | none => rfl
        | some p =>
          obtain ⟨v, left, cache'⟩ := p
          have hle := Machine.eval_le ctx h
          simp only [resume, dite_eq_left hle]
          exact ih left (Nat.lt_succ_of_le hle) _ _ _

namespace Fast

theorem extend_eq (locals : Array Closure) (x : Closure) :
    extend locals x = locals.push x := by
  simp [extend]
  intro h
  simp [h]

def Target.run (t : Target) (ctx : Context) (n : Nat) (ks : Stack) (cache : Heap) : Result :=
  match t with
  | .next a => Nbe.run ctx n a ks cache
  | .jump cost a => Nbe.run ctx (n - cost) a ks cache

theorem advance_eq (ctx : Context) (a : Action) (n : Nat) (ks : Stack) (cache : Heap) :
    (advance a).run ctx n ks cache = run ctx n a ks cache := by
  unfold advance
  split
  · match n with
    | 0 | 1 | 2 | _+3 => rfl
  · rfl

theorem target_eq {ctx : Context} (code : Code ctx) (args : Args) (n : Nat) (ks : Stack)
    (cache : Heap) :
    (target code args).run ctx n ks cache = run ctx n (code.run args) ks cache := by
  unfold target
  split
  · rename_i e p c hp
    simp only [Target.run, Code.run, projection_eq ctx 16 e #[] args p hp c]
    cases n <;> rfl
  · exact advance_eq ..

theorem spill_eq (pending : Array Closure) (args : Args) :
    spill pending args = pending.toList.reverse ++ args := by
  unfold spill
  erw [Array.foldl_cons_eq_append (f := id) rfl]
  simp

theorem spill_isEmpty (pending : Array Closure) (args : Args) :
    (spill pending args).isEmpty = (pending.isEmpty && args.isEmpty) := by
  rw [Bool.eq_iff_iff]
  simp [spill_eq, Array.isEmpty]

theorem spill_push (pending : Array Closure) (x : Closure) (args : Args) :
    spill (pending.push x) args = x :: spill pending args := by
  simp [spill_eq]

theorem spill_pop (pending : Array Closure) (args : Args) (h : 0 < pending.size) :
    spill pending args = pending.back :: spill pending.pop args := by
  obtain ⟨xs, x, rfl⟩ := Array.exists_push_of_size_pos h
  simp [spill_push, Array.back]

theorem spill_fields (pending : Array Closure) (params fields : Nat)
    (h : pending.size = params + fields) :
    pending.foldl (fun xs x => x :: xs) [] 0 fields = (spill pending []).drop params := by
  erw [Array.foldl_eq_foldl_extract, Array.foldl_cons_eq_append (f := id) rfl]
  simp [spill_eq, List.drop_reverse, h]

def Transfer.run (t : Transfer) (ctx : Context) (n : Nat) (ks : Stack) (cache : Heap) : Result :=
  match t with
  | .stop cost a => Nbe.run ctx (n-cost) a ks cache
  | .enter extra e xs pending args =>
    Nbe.run ctx (n-1-extra) (Machine.enter ctx e xs (spill pending args)) ks cache

theorem transfer_eq (t : Target) (ctx : Context) (n : Nat) (ks : Stack) (cache : Heap) :
    (transfer t).run ctx n ks cache = t.run ctx n ks cache := by
  unfold transfer
  split <;> try rfl
  cases n <;> rfl

theorem telescope_ge (e : Expr) (n : Nat) : n ≤ (telescope e n).1 := by
  cases e <;> try exact Nat.le_refl _
  case lam _ _ body _ => exact Nat.le_trans (Nat.le_succ _) (telescope_ge body _)
termination_by sizeOf e
decreasing_by simp; omega

theorem enter_telescope (ctx : Context) (e : Expr) (arity : Nat) (locals : Array Closure)
    (xs args : Args) (body : Expr) (h : telescope e arity = (arity + xs.length, body)) :
    enter ctx e locals (xs ++ args) = enter ctx body (locals ++ xs.toArray) args := by
  induction xs generalizing e arity locals with
  | nil =>
    cases e <;> simp [telescope] at h <;> try simp [← h]
    case lam _ _ f _ =>
      have hn := telescope_ge f (arity+1)
      rw [h] at hn
      exact False.elim (Nat.not_succ_le_self _ hn)
  | cons x xs ih =>
    cases e <;> simp [telescope] at h
    case lam b t f bi =>
      rw [List.cons_append, enter]
      rw [ih f (arity+1) (locals.push x) (by rwa [Nat.add_right_comm])]
      congr 1
      apply Array.toList_inj.mp
      simp

theorem beta_skip (e body : Expr) (locals : Array Closure) (xs args : Args)
    (h : skipBinders e xs.length = some body) :
    beta e locals (xs ++ args) = beta body (locals ++ xs.toArray) args := by
  induction xs generalizing e locals with
  | nil =>
    simp [skipBinders] at h
    simp [h]
  | cons x xs ih =>
    cases e <;> try contradiction
    case lam _ _ f _ =>
      rw [List.cons_append, beta, ih f (locals.push x) h]
      congr 1
      apply Array.toList_inj.mp
      simp

theorem trailing_eq (pending : Array Closure) (used : Nat) (args : Args)
    (h : used ≤ pending.size) :
    trailing pending used args = (spill pending args).drop used := by
  have hl : used ≤ pending.toList.reverse.length := by simpa
  unfold trailing
  split
  · rename_i he
    simp [spill_eq, beq_iff_eq.mp he]
  · erw [Array.foldl_eq_foldl_extract, Array.foldl_cons_eq_append (f := id) rfl]
    rw [spill_eq, List.drop_append_of_le_length hl]
    simp [List.drop_reverse]

theorem spill_major (pending : Array Closure) (args : Args) (idx : Nat)
    (h : idx < pending.size) :
    (spill pending args).drop idx =
      pending[pending.size - (idx+1)] :: trailing pending (idx+1) args := by
  have hl : idx < pending.toList.reverse.length := by simpa
  rw [trailing_eq pending _ _ h, List.drop_eq_getElem_cons (by simp [spill_eq]; omega)]
  simp [spill_eq, List.getElem_append_left hl, List.getElem_reverse, Nat.sub_sub, Nat.add_comm 1 idx]

theorem spill_take (pending : Array Closure) (args : Args) (n : Nat) (h : n ≤ pending.size) :
    (spill pending args).take n = (pending.reverse.shrink n).toList := by
  rw [spill_eq, List.take_append_of_le_length (by simpa)]
  simp

theorem bindSpine_eq (pending : Array Closure) (args extra : Args) (idx : Nat)
    (h : idx ≤ pending.size) (e : Expr) (fields : Args) :
    bindSpine pending extra idx e fields =
      bindRule e idx (spill pending args) fields extra := by
  unfold bindSpine
  split
  · rw [← bindRule_eq]
    unfold bindRule
    rw [spill_take _ _ _ h, spill_take _ _ _ h]
  · rename_i body he
    rw [bindRule, spill_take _ _ _ h, List.append_assoc,
      beta_skip e body _ _ _ (by simpa [Array.size_shrink, Nat.min_eq_left h] using he)]
    rw [Array.toArray_toList (xs := pending.reverse.shrink idx)]
    cases extra <;> simp

theorem runRule_eq (r : RecursorVal) (ind : InductiveVal) (rules : Builtin.Index RecursorRule)
    (pending : Array Closure)
    (args extra : Args) (idx : Nat) (h : idx ≤ pending.size) (hi : r.getFirstIndexIdx = idx) :
    runRule r ind rules pending extra = selectWith (rules.get? RecursorRule.ctor) ind (fun e fields =>
      bindRule e r.getFirstIndexIdx (spill pending args) fields extra) := by
  funext v
  unfold runRule
  rw [hi]
  exact congrArg (fun k => selectWith (rules.get? RecursorRule.ctor) ind k v) (funext fun e =>
    funext fun fields => bindSpine_eq pending args extra idx h e fields)

theorem gather_eq (pending : Array Closure) (args : Args) :
    gather pending args = (spill pending args).reverse.toArray := by
  apply Array.toList_inj.mp
  simp [gather, spill_eq]

theorem invoke_eq {ctx : Context} (code : Code ctx) (pending : Array Closure)
    (args : Args) (n : Nat) (ks : Stack) (cache : Heap) :
    (invoke code pending args).run ctx n ks cache =
      run ctx n (code.run (spill pending args)) ks cache := by
  unfold invoke
  split
  · rename_i plans
    split
    · rename_i h
      have ⟨len, hargs⟩ := h
      obtain ⟨xs, a, rfl⟩ := Array.exists_push_of_size_pos (xs := pending) (by omega)
      simp only [Array.size_push] at len
      obtain ⟨ys, b, rfl⟩ := Array.exists_push_of_size_pos (xs := xs) (by omega)
      simp only [Array.size_push] at len
      obtain rfl := Array.eq_empty_of_size_eq_zero (xs := ys) (by omega)
      obtain rfl := List.isEmpty_iff.mp hargs
      simp [spill_eq, Code.run, Scalar.test, Transfer.run]
    · rfl
  · rename_i checked op
    split
    · rename_i h
      have ⟨len, hargs⟩ := h
      obtain ⟨xs, a, rfl⟩ := Array.exists_push_of_size_pos (xs := pending) (by omega)
      simp only [Array.size_push] at len
      obtain ⟨ys, b, rfl⟩ := Array.exists_push_of_size_pos (xs := xs) (by omega)
      simp only [Array.size_push] at len
      obtain rfl := Array.eq_empty_of_size_eq_zero (xs := ys) (by omega)
      obtain rfl := List.isEmpty_iff.mp hargs
      simp [spill_eq, Code.run, binary, Transfer.run]
    · rfl
  · rename_i f arity body ok
    split
    · rename_i h
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Transfer.run, Code.run, Nat.succ_sub_one, Nat.sub_zero]
        rw [run]
        simp only [step, stepWith, trailing_eq _ _ _ h, Array.emptyWithCapacity_eq]
        have he : arity ≤ (spill pending args).length := by simp [spill_eq]; omega
        conv => rhs; rw [← List.take_append_drop arity (spill pending args)]
        rw [enter_telescope ctx f 0 _ _ _ body (by simpa [List.length_take, Nat.min_eq_left he] using ok),
          spill_take _ _ _ h, Array.toArray_toList (xs := pending.reverse.shrink arity)]
        simp [spill_eq]
    · cases n <;> rfl
  · rename_i e plan
    split
    · rename_i h
      have ha := beq_iff_eq.mp h
      simp only [Transfer.run, Code.run, Builtin.Plan.run, spill_eq, ha, List.length_append,
        List.length_reverse, Array.length_toList, Nat.le_add_right, ↓reduceIte, Nat.sub_zero]
      rw [← show pending.toList.reverse.length = pending.size by simp,
        List.take_left, List.drop_left, List.reverse_reverse, Array.toArray_toList]
    · split
      · rename_i h
        have ha : plan.arity = (spill pending args).length := by simpa [spill_eq] using beq_iff_eq.mp h
        simp [Transfer.run, Code.run, Builtin.Plan.run, ha, gather_eq]
      · rw [transfer_eq, target_eq]
  · cases n <;> rfl
  · rename_i r ind idx rules
    split
    · rename_i h
      simp only
      rw [runRule_eq r ind rules pending args _ idx (Nat.le_of_lt h.1) h.2]
      simp only [Transfer.run, Code.run, spill_major pending args idx h.1, Nat.sub_zero]
    · rfl
  · rename_i e p c ok
    split
    · rename_i h
      rw [← target_eq]
      simp only [target, Target.run, Transfer.run, Projection.apply, spill_major pending args p.skip h]
    · rw [transfer_eq, target_eq]
  · rename_i name params fields
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      rw [spill_fields pending params fields h]
      simp [Code.run, Transfer.run, spill_eq, h]
    · rfl
  · rw [transfer_eq, target_eq]

theorem forward_eq (c : Closure) (pending : Array Closure) (args : Args) (ctx : Context)
    (n : Nat) (ks : Stack) (cache : Heap) :
    (forward c pending args).run ctx n ks cache =
      run ctx n (applyClosure c (spill pending args)) ks cache := by
  unfold forward
  split
  · cases n <;> rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Array.isEmpty_iff, List.isEmpty_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rename_i h
      cases he : spill pending args with
      | nil =>
        simp [spill_eq] at he
        simp [he] at h
      | cons x xs =>
        simp only [Transfer.run, he]
        match n with
        | 0 | 1 | _+2 => rfl
  · rfl

theorem head_eq (ctx : Context) (table : Table ctx) (e : Expr) (locals pending : Array Closure)
    (args : Args) (n : Nat) (ks : Stack) (cache : Heap) :
    (head ctx table e locals pending args).1.run ctx n ks cache =
      run ctx n (enter ctx e locals (spill pending args)) ks cache := by
  cases e with
  | const name us => simp only [head, invoke_eq, resolve_eq, enter]
  | bvar i =>
    simp only [head, enter]
    cases local? locals i <;> simp only [forward_eq] <;> rfl
  | _ => rfl

theorem capture_eq (fn : Option Expr) (e : Expr) (locals : Array Closure) (key : Nat) :
    capture fn e locals key =
      if delayArg fn e (close e locals) then (true, .shared key (close e locals))
      else (false, close e locals) := by
  cases fn <;> cases e <;> rfl

theorem dispatchSpine_eq (ctx : Context) (table : Table ctx) {limit : Nat}
    (e : Expr) (locals pending : Array Closure) (args : Args) (n : Nat) (h : n ≤ limit)
    (ks : Stack) (cache : Heap) :
    let b := dispatchSpine ctx table e locals pending args n cache.next h
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (enter ctx e locals (spill pending args)) ks cache := by
  rw [dispatchSpine.eq_def]
  cases e with
  | app f a =>
    simp only [enter, spill_isEmpty]
    cases shareApp? (.app f a) locals (pending.isEmpty && args.isEmpty)
    case some => rfl
    simp only [bindAppArg, capture_eq]
    split <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split
      · rfl
      cases n with
      | zero => rfl
      | succ n =>
        rw [run, ← spill_push]
        exact dispatchSpine_eq ctx table f _ _ _ n (Nat.le_of_succ_le h) ks cache.advance
    · rw [← spill_push]
      exact dispatchSpine_eq ctx table f _ _ _ n h ks cache
  | letE _ _ v b _ =>
    have hcap : capture none v locals cache.next =
        if delays (close v locals) then (true, .shared cache.next (close v locals))
        else (false, close v locals) := capture_eq ..
    simp only [enter, bindArg, hcap]
    split <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split
      · rfl
      cases n with
      | zero => rfl
      | succ n =>
        simp only [extend_eq]
        exact dispatchSpine_eq ctx table b _ _ _ n (Nat.le_of_succ_le h) ks cache.advance
    · simp only [extend_eq]
      exact dispatchSpine_eq ctx table b _ _ _ n h ks cache
  | lam _ _ b _ =>
    simp only
    split
    · rename_i hp
      rw [spill_pop _ _ hp]
      simp only [enter, extend_eq]
      exact dispatchSpine_eq ctx table b _ _ _ n h ks cache
    · rename_i hp
      have he : pending = #[] := by simp_all
      subst pending
      cases args with
      | nil => rfl
      | cons x xs =>
        simp only [extend_eq]
        exact dispatchSpine_eq ctx table b _ #[] xs n h ks cache
  | mdata _ b => exact dispatchSpine_eq ctx table b _ _ _ n h ks cache
  | _ =>
    try simp only
    split
    · rfl
    rw [← head_eq ctx table]
    try simp only
    generalize (head ctx table _ locals pending args).1 = t
    cases t with
    | stop => rfl
    | enter extra f xs stack ys =>
      cases n with
      | zero => simp [Transfer.run, run]
      | succ n =>
        exact dispatchSpine_eq ctx _ f xs stack ys (n-extra)
          (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_succ_le h)) ks cache
termination_by (n, sizeOf e)
decreasing_by
  all_goals simp_wf <;> first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem dispatch_eq (ctx : Context) (table : Table ctx) {limit : Nat}
    (e : Expr) (locals : Array Closure) (args : Args) (n : Nat) (h : n ≤ limit)
    (ks : Stack) (cache : Heap) :
    let b := dispatch ctx table e locals args n cache.next h
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (enter ctx e locals args) ks cache :=
  dispatchSpine_eq ctx table e locals #[] args n h ks cache

def Frames.toStack : Frames → Stack
  | .nil => []
  | .fresh i p k rest => (.fresh i, p, k) :: rest.toStack
  | .other key p k rest => (key, p, k) :: rest.toStack

theorem Frames.toStack_push (key : Key) (p : Hint) (k : Value → Action) (ks : Frames) :
    (Frames.push key p k ks).toStack = (key, p, k) :: ks.toStack := by
  cases key <;> rfl

-- Expand the allocated prefix to the abstract machine's fixed-size cache.
def expand (size : Nat) (xs : Cache) : Cache :=
  xs ++ Array.replicate (size - xs.size) .empty

theorem size_expand (size : Nat) (xs : Cache) : (expand size xs).size = max size xs.size := by
  simp [expand]
  omega

theorem expand_init (size : Nat) :
    expand size (initial size) = Array.replicate size .empty := by
  simp only [initial, expand, Array.size_replicate, Array.replicate_append_replicate,
    Nat.add_sub_of_le (Nat.min_le_left ..)]

theorem read_eq (size : Nat) (xs : Cache) :
    read size xs = lookup (expand size xs) := by
  funext key
  unfold read lookup
  rw [size_expand]
  generalize slot (max size xs.size) key = i
  simp only [expand, Array.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt h), Array.getElem?_replicate]
    split <;> rfl

theorem fill_eq (xs : Cache) (n : Nat) : fill xs n = xs ++ Array.replicate n .empty := by
  induction n generalizing xs with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill, ih, Array.replicate_succ', ← Array.append_assoc, Array.push_eq_append]

theorem size_grow (size : Nat) (xs : Cache) (i : Nat) :
    (grow size xs i).size = max (min size (max (i+1) (2 * xs.size))) xs.size := by
  rw [grow, fill_eq]
  exact size_expand _ _

theorem expand_grow (size : Nat) (xs : Cache) (i : Nat) :
    expand size (grow size xs i) = expand size xs := by
  simp only [grow, fill_eq, expand, Array.size_append, Array.size_replicate, Array.append_assoc,
    Array.replicate_append_replicate]
  congr 2
  omega

theorem expand_set (size : Nat) (xs : Cache) (i : Nat) (v : Value) (h : i < xs.size) :
    expand size (xs.set i v) = (expand size xs).setIfInBounds i v := by
  simp only [expand, Array.size_set, Array.setIfInBounds_append_left h]
  simp [Array.setIfInBounds, h]

theorem store_eq (size : Nat) (xs : Cache) (key : Key) (v : Value) :
    expand size (store size xs key v) = save (expand size xs) key v := by
  simp only [store, save, size_expand]
  split
  · rfl
  · split
    · exact expand_set ..
    · rename_i h
      by_cases hs : 0 < max size xs.size
      · have hi := slot_lt key hs
        generalize slot (max size xs.size) key = i at *
        have hg : i < (grow size xs i).size := by rw [size_grow]; omega
        rw [Array.setIfInBounds, dite_eq_left hg, expand_set, expand_grow]
      · have hsize : size = 0 := by omega
        have hx : xs = #[] := by simpa using show xs.size = 0 by omega
        subst size xs
        rfl

attribute [local instance 5] instDecidableEqOfLawfulBEq in
theorem save_hit {cache : Cache} {key : Key} {v : Value} (h : lookup cache key = some v) :
    save cache key v = cache := by
  unfold lookup at h
  cases hget : cache[slot cache.size key]? with
  | none => simp [hget, Bind.bind, Option.bind] at h
  | some entry =>
    have he : entry = Value.entry cache.size key v := by
      simp only [hget, Bind.bind, Option.bind] at h
      exact Value.entry_get h
    subst entry
    obtain ⟨hi, hentry⟩ := Array.getElem?_eq_some_iff.mp hget
    simp [save, Array.setIfInBounds, hi, ← hentry]

theorem storeBinding_eq (size : Nat) (xs : Cache) (i : Nat) (p : Hint) (next : Nat) (v : Value) :
    expand size (storeBinding size xs i p next v) =
      save (expand size xs) (place (.fresh i) p next v) v := by
  rw [← store_eq]
  simp only [storeBinding, place, inline]
  split <;> rfl

theorem storeHit_eq {size : Nat} {xs : Cache} {key : Key} {v : Value} (p : Hint) (next : Nat)
    (h : probeKey (lookup (expand size xs)) key = some v) :
    expand size (storeHit size xs (refreshIndex key) p next v) = save (expand size xs) (place key p next v) v := by
  cases key with
  | fresh i =>
    by_cases hi : i < initialSlots
    · simp [probeKey, hi] at h
      simp [refreshIndex, storeHit, hi, place, save_hit h]
    · simp only [refreshIndex, storeHit, hi, ↓reduceIte, storeBinding_eq]
  | _ => exact (save_hit h).symm

def expandResult (size : Nat) : Result → Result
  | none => none
  | some (v, fuel, xs) => some (v, fuel, ⟨expand size xs.cells, xs.next⟩)

theorem observe_expand (size : Nat) (r : Result) :
    observe (expandResult size r) = observe r := by
  match r with
  | none => rfl
  | some (v, fuel, xs) => rfl

theorem resumeThunk_eq (ctx : Context) (table : Table ctx) (e : Expr)
    (locals : Array Closure) (args : Args) (n : Nat) (ks : Stack) (cache : Heap) :
    let b := resumeThunk ctx table e locals args n cache.next
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (.eval (.mk e locals) args) ks cache := by
  cases n with
  | zero => rfl
  | succ n => exact dispatch_eq ctx table e locals args n (Nat.le_succ n) ks cache

theorem readKey_eq (size : Nat) (xs : Cache) (key : Key) :
    readKey size xs key = probeKey (read size xs) key := by
  cases key <;> rfl

theorem probe_eq (size : Nat) (cache : Cache) (id : Nat) (e : Expr) (locals : Array Closure)
    (k : Value → Action) (ks : Frames) :
    probe size cache id e locals k ks =
      let key := bindingKey id e locals
      match probeKey (read size cache) key with
      | none => Probe.miss (Frames.push key (hint e) k ks)
      | some v => Probe.hit v (refreshIndex key) := by
  have eq (k : Key → Probe) :
      withBindingKey id e locals k = k (bindingKey id e locals) := by
    unfold bindingKey withBindingKey
    repeat' first | rfl | split
  simp only [probe, eq, probe.apply, readKey_eq]
  cases probeKey (read size cache) (bindingKey id e locals) <;> rfl

theorem fetch_eq (ctx : Context) (table : Table ctx) (size : Nat) (xs : Cache)
    (key : Nat) (e : Expr) (locals : Array Closure) (args : Args) (n : Nat)
    (ks : Stack) (cache : Heap) :
    let b := fetch ctx table size xs key e locals args n cache.next
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (stepWith ctx (read size xs) (.thunk key e locals) args) ks cache := by
  cases args with
  | nil =>
    simp only [fetch, readKey_eq, stepWith, List.isEmpty_nil, ↓reduceIte]
    cases probeKey (read size xs) (bindingKey key e locals) with
    | none => exact resumeThunk_eq ..
    | some => rfl
  | cons => exact resumeThunk_eq ..

theorem demandCode_eq {ctx : Context} (table : Table ctx) (code : Code ctx)
    (n : Nat) (ks : Stack) (cache : Heap) :
    let b := demandCode table code n cache.next
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (code.run []) ks cache := by
  cases code <;> try rfl
  case ready e v h =>
    cases n with
    | zero => rfl
    | succ n =>
      change run ctx n (.done v) ks cache = run ctx n (enter ctx e #[] []) ks cache
      rw [h]

theorem demand_eq (ctx : Context) (table : Table ctx) (get : Key → Option Value)
    (c : Closure) (n : Nat) (ks : Stack) (cache : Heap) :
    let b := demand ctx table get c n cache.next
    run ctx b.left b.action ks ⟨cache.cells, b.next⟩ =
      run ctx n (stepWith ctx get c []) ks cache := by
  unfold demand
  split
  · simp only [demandCode_eq, resolve_eq, stepWith, enter]
  · exact dispatch_eq ctx table _ _ [] n (Nat.le_refl _) ks cache
  · rfl

end Fast

theorem Fast.executeFor_correct {α : Type} {m : Type → Type} [Monad m] (ctx : Context) (poll : Nat → m Bool)
    (fail : α) (finish : Table ctx → Result → m α)
    (pause : Nat → Action → Frames → Cache → Table ctx → Nat → m α)
    (size slack : Nat) (ok : m α → Result → Prop)
    (ret : ok (pure fail) none)
    (stop : ∀ f a ks c t i, f ≤ slack → ok (pause f a ks c t i)
      (run ctx f a ks.toStack ⟨expand size c, i⟩))
    (done : ∀ t r, ok (finish t r) (expandResult size r))
    (tick : ∀ n (next : m α) r, ok next r →
      ok (do
        unless ← poll n do return fail
        next) r)
    (count fuel : Nat) (a : Action) (ks : Frames) (cache : Cache) (table : Table ctx) (next : Nat)
    (h : fuel ≤ count + slack) :
    ok (executeFor ctx poll fail finish pause size count fuel a ks cache table next)
      (run ctx fuel a ks.toStack ⟨expand size cache, next⟩) := by
  induction count generalizing fuel a ks cache table next with
  | zero => exact stop _ _ _ _ _ _ (by simpa using h)
  | succ count ih =>
    rw [Nat.succ_add] at h
    cases fuel with
    | zero => exact ret
    | succ n =>
      have hn := Nat.le_of_succ_le_succ h
      unfold executeFor
      apply tick
      cases a with
      | stuck => exact ret
      | done v =>
        cases ks with
        | nil => exact done table (some (v, n, ⟨cache, next⟩))
        | fresh i p k ks =>
          have he := ih n (k v) ks (storeBinding size cache i p next v) table next hn
          rw [storeBinding_eq] at he
          exact he
        | other key p k ks =>
          have he := ih n (k v) ks (store size cache (place key p next v) v) table next hn
          rw [store_eq] at he
          exact he
      | delay c k => exact ih n (k (.shared next c)) ks cache table (next+1) hn
      | eval c args =>
        cases c with
        | mk e locals =>
          let b := dispatch ctx table e locals args n next (Nat.le_refl n)
          have he := dispatch_eq ctx table e locals args n (Nat.le_refl n) ks.toStack
            ⟨expand size cache, next⟩
          change ok _ (run ctx n (enter ctx e locals args) ks.toStack ⟨expand size cache, next⟩)
          rw [← he]
          exact ih b.left b.action ks cache b.table b.next (Nat.le_trans b.le hn)
        | thunk key e locals =>
          let b := fetch ctx table size cache key e locals args n next
          have he := fetch_eq ctx table size cache key e locals args n ks.toStack
            ⟨expand size cache, next⟩
          change ok _ (run ctx n (stepWith ctx (lookup (expand size cache)) _ _)
            ks.toStack ⟨expand size cache, next⟩)
          rw [← read_eq, ← he]
          exact ih b.left b.action ks cache b.table b.next (Nat.le_trans b.le hn)
        | _ =>
          simp only [read_eq]
          exact ih n _ ks cache table next hn
      | force c k =>
        cases n with
        | zero => exact ret
        | succ n =>
          have hn := Nat.le_of_succ_le hn
          change ok _ (run ctx n (stepWith ctx (lookup (expand size cache)) (c.forDemand ctx) [])
            (((c.forDemand ctx).key, (c.forDemand ctx).hint, k) :: ks.toStack) ⟨expand size cache, next⟩)
          simp only [read_eq]
          generalize c.forDemand ctx = c
          split
          · rename_i id e locals
            simp only [probe_eq, read_eq, stepWith, List.isEmpty_nil, ↓reduceIte, Closure.key,
              Closure.hint]
            generalize bindingKey id e locals = key
            cases hv : probeKey (lookup (expand size cache)) key with
            | none =>
              let b := resumeThunk ctx table e locals [] n next
              have he := resumeThunk_eq ctx table e locals [] n ((key, hint e, k) :: ks.toStack)
                ⟨expand size cache, next⟩
              simp only
              rw [← he]
              have hh := ih b.left b.action (.push key (hint e) k ks) cache b.table b.next
                (Nat.le_trans b.le hn)
              rw [Frames.toStack_push] at hh
              exact hh
            | some v =>
              cases n with
              | zero => exact ret
              | succ n =>
                have hh := ih n (k v) ks (storeHit size cache (refreshIndex key) (hint e) next v)
                  table next (Nat.le_of_succ_le hn)
                rw [storeHit_eq _ _ hv] at hh
                exact hh
          · rw [← demand_eq ctx table]
            simp only
            generalize demand ctx table (lookup (expand size cache)) c n next = b
            have hb := Nat.le_trans b.le hn
            cases ha : b.action with
            | done v =>
              cases hl : b.left with
              | zero => exact ret
              | succ m =>
                rw [hl] at hb
                have he := ih m (k v) ks (store size cache (place c.key c.hint b.next v) v)
                  b.table b.next (Nat.le_of_succ_le hb)
                rw [store_eq] at he
                exact he
            | _ =>
              rw [← Frames.toStack_push]
              exact ih b.left _ (.push c.key c.hint k ks) cache b.table b.next hb

theorem Fast.execute_correct {m : Type → Type} [Monad m] (ctx : Context) (poll : Nat → m Bool)
    (finish : Table ctx → Result → m Result) (size : Nat) (ok : m Result → Result → Prop)
    (ret : ∀ r, ok (pure r) (expandResult size r))
    (done : ∀ t r, ok (finish t r) (expandResult size r))
    (tick : ∀ n (next : m Result) r, ok next r →
      ok (do
        unless ← poll n do return none
        next) r)
    (count fuel : Nat) (a : Action) (ks : Frames) (cache : Cache) (table : Table ctx) (next : Nat)
    (h : fuel ≤ count) :
    ok (executeWith ctx poll finish size count fuel a ks cache table next)
      (run ctx fuel a ks.toStack ⟨expand size cache, next⟩) := by
  refine executeFor_correct ctx poll none finish (fun _ _ _ _ _ _ => pure none)
    size 0 ok (ret none) ?_ done tick count fuel a ks cache table next h
  intro f a ks c t i hf
  cases Nat.eq_zero_of_le_zero hf
  exact ret none

namespace Fast

def Slice.result {ctx : Context} : Slice ctx → LBool
  | .more fuel a ks cache _ next =>
    observe (run ctx fuel a ks.toStack ⟨expand kernelCacheSize cache, next⟩)
  | .done _ r => r

theorem slice_result {ctx : Context} (s : Slice ctx) (n : Nat) : (slice n s).result = s.result := by
  cases s with
  | done => rfl
  | more fuel a ks cache table next =>
    refine executeFor_correct (α := Slice ctx) (m := Id) ctx (fun _ => true) (.done #[] .undef)
      (fun t r => .done t (observe r)) Slice.more kernelCacheSize fuel
      (fun s r => s.result = observe r) rfl (fun _ _ _ _ _ _ _ => rfl)
      (fun _ r => (observe_expand kernelCacheSize r).symm) (fun _ _ _ h => h)
      n fuel a ks cache table next (by omega)

theorem reachable_result {ctx : Context} {e : Expr} {s : Slice ctx} (h : Reachable ctx e s)
    (hc : closed e) : s.result = Machine.evalBool ctx.env e kernelFuel ctx.maxBytes kernelCacheSize := by
  induction h with
  | start t =>
    simp only [first, Slice.result, Frames.toStack, expand_init, run_eq, Machine.evalBool, hc, ↓reduceIte]
    cases Machine.eval _ _ _ _ <;> rfl
  | step _ _ ih => rw [slice_result, ih]

theorem answer_result {ctx : Context} {e : Expr} (p : Progress ctx e) (hc : closed e)
    (hr : answer p ≠ .undef) :
    answer p = Machine.evalBool ctx.env e kernelFuel ctx.maxBytes kernelCacheSize := by
  rw [← reachable_result p.property hc]
  unfold answer at *
  cases h : p.val <;> simp_all [Slice.result]

end Fast

theorem Fast.execute_eq (ctx : Context) (n : Nat) (a : Action) (size : Nat) :
    expandResult size (execute (m := Id) ctx (fun _ => true) size n n a .nil
      (initial size) (emptyTable ctx) 1) = run ctx n a [] ⟨Array.replicate size .empty, 1⟩ := by
  rw [← expand_init size]
  exact execute_correct (m := Id) ctx (fun _ => true) (fun _ r => r) size (fun v r => expandResult size v = r)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) n n a .nil (initial size) (emptyTable ctx) 1 (Nat.le_refl n)

public theorem evalBool_eq_machine (env : Decls) (e : Expr) (fuel maxBytes : Nat)
    (cacheSize := 8192) :
    evalBool env e fuel maxBytes cacheSize = Machine.evalBool env e fuel maxBytes cacheSize := by
  unfold evalBool Machine.evalBool
  rw [← Fast.observe_expand cacheSize, Fast.execute_eq, run_eq]
  split
  · cases Machine.eval _ _ _ _ <;> rfl
  · rfl

theorem bind_val {α β} (x : BaseIO α) (f : α → BaseIO β) (s : ST.Internal.Void IO.RealWorld) :
    ((x >>= f) s).val = (f (x s).val (x s).state).val := rfl

theorem Fast.execute_refines (ctx : Context) (check : Nat → BaseIO Bool) (n : Nat) (a : Action)
    (size : Nat) (table : Table ctx) (finish : Table ctx → Result → BaseIO Result)
    (hf : ∀ t r s, (finish t r s).val = r) (s : ST.Internal.Void IO.RealWorld) :
    (executeWith ctx check finish size n n a .nil (initial size) table 1 s).val = none ∨
    expandResult size (executeWith ctx check finish size n n a .nil (initial size) table 1 s).val =
      run ctx n a [] ⟨Array.replicate size .empty, 1⟩ := by
  let ok := fun (x : BaseIO Result) (v : Result) =>
    ∀ s, (x s).val = none ∨ expandResult size (x s).val = v
  rw [← expand_init size]
  refine execute_correct ctx check finish size ok (fun _ _ => .inr rfl)
    (fun t r s => .inr (by rw [hf])) ?_ n n a .nil (initial size) table 1 (Nat.le_refl n) s
  intro i next r h s
  simp only [bind_val]
  cases (check i s).val with
  | false => exact .inl rfl
  | true => exact h (check i s).state

/-- Resource checks may cause the exported evaluator to decline a reduction. -/
theorem evalBoolWith_refines (env : Decls) (e : Expr) (maxBytes : USize) (check : Nat → BaseIO Bool)
    (s : ST.Internal.Void IO.RealWorld) :
    (evalBoolWith env e maxBytes check s).val = .undef ∨
    (evalBoolWith env e maxBytes check s).val =
      Machine.evalBool env e kernelFuel maxBytes.toNat kernelCacheSize := by
  rw [← evalBool_eq_machine env e kernelFuel maxBytes.toNat kernelCacheSize]
  unfold evalBoolWith evalBool
  cases closed e with
  | false => exact .inl rfl
  | true =>
    simp only [↓reduceIte, bind_val]
    conv =>
      rhs
      rhs
      rw [← Fast.observe_expand kernelCacheSize, Fast.execute_eq]
    rcases Fast.execute_refines ⟨env, maxBytes.toNat⟩ check kernelFuel
        (.eval (.mk e #[]) []) kernelCacheSize (Fast.emptyTable _) (fun _ r => pure r)
        (fun _ _ _ => rfl) s with h | h
    · rw [Fast.execute, h]
      exact .inl rfl
    · right
      rw [Fast.execute, ← h, Fast.observe_expand]
      rfl

theorem evalBoolCached_refines (env : Environment) (e : Expr) (maxBytes : USize)
    (ref : CodeCache env maxBytes) (s : ST.Internal.Void IO.RealWorld) :
    (evalBoolCached env e maxBytes ref s).val = .undef ∨
    (evalBoolCached env e maxBytes ref s).val =
      Machine.evalBool env e kernelFuel maxBytes.toNat kernelCacheSize := by
  rw [← evalBool_eq_machine env e kernelFuel maxBytes.toNat kernelCacheSize]
  unfold evalBoolCached evalBool
  cases closed e with
  | false => exact .inl rfl
  | true =>
    simp only [↓reduceIte, bind_val]
    conv =>
      rhs
      rhs
      rw [← Fast.observe_expand kernelCacheSize, Fast.execute_eq]
    let t := ((ref.swap #[] : BaseIO (Fast.Table _)) s).val
    let ctx : Context := ⟨env, maxBytes.toNat⟩
    rcases Fast.execute_refines ctx checkSystem kernelFuel (.eval (.mk e #[]) []) kernelCacheSize
        (if t.isEmpty then Fast.emptyTable ctx else t) (fun table r => do ref.set table; return r)
        (fun _ _ _ => rfl) ((ref.swap #[] : BaseIO (Fast.Table _)) s).state with h | h
    · rw [h]
      exact .inl rfl
    · right
      rw [← h, Fast.observe_expand]
      rfl

end Lean.Kernel.Nbe
