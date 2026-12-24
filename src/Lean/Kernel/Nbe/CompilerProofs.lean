/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Init.Data.Array.Bootstrap
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Machine

/-!
Correctness of the constant compiler. `Selector.Compiled.valid` accounts for the
steps skipped by a compiled selector, `projection_eq` justifies direct projection,
and `resolve_eq` relates cached code to unfolding a constant in the abstract machine.
-/

namespace Lean.Kernel.Nbe.Fast

open Machine

namespace Selector

def subst (x : Closure) : Slot → Closure
  | .known c => c
  | _ => x

theorem argument_eq (e : Expr) (locals : Array Slot) (s : Slot) (h : argument e locals = s) (hv : s.valid)
    (x : Closure) (ok : delays x = false) (clean : ∀ c, .known c ∈ locals → delays c = false) :
    close e (locals.map (subst x)) = subst x s ∧ delays (subst x s) = false := by
  unfold argument at h
  split at h
  · rename_i i
    unfold local? at h
    split at h
    case isFalse => subst s; contradiction
    simp only [Option.getD_some] at h
    rename_i hi
    have hm : s ∈ locals := h ▸ Array.getElem_mem ..
    simp [close, local?, hi, h]
    cases s with
    | invalid => contradiction
    | input => exact ok
    | known c => exact clean c hm
  · simp only at h
    split at h
    case isTrue => subst s; contradiction
    rename_i he
    cases h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at he
    rename_i hne
    cases e with
    | bvar i => exact False.elim (hne i rfl)
    | _ => simp [close, subst, he]

theorem staticArgs_eq (xs : List Slot) (cs : Args) (h : staticArgs xs = some cs) (x : Closure) :
    xs.map (subst x) = cs ++ [x] := by
  induction xs generalizing cs with
  | nil => contradiction
  | cons s xs ih =>
    cases s with
    | invalid => contradiction
    | input =>
      cases xs <;> simp [staticArgs] at h
      subst cs
      rfl
    | known c =>
      cases hd : staticArgs xs with
      | none => simp [staticArgs, hd] at h
      | some ds =>
        simp [staticArgs, hd] at h
        subst cs
        rw [List.map_cons, ih ds hd]
        rfl

-- All arguments except the major premise are static. Only the parameters and
-- trailing arguments survive iota reduction.
theorem rule_eq (r : RecursorVal) (ind : InductiveVal) (cs : Args)
    (h : cs.length = r.getMajorIdx) (hf : r.getFirstIndexIdx ≤ cs.length) (x : Closure) :
    applyRule r ind (cs ++ [x]) = applyRule r ind cs := by
  funext v
  have ht : (cs ++ [x]).take r.getFirstIndexIdx = cs.take r.getFirstIndexIdx :=
    List.take_append_of_le_length hf
  have hd : (cs ++ [x]).drop (r.getMajorIdx + 1) = [] :=
    List.drop_eq_nil_of_le (by simp [h])
  have hd' : cs.drop (r.getMajorIdx + 1) = [] :=
    List.drop_eq_nil_of_le (by simp [h])
  simp only [applyRule, applyRuleWith, bindRule, ht, hd, hd']

theorem compact_eq (ctx : Context) (a : Action) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (compact ctx a) cache = Machine.eval ctx n a cache := by
  unfold compact
  split <;> try rfl
  split <;> try rfl
  rename_i c hn he
  cases n with
  | zero => simp [Machine.eval]
  | succ n =>
    rw [Machine.eval, Machine.eval, step, step, stepWith, stepWith, he]
    cases c <;> first | rfl | exact False.elim (hn _ _ _ rfl)

theorem lookup_eq {ctx : Context} (k : Value → Action) (table : Array (Branch ctx k))
    (v : Value) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (lookup k table v) cache = Machine.eval ctx n (k v) cache := by
  unfold lookup
  split <;> try rfl
  split <;> try rfl
  rename_i ok _
  split <;> try rfl
  rename_i h
  rw [← beq_iff_eq.mp h, ok]
  exact compact_eq ..

theorem force_eq {ctx : Context} (k : Value → Action) (table : Array (Branch ctx k))
    (x : Closure) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (.force x k) cache =
      Machine.eval ctx n (.force x (lookup k table)) cache := by
  cases n with
  | zero => simp [Machine.eval]
  | succ n =>
    rw [Machine.eval, Machine.eval]
    simp only [lookup_eq]

theorem finish_eq (ctx : Context) (r : RecursorVal) (args : List Slot) (p : Plan)
    (h : finish ctx r args = some p) (x : Closure) :
    p.1 = 0 ∧ ∀ n cache, Machine.eval ctx n (reduceRec ctx r (args.map (subst x))) cache =
      Machine.eval ctx n (.force x p.2) cache := by
  cases hi : recInduct? ctx r with
  | none => simp [finish, hi] at h
  | some ind =>
    cases hc : staticArgs args with
    | none => simp [finish, hi, hc] at h
    | some cs =>
      simp only [finish, hi, hc] at h
      split at h <;> try contradiction
      rename_i hcs
      obtain ⟨hl, hf⟩ := hcs
      cases h
      rw [staticArgs_eq args cs hc]
      have hm : (cs ++ [x])[r.getMajorIdx]? = some x := by rw [← hl]; simp
      simp [reduceRec, hi, hm, rule_eq r ind cs hl hf]
      exact force_eq _ _ x

theorem trace_eq (ctx : Context) (budget : Nat) (e : Expr) (locals : Array Slot)
    (args : List Slot) (p : Plan) (h : trace ctx budget e locals args = some p)
    (x : Closure) (ok : delays x = false)
    (hl : ∀ c, .known c ∈ locals → delays c = false)
    (ha : ∀ c, .known c ∈ args → delays c = false) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (enter ctx e (locals.map (subst x)) (args.map (subst x))) cache =
      Machine.eval ctx (n - p.1) (.force x p.2) cache := by
  induction budget generalizing e locals args p n with
  | zero => contradiction
  | succ b ih =>
    unfold trace at h
    cases e <;> try contradiction
    case app f a =>
      simp only at h
      split at h <;> try contradiction
      rename_i hs
      generalize he : argument a locals = s at hs h
      have ⟨hc, hd⟩ := argument_eq a locals s he hs x ok hl
      rw [enter, hc, bindArg, ite_eq_right (by simp [hd])]
      apply ih f locals (s :: args) p h hl
      intro c he
      rcases List.mem_cons.mp he with he | he
      · rw [← he] at hd; exact hd
      · exact ha c he
    case lam _ _ body _ =>
      cases args with
      | nil => contradiction
      | cons s args =>
        simp only [enter, List.map_cons, ← Array.map_push]
        apply ih body (locals.push s) args p h
        · intro c hm
          rcases Array.mem_push.mp hm with hm | hm
          · exact hl c hm
          · exact ha c (by simp [hm])
        · exact fun c hm => ha c (List.mem_cons_of_mem _ hm)
    case const name us =>
      simp only at h
      split at h <;> try contradiction
      rename_i info hp he
      split at h <;> try contradiction
      rename_i harity
      rw [enter]
      simp only [constant, hp, he, harity, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Pure.pure]
      cases info <;> try contradiction
      case recInfo r =>
        have ⟨hz, hk⟩ := finish_eq ctx r args p h x
        rw [hz, Nat.sub_zero]
        exact hk n cache
      case defnInfo d =>
        simp only at h
        split at h <;> try contradiction
        rename_i safe
        split at h <;> try contradiction
        rename_i cost k ht
        cases h
        simp only [safe, Bool.false_eq_true, ↓reduceIte]
        cases n with
        | zero => simp [Machine.eval]
        | succ n =>
          rw [Machine.eval, Nat.succ_sub_succ_eq_sub]
          simpa only [step, stepWith, Array.map_empty] using
            ih d.value #[] args (cost, k) ht (by simp) ha n

theorem Compiled.valid {ctx : Context} {e : Expr} (sel : Compiled ctx e)
    (x : Closure) (ok : delays x = false) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (.eval (.mk e #[]) [x]) cache =
      Machine.eval ctx (n - sel.cost) (.force x sel.k) cache := by
  obtain ⟨cost, h, he⟩ := sel.ok
  rw [he]
  cases n with
  | zero => simp [Machine.eval]
  | succ n =>
    rw [Machine.eval, Nat.succ_sub_succ_eq_sub]
    simpa only [step, stepWith, Array.map_empty, List.map_cons, List.map_nil, subst,
      Option.getD_none] using
      trace_eq ctx _ e #[] [.input] (cost, sel.k) h x ok (by simp) (by simp) n cache

end Selector

theorem KnownCtor.project_eq {ctx : Context} {s : Name} (c : KnownCtor ctx s)
    (i : Nat) (args : Args) : c.project i args = Machine.project ctx s i args := by
  funext v
  cases v <;> try rfl
  case ctor name fields =>
    simp only [KnownCtor.project]
    split
    · rename_i h
      obtain ⟨info, he, hi⟩ := c.ok
      rw [← beq_iff_eq.mp h]
      simp only [Machine.project, he, hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases fields[i]? <;> rfl
    · rfl

theorem projection_eq (ctx : Context) (budget : Nat) (e : Expr) (locals : Array Closure)
    (args : Args) (p : Projection) (h : projection? budget e = some p)
    (c : KnownCtor ctx p.typeName) :
    p.apply ctx args c = enter ctx e locals args := by
  induction budget generalizing e locals args p with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case lam _ _ body _ =>
      unfold projection? at h
      split at h
      · cases h
        cases args <;> simp [Projection.apply, enter, close, local?, KnownCtor.project_eq]
      · cases hb : projection? n body with
        | none => simp [hb] at h
        | some q =>
          simp only [hb, Option.map_some, Option.some.injEq] at h
          subst p
          cases args with
          | nil => rfl
          | cons x xs =>
            simp only [enter, Projection.apply, List.drop_succ_cons]
            exact ih _ _ xs q hb c

theorem compileRec_eq (ctx : Context) (r : RecursorVal) (args : Args) :
    (compileRec ctx r).run args = reduceRec ctx r args := by
  simp only [compileRec, reduceRec, Id.run, pure, Pure.pure]
  by_cases h : r.getMajorIdx < args.length
  · rw [List.getElem?_eq_getElem h]
    cases recInduct? ctx r with
    | none => rfl
    | some ind =>
      simp only [Code.run]
      rw [List.drop_eq_getElem_cons h]
      rfl
  · have hl := Nat.le_of_not_gt h
    cases recInduct? ctx r <;> simp [Code.run, List.drop_eq_nil_of_le hl, hl]

theorem compileBody_eq (ctx : Context) (e : Expr) (args : Args) :
    (compileBody ctx e).run args = .eval (.mk e #[]) args := by
  unfold compileBody
  repeat' first | rfl | split

theorem compile_eq (ctx : Context) (name : Name) (arity : Nat) (args : Args) :
    (compile ctx name arity).run args = constant ctx name arity args := by
  unfold compile
  split
  · rename_i h
    rw [constant, h]
    rfl
  · rename_i hp
    split
    · rename_i hf
      rw [constant, hp]
      simp [hf, Code.run]
    · rename_i info hf
      split
      · rename_i ha
        simp [constant, hp, hf, ha, Code.run]
      · rename_i ha
        cases info <;> try rfl
        all_goals simp only [constant, hp, hf, ha, Bool.false_eq_true, ↓reduceIte] <;> try rfl
        case recInfo r => exact compileRec_eq ctx r args
        case defnInfo d =>
          split
          · rfl
          · exact compileBody_eq ctx d.value args
        all_goals split <;> rfl

theorem resolve_eq {ctx : Context} (table : Table ctx) (name : Name) (arity : Nat) (args : Args) :
    (resolve table name arity).1.run args = constant ctx name arity args := by
  simp only [resolve]
  repeat' first | exact compile_eq .. | split
  all_goals
    rename_i he _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2, he]
    exact compile_eq ..

end Lean.Kernel.Nbe.Fast
