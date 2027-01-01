/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement.Loader
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Run

/-! A completed execution yields a fixed table. Every lookup it used is preserved
by later loads. -/
namespace Lean.Kernel.VM.Refinement.Linker
open Lean

def frozen (f : Table) (s : Store) : Store :=
  { s with state := {f with frozen := true} }

inductive Loads (p : Program) : Table → Prop where
  | start : Loads p {p.state with decls := p.decls}
  | step {s : Table} {i : Nat} {k : Nat} {e : Expr} (prior : Loads p s)
      (bound : i < s.decls.size) (missing : s.blocks[i]? = none) : Loads p (p.load i k e s.decls.size s)

structure Valid (p : Program) (s : Store) : Prop where
  decls : Earlier p.decls s.state.decls
  calls : s.calls = #[]
  loads : Loads p s.state

theorem realize_eq {p : Program} {s : Store} (id k : Nat) (e : Expr) (h : s.calls = #[]) :
    let t := p.load id k e s.state.decls.size s.state
    realize p id k e s = (t.blocks[id]?, {s with state := t}) := by
  obtain ⟨⟨state, consts, heap, memo, reads, forces, calls⟩, left⟩ := s
  change calls = #[] at h
  subst calls
  rfl

def Sim (p : Program) (f : Table) (s : Store) (x y : EvalM α) :=
  Valid p s →
  let out := x s
  Valid p out.2 ∧ Extends s.state out.2.state ∧
  (out.2.left ≠ 0 → s.left ≠ 0 ∧
    (Extends out.2.state f → y (frozen f s) = (out.1, frozen f out.2)))

namespace Sim
variable {p : Program} {f : Table} {s : Store}

theorem pure (a : α) : Sim p f s (pure a) (pure a) :=
  fun valid => ⟨valid,.refl _,fun live => ⟨live,fun _ => rfl⟩⟩

theorem exhausted (a : α) {m : EvalM α} : Sim p f s (Lean.Kernel.VM.exhausted a) m :=
  fun valid => ⟨⟨valid.decls,valid.calls,valid.loads⟩,.refl _,fun live => False.elim (live rfl)⟩

theorem bind {x y : EvalM α} {k l : α → EvalM β}
    (init : Sim p f s x y)
    (tail : ∀ a t, Valid p t → Extends s.state t.state → Sim p f t (k a) (l a)) :
    Sim p f s (x >>= k) (y >>= l) := by
  intro valid
  obtain ⟨v1,e1,h1⟩ := init valid
  obtain ⟨v2,e2,h2⟩ := tail (x s).1 (x s).2 v1 e1 v1
  refine ⟨v2,e1.trans e2,fun live => ?_⟩
  obtain ⟨l1,run2⟩ := h2 live
  obtain ⟨l0,run1⟩ := h1 l1
  refine ⟨l0,fun last => ?_⟩
  rw [bind_eq, run1 (e2.trans last)]
  exact run2 last

theorem read {k l : Store → EvalM α}
    (ok : Valid p s → Sim p f s (k s) (l (frozen f s))) :
    Sim p f s (get >>= k) (get >>= l) := fun h => ok h h

theorem modify {a b : Store → Store}
    (keep : Valid p s → Valid p (a s))
    (table : (a s).state = s.state)
    (fuel : (a s).left = s.left)
    (eq : Valid p s → b (frozen f s) = frozen f (a s)) :
    Sim p f s (modify a) (modify b) := by
  intro valid
  refine ⟨keep valid, ?_, fun live => ⟨fun h => live (fuel.trans h), fun _ => ?_⟩⟩
  · exact table.symm ▸ Extends.refl _
  · exact congrArg (fun t => ((),t)) (eq valid)


theorem block (loader : Loader p) (id : Nat) :
    Sim p f s (readBlock p.live id) (readBlock (freeze p f) id) := by
  intro valid
  have cold : p.live.state.frozen = false := rfl
  have stat : readBlock (freeze p f) id (frozen f s) = (f.blocks[id]?, frozen f s) := rfl
  rw [stat]
  simp only [readBlock, lookupBlock, cold, Bool.false_eq_true, ite_false]
  cases hit : s.state.blocks[id]? with
  | some body =>
    exact ⟨valid, .refl _, fun live => ⟨live, fun ext => Prod.ext (ext.blocks id body hit) rfl⟩⟩
  | none =>
    dsimp only
    split
    next h =>
      cases s.state.decls[id].op <;>
        try exact ⟨⟨valid.decls,valid.calls,valid.loads⟩,.refl _,fun live => False.elim (live rfl)⟩
      rename_i k e _
      dsimp only
      rw [realize_eq _ _ _ valid.calls]
      simp only [show p.live.load = p.load from rfl]
      obtain ⟨ext,body,found⟩ := loader.2 id k e s.state hit
      refine ⟨⟨valid.decls.trans ext.decls,valid.calls,.step valid.loads h hit⟩, ext, fun live => ⟨live,fun final => ?_⟩⟩
      exact Prod.ext ((final.blocks id body found).trans found.symm) rfl
    next => exact ⟨⟨valid.decls,valid.calls,valid.loads⟩,.refl _,fun live => False.elim (live rfl)⟩

theorem tick : Sim p f s Lean.Kernel.VM.tick Lean.Kernel.VM.tick := by
  intro valid
  by_cases zero : s.left = 0
  · rw [tick_zero s zero]
    exact ⟨valid, .refl _, fun live => False.elim (live zero)⟩
  · rw [tick_pos s zero]
    exact ⟨⟨valid.decls,valid.calls,valid.loads⟩,.refl _,fun _ =>
      ⟨zero,fun _ => tick_pos (frozen f s) zero⟩⟩

theorem suspend (env : Array Value) (x : Code) :
    Sim p f s (Lean.Kernel.VM.suspend env x) (Lean.Kernel.VM.suspend env x) :=
  fun valid => ⟨⟨valid.decls,valid.calls,valid.loads⟩,.refl _,fun live => ⟨live,fun _ => rfl⟩⟩

theorem forInList {xs : List α} {b : β} {k l : α → β → EvalM (ForInStep β)}
    (h : ∀ a v t, Sim p f t (k a v) (l a v)) : Sim p f s (forIn xs b k) (forIn xs b l) := by
  induction xs generalizing s b with
  | nil => exact .pure b
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply Sim.bind (h a b s)
    intro step t _ _
    cases step
    · exact .pure _
    · exact ih

theorem forInArray {xs : Array α} {b : β} {k l : α → β → EvalM (ForInStep β)}
    (h : ∀ a v t, Sim p f t (k a v) (l a v)) : Sim p f s (forIn xs b k) (forIn xs b l) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList (f := l)]
  exact forInList h

theorem forInRange {r : Std.Legacy.Range} {b : β} {k l : Nat → β → EvalM (ForInStep β)}
    (h : ∀ a v t, Sim p f t (k a v) (l a v)) : Sim p f s (forIn r b k) (forIn r b l) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forInList h

theorem right {a b d : EvalM α} (eq : Extends s.state f → b = d) (sim : Sim p f s a d) :
    Sim p f s a b := by
  intro valid
  obtain ⟨v,e,h⟩ := sim valid
  refine ⟨v,e,fun live => ⟨(h live).1,fun ext => ?_⟩⟩
  rw [eq (e.trans ext)]
  exact (h live).2 ext

theorem final_entry {i : Nat} (h : i < s.state.decls.size) (ext : Extends s.state f) :
    entry (freeze p f) (frozen f s) i = some s.state.decls[i]! := by
  rw [entry_eq _ _ i (Nat.lt_of_lt_of_le h ext.decls.size)]
  exact congrArg some (ext.decls.get i h).symm

end Sim

theorem frozen_constants (f : Table) (s : Store) (i : Nat) :
    (frozen f s).constants.getD i .erased = s.constants.getD i .erased := rfl
theorem frozen_heap (f : Table) (s : Store) : (frozen f s).heap = s.heap := rfl
theorem frozen_calls (f : Table) (s : Store) : (frozen f s).calls = s.calls := rfl
theorem frozen_memo (f : Table) (s : Store) : (frozen f s).memo = s.memo := rfl
theorem live_fields (p : Program) : p.live.fields? = p.fields? := rfl

theorem frozen_fields (p : Program) (f : Table) : (freeze p f).fields? = p.fields? := rfl

structure Simulates (p : Program) (f : Table) (k : Nat) : Prop where
  eval : ∀ s xs x, Sim p f s (Lean.Kernel.VM.eval p.live k xs x) (Lean.Kernel.VM.eval (freeze p f) k xs x)
  demand : ∀ s xs x, Sim p f s (Lean.Kernel.VM.demand p.live k xs x) (Lean.Kernel.VM.demand (freeze p f) k xs x)
  evalArgs : ∀ s xs args, Sim p f s (Lean.Kernel.VM.evalArgs p.live k xs args) (Lean.Kernel.VM.evalArgs (freeze p f) k xs args)
  force : ∀ s x, Sim p f s (Lean.Kernel.VM.force p.live k x) (Lean.Kernel.VM.force (freeze p f) k x)
  call : ∀ s i xs, Sim p f s (Lean.Kernel.VM.call p.live k i xs) (Lean.Kernel.VM.call (freeze p f) k i xs)
  invoke : ∀ s i xs, Sim p f s (Lean.Kernel.VM.invoke p.live k i xs) (Lean.Kernel.VM.invoke (freeze p f) k i xs)
  apply : ∀ s v xs, Sim p f s (Lean.Kernel.VM.apply p.live k v xs) (Lean.Kernel.VM.apply (freeze p f) k v xs)
  strict : ∀ s m xs i, Sim p f s (strictFields p.live k m xs i) (strictFields (freeze p f) k m xs i)

variable {p : Program} {f : Table} {k : Nat}

set_option maxHeartbeats 600000
set_option maxRecDepth 4000

local macro "simulate" ih:ident : tactic => `(tactic|
  repeat' first
    | with_reducible exact Sim.pure _
    | with_reducible exact Sim.exhausted _
    | with_reducible exact Sim.tick
    | with_reducible exact Sim.suspend _ _
    | with_reducible exact ($ih).eval _ _ _
    | with_reducible exact ($ih).demand _ _ _
    | with_reducible exact ($ih).evalArgs _ _ _
    | with_reducible exact ($ih).force _ _
    | unfold packCtor
    | with_reducible exact ($ih).call _ _ _
    | with_reducible exact ($ih).invoke _ _ _
    | with_reducible exact ($ih).apply _ _ _
    | with_reducible exact ($ih).strict _ _ _ _
    | with_reducible refine Sim.modify (fun v => ⟨v.decls,v.calls,v.loads⟩) rfl rfl (fun _ => rfl)
    | with_reducible refine Sim.read (fun v => ?_)
      first | rw [frozen_constants]
            | try simp (disch := assumption) only [frozen_heap, frozen_memo, frozen_calls, v.calls, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ite_false]
    | with_reducible refine Sim.bind ?_ (fun _ _ _ _ => ?_)
    | with_reducible refine Sim.forInArray (fun _ _ _ => ?_)
    | with_reducible refine Sim.forInRange (fun _ _ _ => ?_)
    | dsimp only
    | split)

theorem force_step (ih : Simulates p f k) (s : Store) (x : Value) :
    Sim p f s (force p.live (k+1) x) (force (freeze p f) (k+1) x) := by
  rw [force.eq_def, force.eq_def]
  simulate ih

theorem apply_step (ih : Simulates p f k) (s : Store) (x : Value) (xs : Array Value) :
    Sim p f s (apply p.live (k+1) x xs) (apply (freeze p f) (k+1) x xs) := by
  rw [apply.eq_def, apply.eq_def]
  simulate ih

theorem evalArgs_step (ih : Simulates p f k) (s : Store) (xs : Array Value) (args : Array Code) :
    Sim p f s (evalArgs p.live (k+1) xs args) (evalArgs (freeze p f) (k+1) xs args) := by
  rw [evalArgs.eq_def, evalArgs.eq_def]
  unfold PackedCtor.inputs PackedCtor.one
  simulate ih

theorem demand_step (ih : Simulates p f k) (s : Store) (xs : Array Value) (x : Code) :
    Sim p f s (demand p.live (k+1) xs x) (demand (freeze p f) (k+1) xs x) := by
  rw [Lean.Kernel.VM.demand_step, Lean.Kernel.VM.demand_step]
  simulate ih

theorem strict_step (ih : Simulates p f k) (s : Store) (m : Nat) (xs : Array Value) (i : Nat) :
    Sim p f s (strictFields p.live (k+1) m xs i) (strictFields (freeze p f) (k+1) m xs i) := by
  rw [strictFields.eq_def, strictFields.eq_def]
  simulate ih

theorem live_entry {p : Program} {s : Store} {i : Nat} :
    entry p.live s i = s.state.decls[i]? := by
  simp [entry, Program.live]

local macro "read_decl" s:ident i:ident hi:ident : tactic => `(tactic|
  (refine Sim.read (fun valid => ?_)
   rw [live_entry]
   by_cases $hi : $i < ($s).state.decls.size
   case neg =>
     rw [Array.getElem?_eq_none (Nat.le_of_not_gt $hi)]
     exact Sim.exhausted _
   rw [Array.getElem?_eq_getElem $hi, ← getElem!_pos ($s).state.decls $i $hi]
   refine Sim.right (by intro ext; rw [Sim.final_entry $hi ext]) ?_))

theorem invoke_step (ih : Simulates p f k) (s : Store) (i : Nat) (xs : Array Value) :
    Sim p f s (invoke p.live (k+1) i xs) (invoke (freeze p f) (k+1) i xs) := by
  rw [invoke.eq_def, invoke.eq_def]
  read_decl s i hi
  simulate ih

theorem call_step (ih : Simulates p f k) (s : Store) (i : Nat) (xs : Array Value) :
    Sim p f s (call p.live (k+1) i xs) (call (freeze p f) (k+1) i xs) := by
  rw [call.eq_def, call.eq_def]
  read_decl s i hi
  simulate ih

theorem eval_call (ih : Simulates p f k) (t : Store) (env : Array Value) (i : Nat) (args : Array Code) :
    Sim p f t (eval p.live (k+1) env (.call i args)) (eval (freeze p f) (k+1) env (.call i args)) := by
  rw [eval.eq_def, eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def, exposePair_demand]
  refine Sim.bind Sim.tick ?_
  intro b t valid ext
  cases b
  · exact .pure _
  read_decl t i hi
  dsimp only
  cases t.state.decls[i]!.op
  case prim prim key cert => cases prim <;> dsimp only <;> simulate ih
  all_goals dsimp only; simulate ih

set_option maxHeartbeats 800000 in
theorem eval_step (loader : Loader p) (ih : Simulates p f k) (s : Store) (env : Array Value) (x : Code) :
    Sim p f s (eval p.live (k+1) env x) (eval (freeze p f) (k+1) env x) := by
  cases x
  case call i args => exact eval_call ih _ _ _ _
  case lit v =>
    cases v <;> rw [eval.eq_def, eval.eq_def] <;> refine Sim.bind Sim.tick ?_ <;>
      intro b t _ _ <;> cases b <;> exact .pure _
  all_goals
    first | rw [eval_app, eval_app] | rw [eval_letE, eval_letE] | rw [eval.eq_def, eval.eq_def]
    refine Sim.bind Sim.tick ?_
    intro b t valid ext
    cases b
    · exact .pure _
    try dsimp only
  case jump i moves =>
    read_decl t i hi
    simulate ih
  case block i mask =>
    refine Sim.bind (.block loader i) ?_
    intro opt _ _ _
    cases opt <;> simulate ih
  all_goals
    try simp only [live_fields, frozen_fields, exposeSlot_demand]
    simulate ih

theorem simulates (loader : Loader p) (f : Table) (k : Nat) : Simulates p f k := by
  induction k with
  | zero =>
    constructor
    all_goals
      intros
      first | rw [eval.eq_def, eval.eq_def] | rw [Lean.Kernel.VM.demand_step, Lean.Kernel.VM.demand_step]
            | rw [evalArgs.eq_def, evalArgs.eq_def] | rw [force.eq_def, force.eq_def]
            | rw [call.eq_def, call.eq_def] | rw [invoke.eq_def, invoke.eq_def]
            | rw [apply.eq_def, apply.eq_def] | rw [strictFields.eq_def, strictFields.eq_def]
      exact Sim.exhausted _
  | succ k ih =>
    exact ⟨eval_step loader ih, demand_step ih, evalArgs_step ih, force_step ih,
      call_step ih, invoke_step ih, apply_step ih, strict_step ih⟩

def initial (p : Program) (fuel : Nat) : Store :=
  { left := fuel, state := {p.state with decls := p.decls} }

theorem initial_valid (p : Program) (fuel) : Valid p (initial p fuel) :=
  ⟨.refl _, rfl, .start⟩

theorem frozen_init (fuel) :
    initial (freeze p f) fuel = frozen f (initial p fuel) := rfl

def outcome (p : Program) (fuel : Nat) (runtime : Program := p) (depth : Nat := defaultMaxDepth) :=
  let d := executionDepth fuel depth
  (eval runtime d #[] p.main >>= force runtime d) (initial p fuel)

theorem executed (loader : Loader p) (fuel : Nat) (depth : Nat := defaultMaxDepth) :
    Loads p (executeLive p fuel depth).2 := by
  let d := executionDepth fuel depth
  have sim := simulates loader p.state d
  have action := (Sim.bind (sim.eval (initial p fuel) #[] p.main)
    (k := force p.live d) (l := force (freeze p p.state) d) (fun v t _ _ => sim.force t v))
  exact (action (initial_valid p fuel)).1.loads

theorem replay (loader : Loader p) (fuel : Nat) {depth : Nat} (live : (outcome p fuel p.live depth).2.left ≠ 0) :
    let result := outcome p fuel p.live depth
    outcome (freeze p result.2.state) fuel (depth := depth) = (result.1, frozen result.2.state result.2) := by
  let d := executionDepth fuel depth
  let f := (outcome p fuel p.live depth).2.state
  have sim := simulates loader f d
  have action := (Sim.bind (sim.eval (initial p fuel) #[] p.main)
    (k := force p.live d) (l := force (freeze p f) d) (fun v t _ _ => sim.force t v))
  obtain ⟨v, _, h⟩ := action (initial_valid p fuel)
  change outcome (freeze p f) fuel (depth := depth) = _
  unfold outcome
  rw [frozen_init (f := f) (p := p)]
  exact (h live).2 (.refl _)

theorem execute_freeze (loader : Loader p) (fuel : Nat) {depth : Nat}
    (defined : (executeLive p fuel depth).1.answer ≠ .undef) :
    (run (freeze p (executeLive p fuel depth).2) fuel false depth).answer = (executeLive p fuel depth).1.answer := by
  let result := outcome p fuel p.live depth
  let answer : Value × Store → LBool := fun r =>
    let pair : LBool × Name :=
      if r.2.left == 0 then (.undef, `fuel) else match r.1 with
      | .ctor ``Bool.true .. => (.true, .anonymous)
      | .ctor ``Bool.false .. => (.false, .anonymous)
      | .stuck n => (.undef, n)
      | _ => (.undef, `result)
    pair.1
  change answer result ≠ .undef at defined
  change answer (outcome (freeze p result.2.state) fuel (depth := depth)) = answer result
  have live : result.2.left ≠ 0 := by
    intro h
    exact defined (by simp [answer, h])
  rw [replay loader fuel live]
  rfl
end Lean.Kernel.VM.Refinement.Linker
