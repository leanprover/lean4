/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.CharacterProofs
import all Lean.Kernel.Nbe.StreamProofs
import all Lean.Kernel.Nbe.MaterializeProofs
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Stream
import all Lean.Kernel.Nbe.Materialize
import all Lean.Kernel.Nbe.ByteFold
import all Lean.Kernel.Nbe.ByteFoldProofs
import all Lean.Kernel.Nbe.ByteLexProofs
import all Lean.Kernel.Nbe.SpecializeProofs
import all Lean.Kernel.Nbe.FormulaProofs
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.GraphProofs
public import Lean.Kernel.NbeProofs
public import Lean.Kernel.Nbe.Spec
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Numeric
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Plan
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe
import all Lean.Kernel.NbeProofs
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Light
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Spec

import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.PlanProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.OrderProofs
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.ByteEqProofs
import all Lean.Kernel.Nbe.ListRecProofs
import all Lean.Kernel.Nbe.TreeRecProofs
import all Lean.Kernel.Nbe.SumProofs
import all Lean.Kernel.Nbe.MergeProofs
import all Lean.Kernel.Nbe.SortProofs
import all Lean.Kernel.Nbe.SearchProofs
import all Lean.Kernel.Nbe.WordProofs
import all Lean.Kernel.Nbe.ScalarProofs

/-!
Every definite answer from the sharing evaluators is reproduced by direct substitution
with sufficient fuel. The specification bounds depth, while the other evaluators
count steps and can reuse cached answers.

See `Simulation` for the individual rules and `BuiltinProofs` for specialized case distinctions.
-/

namespace Lean.Kernel.Nbe

open Machine hiding evalBool

namespace Soundness

variable {w u z : World} {ctx : Context} {c : Closure} {t : Spec.Term}
  {cs : Args} {ts : List Spec.Term} {v : Value} {b : Spec.Value}
variable {cache : Cache} {ρ : Array Closure} {σ : Nat → Spec.Term}

theorem sim_ordinaryWith (specialize : Bool) (name : Name) (arity : Nat) (args : ArgsRel w cs ts) :
    Sim ctx w (ordinaryWith specialize ctx name arity cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  have hp := primitives ctx name arity specialize
  unfold ordinaryWith Spec.constant
  generalize primitive? ctx name arity specialize = p at *
  generalize Spec.primitive? ctx.env ctx.maxBytes name arity = q at *
  cases p <;> cases q <;> try contradiction
  case some.some => exact hp args
  simp only [Id.run, pure, Pure.pure, bind, Option.bind]
  split <;> try exact .stuck
  rename_i info he
  split <;> try exact .stuck
  rename_i ha
  simp at ha
  simp only [he, guard, ha, beq_self_eq_true, ↓reduceIte]
  cases info <;> simp only <;> try exact .stuck
  case defnInfo d =>
    split <;> try exact .stuck
    rename_i h
    simp [bne] at h
    simp only [h, ↓reduceIte]
    split <;> try exact .call (.term w d.value) args
    cases he : Builtin.compile? ctx d.value with
    | none =>
      cases hp : Formula.compile? ctx d.value with
      | none => exact .call (.term w d.value) args
      | some => exact FormulaProof.sim_formula hp args
    | some => exact sim_builtin he args
  case thmInfo t =>
    simp only [args.length]
    split <;> try exact .stuck
    rename_i c hc
    simp only [hc]
    apply Sim.pure
    apply ValRel.ctor
    generalize c.numFields = n
    induction n with
    | zero => exact .nil
    | succ n ih =>
      simp only [List.replicate_succ]
      exact .cons (.term w (.sort .zero)) ih
  case ctorInfo c =>
    split <;> try exact .stuck
    rename_i h
    simp [args.length] at h
    simp only [h, beq_self_eq_true, ↓reduceIte]
    exact .pure (.ctor (args.drop _))
  case inductInfo i =>
    split <;> try exact .stuck
    rename_i h
    simp only [args.length] at h
    simp only [h, ↓reduceIte]
    exact .pure (.type args)
  case recInfo r => exact sim_recursor r args
  case quotInfo q =>
    cases q.kind <;> try exact .stuck
    case ctor =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact .stuck
      exact .pure (.quot x)
    case lift =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, tail⟩⟩⟩ <;> try exact .stuck
      rcases tail with _ | ⟨f, _ | ⟨_, _ | ⟨major, extra⟩⟩⟩ <;> try exact .stuck
      refine .force major ?_
      rintro z v b g hv ⟨i, hi⟩
      cases hv <;> try exact .stuck
      rename_i x
      apply (Sim.call (ctx := ctx) (f.ext g) (.cons x (extra.ext g))).same
      refine ⟨i, fun n hn => ?_⟩
      simp only [call] at hi
      simp only [hi n hn]
      rfl

theorem sim_ordinary (name : Name) (arity : Nat) (args : ArgsRel w cs ts) :
    Sim ctx w (ordinary ctx name arity cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) :=
  sim_ordinaryWith true name arity args

theorem sim_constantBase (hw : w.ctx = ctx) (name : Name) (arity : Nat) (args : ArgsRel w cs ts) :
    Sim ctx w (constantBase ctx name arity cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold constantBase
  split
  · subst ctx
    exact (specialized_ok args (by assumption)).map fun _ h => h.constant
  split
  · exact TreeProof.start hw (by assumption) args
  split
  · exact DecideNatProof.sim hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact UpdateProof.sim hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact LookupProof.start (by assumption) args
  split
  · exact ListRecProof.start hw (by assumption) args
  split
  · exact ScalarProof.sim_compare hw (by assumption) args
  split
  · exact sim_word (by assumption) args (sim_ordinary name arity args)
  split
  · exact sim_strict hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact SearchProof.sim_search (by assumption) args (sim_ordinary name arity args)
  split
  · exact SortProof.sim_sort hw (by assumption) args (fun _ g => sim_ordinary name arity (args.ext g))
  split
  · exact sim_merge hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact sim_sum hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact sim_decideList hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact ByteLexProof.sim (by assumption) args (fun _ e => sim_ordinary name arity (args.ext e))
  split
  · exact sim_text (by assumption) args (fun _ e => sim_ordinary name arity (args.ext e))
  split
  · exact sim_elem hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact sim_listCmp hw (by assumption) args (sim_ordinary name arity args)
  split
  · exact sim_equal hw (by assumption) args (sim_ordinary name arity args)
  split
  · rename_i op hd
    have generic := sim_startLoop hw hd args (sim_ordinary name arity args)
    unfold compileLoop
    split
    · apply Sim.map (j := call ctx (.const name arity) ts) _ (fun _ hv => hv.constant)
      exact CharacterProof.MaximumProof.start_ok hw hd args (Sim.step generic)
    · split
      · apply Sim.map (j := call ctx (.const name arity) ts) _ (fun _ hv => hv.constant)
        exact MaterializeProof.start_ok hw hd args fun _ e =>
          Sim.step (sim_startLoop (e.1.symm.trans hw) hd (args.ext e) (sim_ordinary name arity (args.ext e)))
      · split
        · apply Sim.map (j := call ctx (.const name arity) ts) _ (fun _ hv => hv.constant)
          exact FilterProof.start_ok hw hd args (Sim.step generic)
        · exact generic
  · split
    · exact sim_method (by assumption) args (sim_ordinary name arity args)
    · split
      · exact sim_order (by assumption) args (fun h => sim_ordinary name arity h)
      · split
        · exact sim_byteFold (by assumption) args (fun _ e => sim_ordinary name arity (args.ext e))
        split
        · exact sim_numeric (by assumption) args (sim_ordinary name arity args)
        · exact sim_ordinary name arity args

theorem sim_constant (hw : w.ctx = ctx) (name : Name) (arity : Nat) (args : ArgsRel w cs ts) :
    Sim ctx w (constant ctx name arity cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold constant
  split
  · rename_i op h
    apply Sim.map (j := call ctx (.const name arity) ts) _ (fun _ hv => hv.constant)
    exact ListsProof.shortcut_ok hw args h fun _ e =>
      Sim.step (sim_constantBase (e.1.symm.trans hw) name arity (args.ext e))
  · exact sim_constantBase hw name arity args

theorem sim_closedCall {e : Expr} {g : Closure} (locals : Locals w ρ σ) (h : closedCall? e ρ = some g) :
    Sim ctx w (demandCall g) (call ctx (Spec.read e 0 σ) []) := by
  unfold closedCall? at h
  split at h <;> try contradiction
  rename_i x hx
  split at h <;> try contradiction
  cases h
  rw [← closeSmall?_eq locals.bound hx]
  exact .bindArg (.term w _) fun _ _ _ r => .force r fun _ _ _ _ hv ok => .done hv ok

theorem sim_callback {i j : Nat} {g : Closure} (locals : Locals w ρ σ)
    (h : callback? ρ i j = some g) :
    Sim ctx w (demandCall g) (call ctx (Spec.read (.app (.bvar i) (.bvar j)) 0 σ) []) := by
  unfold callback? at h
  split at h
  · rename_i _ _ b _ xs x hi hj
    split at h <;> try contradiction
    have fn := locals.bound i _ hi
    have arg := locals.bound j _ hj
    simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    generalize σ i = f at fn ⊢
    cases fn with
    | @expr _ _ τ closed bound =>
      apply Sim.step
      apply Sim.step
      simp only [Spec.read, Spec.step, read_push _ _ closed]
      exact sim_closedCall ((Locals.mk closed bound).push arg) h
  · rename_i f _ y ys _ hi hj
    split at h
    · cases h
      have hf := locals.bound i _ hi
      have hy := locals.bound j _ hj
      have empty : Locals w #[] (fun _ => .stuck) :=
        ⟨by intro _ _ _; rfl, by simp [local?_eq]⟩
      have arg : Related w (.mk y ys) (σ j) := by cases hy; assumption
      have ls := (empty.push hf).push arg
      have r : Related w (.mk (.app (.bvar 1) (.bvar 0)) #[f, .mk y ys])
          (Spec.read (.app (.bvar i) (.bvar j)) 0 σ) := .expr ls.closed ls.bound
      exact .bindArg r fun _ _ _ rel => .force rel fun _ _ _ _ hv ok => .done hv ok
    · exact sim_closedCall locals h
  · exact sim_closedCall locals h

theorem sim_shareApp {e : Expr} {g : Closure} (locals : Locals w ρ σ) (args : ArgsRel w cs ts)
    (h : shareApp? e ρ cs.isEmpty = some g) :
    Sim ctx w (demandCall g) (call ctx (Spec.read e 0 σ) ts) := by
  cases args with
  | cons => contradiction
  | nil =>
    simp only [shareApp?, List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    · exact sim_callback locals h
    · split at h <;> try contradiction
      split at h <;> try contradiction
      exact sim_closedCall locals h
    · exact sim_closedCall locals h

theorem Sim.bindAppArg {f a : Expr} {k : Closure → Action} {j : Job} (h : Related w c t)
    (next : ∀ u x, Ext w u → Related u x t → Sim ctx u (k x) j) :
    Sim ctx w (Machine.bindAppArg f a c k) j := by
  unfold Machine.bindAppArg
  split
  · cases c <;> first | exact .delayExpr h next | contradiction
  · exact next _ _ (.refl _) h

theorem sim_enter (hw : w.ctx = ctx) (e : Expr) (locals : Locals w ρ σ) (args : ArgsRel w cs ts) :
    Sim ctx w (enter ctx e ρ cs) (call ctx (Spec.read e 0 σ) ts) := by
  induction e generalizing w ρ σ cs ts <;> simp only [enter, Spec.read]
  case app f a ih _ =>
    split
    · exact sim_shareApp locals args (by assumption)
    apply Sim.step
    exact .bindAppArg (locals.close a) (fun u x g r =>
      ih (g.1.symm.trans hw) (locals.ext g) (.cons r (args.ext g)))
  case lam _ _ body _ _ ih =>
    cases args with
    | nil => exact .stuck
    | cons h tail =>
      apply Sim.step
      simp only [Spec.step, read_push _ _ locals.closed]
      exact ih hw (locals.push h) tail
  case letE _ _ value body _ _ _ ih =>
    apply Sim.step
    simp only [Spec.step, read_push _ _ locals.closed]
    exact .bindArg (locals.close value) (fun u x g r =>
      ih (g.1.symm.trans hw) ((locals.ext g).push r) (args.ext g))
  case mdata _ _ ih => exact ih hw locals args
  case bvar i =>
    split
    · rename_i c hi
      exact .applyClosure (locals.bound i c hi) args
    · exact .stuck
  case forallE _ d b _ _ _ =>
    split <;> try exact .stuck
    rename_i h
    apply Sim.step
    have he : ts.isEmpty = cs.isEmpty := by cases args <;> rfl
    simp only [Spec.step, he, h, read_push _ _ locals.closed]
    exact .pure (.type (.cons (locals.close d) (.cons ((locals.push (.term w (.sort .zero))).close b) .nil)))
  case const name us => exact .step (sim_constant hw name us.length args)
  case lit l =>
    cases l <;> cases args <;> try exact .stuck
    · simp only [enter, List.isEmpty_nil, ↓reduceIte, numeral]
      split
      · exact .step (.pure .nat)
      · exact .stuck
    · exact .step (.pure .str)
    · exact .step (.pure .bytes)
  case proj s i receiver _ =>
    refine ListRecProof.project hw (locals.close receiver) args ?_
    apply Sim.step
    refine .force (locals.close receiver) ?_
    rintro u v b g hv ⟨k, hk⟩
    suffices Sim ctx u _ (fun n =>
        Spec.project ctx.env (Spec.eval ctx.env ctx.maxBytes n) s i ts b) by
      apply this.same
      refine ⟨k, fun n hn => ?_⟩
      simp only [Spec.step, call] at hk ⊢
      rw [hk n hn]; rfl
    cases hv <;> simp only [project, Spec.project] <;> try exact .stuck
    case str =>
      cases args <;> simp only [List.isEmpty_nil, List.isEmpty_cons] <;>
        split <;> first | exact .pure .bytes | exact .stuck
    case bytes =>
      cases args <;> simp only [List.isEmpty_nil, List.isEmpty_cons] <;>
        split <;> first | exact .pure (.ctor (.cons .bytes .nil)) | exact .stuck
    case ctor fields =>
      simp only [Id.run, pure, Pure.pure]
      split <;> try exact .stuck
      rename_i info he
      split <;> try exact .stuck
      rename_i h
      split <;> try exact .stuck
      rename_i field hi
      obtain ⟨x, hx, rel⟩ := fields.get hi
      simp at h
      simp only [he, hx, guard, h, beq_self_eq_true, ↓reduceIte, bind, Option.bind]
      exact .applyClosure rel (args.ext g)
  all_goals exact .stuck

theorem sim_light_byte {slow : Args → Action} (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (call ctx (.const ``UInt8.toNat 0) ts)) :
    Sim ctx w (Light.byte ctx cs slow) (call ctx (.const ``UInt8.toNat 0) ts) := by
  unfold Light.byte
  split <;> try exact fallback
  rename_i x ls
  split <;> try exact fallback
  rename_i h
  cases args with
  | cons hx tail =>
    cases tail
    cases hx with
    | expr cl bound =>
      have arg := (Locals.mk cl bound).close x
      refine .force arg ?_
      intro u v b _ hv he
      cases hv <;> try exact .stuck
      simp only [numeral]
      split <;> try exact .stuck
      have val := NumericProof.byte_ok (ctx := ctx) (σ := fun _ => _) (fun _ => arg.closed) he h
      exact .done .nat val.unapp

theorem sim_light_enter (hw : w.ctx = ctx) (n : Nat) (e : Expr) (locals : Locals w ρ σ)
    (args : ArgsRel w cs ts) :
    Sim ctx w (Light.enter ctx n e ρ cs) (call ctx (Spec.read e 0 σ) ts) := by
  induction n generalizing e ρ σ cs ts with
  | zero => exact .call (.expr locals.closed locals.bound) args
  | succ n ih =>
    cases e <;> try exact sim_enter hw _ locals args
    case app f a =>
      exact .step (ih f locals (.cons (locals.close a) args))
    case lam _ _ body _ =>
      cases args with
      | nil => exact .stuck
      | cons h tail =>
        simp only [Light.enter, Spec.read]
        apply Sim.step
        simp only [Spec.step, read_push _ _ locals.closed]
        exact ih body (locals.push h) tail
    case letE _ _ value body _ =>
      simp only [Light.enter, Spec.read]
      apply Sim.step
      simp only [Spec.step, read_push _ _ locals.closed]
      exact ih body (locals.push (locals.close value)) args
    case mdata _ body => exact ih body locals args
    case const name us =>
      simp only [Light.enter, Spec.read]
      split
      · exact .stuck
      · split
        · rename_i h
          simp at h
          obtain ⟨rfl,rfl⟩ := h
          exact sim_light_byte args (.step (sim_ordinaryWith false _ _ args))
        · exact .step (sim_ordinaryWith _ name us.length args)

-- No bindings are allocated, so all forces run in the same world.
theorem simulate_light (hw : w.ctx = ctx) {a : Action} {j : Job} {left : Nat}
    (sim : Sim ctx w a j) (n : Nat) (h : Light.eval ctx n a = some (v, left)) :
    ∃ b, ValRel w v b ∧ Gives j b := by
  induction n using Nat.strongRecOn generalizing a j v left with
  | ind n ih =>
    cases n with
    | zero => simp [Light.eval] at h
    | succ n =>
      cases sim with
      | stuck | delay => simp [Light.eval] at h
      | done rel ok =>
        rw [Light.eval] at h
        cases h
        exact ⟨_, rel, ok⟩
      | eval rel args ok =>
        cases rel <;> try solve | simp [Light.eval] at h
        case expr hc bound =>
          rw [Light.eval] at h
          obtain ⟨b, hv, hb⟩ := ih n (Nat.lt_succ_self _)
            (sim_light_enter hw 16 _ ⟨hc, bound⟩ args) h
          exact ⟨b, hv, ok b hb⟩
        case nat =>
          cases args with
          | cons => simp [Light.eval] at h
          | nil =>
            rw [Light.eval] at h
            cases h
            exact ⟨_, .nat, ok _ ⟨1, fun k hk => by cases k <;> first | contradiction | rfl⟩⟩
      | @force _ c t k _ rel next =>
        rw [Light.eval] at h
        cases he : Light.eval ctx n (.eval c []) with
        | none => simp [he] at h
        | some res =>
          obtain ⟨x, m⟩ := res
          simp only [he] at h
          split at h <;> try contradiction
          obtain ⟨y, hv, hy⟩ := ih n (Nat.lt_succ_self _) (.call rel .nil) he
          exact ih m (Nat.lt_succ_of_le (by assumption)) (next w x y (.refl _) hv hy) h

theorem sim_step (hw : w.ctx = ctx) (valid : Valid ctx w cache) (rel : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (step ctx cache c cs) (call ctx t ts) := by
  cases rel with
  | expr hc bound => exact sim_enter hw _ ⟨hc, bound⟩ args
  | nat => cases args with
    | nil => exact .step (.pure .nat)
    | cons => exact .stuck
  | known _ hs =>
    subst ctx
    cases args with
    | cons => exact .stuck
    | nil => exact .done .nat hs
  | selector fn _ => exact .call fn args
  | @bytes a i =>
    cases args with
    | cons => exact .stuck
    | nil =>
      apply Sim.step
      simp only [step, stepWith, Spec.step, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      split
      · let e := mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit a[i].toNat)
        simp only [byteHead, byteTable, Array.getElem_ofFn]
        exact .pure (.ctor (.cons (.shared rfl (fun n => by cases n <;> rfl) (.term w e))
          (.cons .bytes .nil)))
      · exact .pure (.ctor .nil)
  | loop spec ha hb hf hz hx key =>
    cases args with
    | cons => exact .stuck
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        simp only [denotation, key, Option.some.injEq] at hs
        subst s
        exact .done rv ok
      · subst ctx
        exact sim_loop rfl spec ha hb hf hz hx spec.nil spec.cons spec.zero spec.other spec.skip (spec.fresh _ _ _ _ _)
  | nil _ hs =>
    subst ctx
    cases args with
    | cons => exact .stuck
    | nil => exact .done (.ctor .nil) hs
  | cell _ hs hx ht =>
    subst ctx
    cases args with
    | cons => exact .stuck
    | nil => exact .done (.ctor (.cons hx (.cons ht .nil))) hs
  | cursor hc literal pend hx len each =>
    subst ctx
    cases args with
    | cons => exact .stuck
    | nil =>
      exact sim_cursor rfl literal hc hx (.ofPointwise len each) pend 256
        (fun _ _ _ _ hv he => .done hv he)
  | record _ he len each =>
    subst ctx
    cases args with
    | cons => exact .stuck
    | nil => exact .done (.ctor (.ofPointwise len each)) he
  | treeIH spec ha hb hm hf hx key =>
    cases args with
    | cons => exact .stuck
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        simp only [denotation, key, Option.some.injEq] at hs
        subst s
        exact .done rv ok
      · subst ctx
        exact TreeProof.value rfl spec ha hb hm hf hx spec.step spec.fresh
  | listIH spec ha hb hf hx key =>
    cases args with
    | cons => exact .stuck
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        simp only [denotation, key, Option.some.injEq] at hs
        subst s
        exact .done rv ok
      · subst ctx
        exact ListRecProof.value rfl spec ha hb hf hx spec.step spec.fresh
  | @merge k n pairs p xs ys l r spec hl hr key =>
    cases args with
    | cons => exact .stuck
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        simp only [denotation, key, Option.some.injEq] at hs
        subst s
        exact .done rv ok
      · subst ctx
        refine MergeProof.loop rfl spec hl hr (v := .lit (.natVal n))
          (fun _ _ => rfl) (.step ⟨0,fun _ _ => rfl⟩) spec.step ?_
        intro x y l r k
        simp only [Derive.Merge.cont, fill, spec.fresh]
        rfl
  | shared key _ body =>
    cases args with
    | cons h tail => exact .call body (.cons h tail)
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        rw [key] at hs
        cases hs
        exact .done rv ok
      · exact .call body .nil

theorem observe_eq (rel : ValRel w v b) (n : Nat) (cache : Heap) :
    Spec.observe (some b) = observe (some (v, n, cache)) := by
  cases rel <;> try rfl
  case ctor fields =>
    cases fields with
    | nil =>
      simp only [Spec.observe, observe]
      split <;> split <;> simp_all
    | cons => simp [Spec.observe, observe]

end Soundness

open Soundness

variable {env : Decls} {e : Expr} {fuel maxBytes cacheSize : Nat} {r : LBool}

theorem Machine.evalBool_eventually (h : Machine.evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ k, ∀ n ≥ k, Spec.evalBool env e n maxBytes = r := by
  unfold Machine.evalBool at h
  split at h
  · rename_i hc
    let ctx : Context := ⟨env, maxBytes⟩
    let w : World := ⟨ctx, fun _ => none⟩
    have valid : Valid ctx w (Array.replicate cacheSize .empty) := by
      intro i v hv
      rw [lookup_empty] at hv
      contradiction
    cases he : Machine.eval ctx fuel (.eval (.mk e #[]) []) ⟨Array.replicate cacheSize .empty, 1⟩ with
    | none =>
      rw [he] at h
      exact False.elim (hr h.symm)
    | some res =>
      obtain ⟨v, left, out⟩ := res
      rw [he] at h
      obtain ⟨u, b, _, _, _, rel, k, hk⟩ :=
        simulate sim_step fuel (cache := ⟨Array.replicate cacheSize .empty, 1⟩)
          (w := w) rfl (.call (.term w e) .nil) valid (fun _ _ => rfl) he
      simp [closed] at hc
      refine ⟨k, fun n hn => ?_⟩
      simp [Spec.evalBool, hc]
      rw [show Spec.eval env maxBytes n (Spec.term e) [] = some b from hk n hn]
      exact (observe_eq rel left out).trans h
  · exact False.elim (hr h.symm)

/-- Unsharing a successful evaluation may require a different fuel budget. -/
public theorem Machine.evalBool_sound (h : Machine.evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n maxBytes = r := by
  obtain ⟨k, hk⟩ := Machine.evalBool_eventually h hr
  exact ⟨k, hk k (Nat.le_refl k)⟩

/-- Every definite result of the optimized evaluator is obtained by direct substitution. -/
public theorem evalBool_sound (h : evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n maxBytes = r := by
  rw [evalBool_eq_machine env e fuel maxBytes cacheSize] at h
  exact Machine.evalBool_sound h hr

/-- Polling can interrupt the exported evaluator, but cannot change a definite answer. -/
public theorem evalBoolWith_sound {check : Nat → BaseIO Bool} {max : USize} {s : ST.Internal.Void IO.RealWorld}
    (h : (evalBoolWith env e max check s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n max.toNat = r := by
  rcases evalBoolWith_refines env e max check s with stop | ok
  · exact False.elim (hr (h.symm.trans stop))
  · exact Machine.evalBool_sound (ok.symm.trans h) hr

theorem evalBoolForKernel_sound {env : Environment} {max : USize} {s : ST.Internal.Void IO.RealWorld}
    (h : (evalBoolForKernel env e max s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n max.toNat = r :=
  evalBoolWith_sound (env := env) (check := checkSystem) h hr

theorem evalBoolCached_sound {env : Environment} {max : USize} {ref : CodeCache env max}
    {s : ST.Internal.Void IO.RealWorld}
    (h : (evalBoolCached env e max ref s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n max.toNat = r := by
  rcases evalBoolCached_refines env e max ref s with stop | ok
  · exact False.elim (hr (h.symm.trans stop))
  · exact Machine.evalBool_sound (ok.symm.trans h) hr

public theorem evalBoolLight_sound (h : evalBoolLight env e fuel maxBytes = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n maxBytes = r := by
  unfold evalBoolLight at h
  cases hc : closed e with
  | false => simp [hc] at h; exact False.elim (hr h.symm)
  | true =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    let ctx : Context := ⟨env, maxBytes⟩
    let w : World := ⟨ctx, fun _ => none⟩
    cases he : Light.eval ctx fuel (.eval (.mk e #[]) []) with
    | none => rw [he] at h; exact False.elim (hr h.symm)
    | some res =>
      obtain ⟨v, left⟩ := res
      rw [he] at h
      obtain ⟨b, rel, k, hk⟩ := simulate_light (w := w) rfl (.call (.term w e) .nil) fuel he
      simp [closed] at hc
      refine ⟨k, ?_⟩
      simp [Spec.evalBool, hc]
      rw [show Spec.eval env maxBytes k (Spec.term e) [] = some b from hk k (Nat.le_refl k)]
      apply (observe_eq rel left ⟨#[], 1⟩).trans
      cases v <;> try exact h
      case ctor name fields =>
        cases fields <;> simp only [observe] at * <;> try exact h
        split at h <;> simp_all

theorem selectAnswer_sound {ctx : Context} {p : Option (Fast.Progress ctx e)} {res : Option LBool}
    (hc : closed e) (hg : res = some r → ∃ n, Spec.evalBool ctx.env e n ctx.maxBytes = r)
    (h : selectAnswer res p = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool ctx.env e n ctx.maxBytes = r := by
  unfold selectAnswer at h
  split at h
  · exact hg (congrArg some h)
  · exact hg (congrArg some h)
  · cases p with
    | none => exact False.elim (hr h.symm)
    | some p =>
      change Fast.answer p = r at h
      exact Machine.evalBool_sound ((Fast.answer_result p hc (h ▸ hr)).symm.trans h) hr

theorem schedule_sound {steps depth : Nat} {ctx : Context} {p : Fast.Progress ctx e} {s : ST.Internal.Void IO.RealWorld}
    {check : Nat → BaseIO Bool} {save : Fast.Table ctx → BaseIO Unit}
    (hc : closed e) (h : (schedule steps depth p check save s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool ctx.env e n ctx.maxBytes = r := by
  unfold schedule at h
  split at h
  · dsimp only at h
    exact Machine.evalBool_sound ((Fast.answer_result p hc (h ▸ hr)).symm.trans h) hr
  · rw [bind_val, bind_val, bind_val] at h
    exact selectAnswer_sound hc (fun hg => Graph.evalScheduled_sound hg hr) h hr

theorem evalShared_sound {blocks : Nat} {ctx : Context} {s : ST.Internal.Void IO.RealWorld}
    {check : Nat → BaseIO Bool} {load : BaseIO (Fast.Table ctx)} {save : Fast.Table ctx → BaseIO Unit}
    (h : (evalShared blocks ctx e check load save s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool ctx.env e n ctx.maxBytes = r := by
  cases hc : closed e with
  | false => simp only [evalShared,hc,Bool.false_eq_true,↓reduceIte] at h; exact False.elim (hr h.symm)
  | true =>
    rw [evalShared, ite_eq_left hc, bind_val, bind_val] at h
    generalize (Fast.resume check blocks (Fast.start ctx e (load s).val) (load s).state).val = p at h
    cases p with
    | none => exact False.elim (hr h.symm)
    | some p => exact schedule_sound hc h hr

theorem evalDecision_sound {max : USize} {s : ST.Internal.Void IO.RealWorld}
    {check : Nat → BaseIO Bool} {load : BaseIO (Fast.Table ⟨env,max.toNat⟩)}
    {save : Fast.Table ⟨env,max.toNat⟩ → BaseIO Unit}
    (h : (evalDecision env e max check load save s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n max.toNat = r := by
  unfold evalDecision at h
  cases he : Light.route e <;> rw [he] at h
  · exact False.elim (hr h.symm)
  · cases hl : evalBoolLight env e (Light.budget e) max.toNat <;> rw [hl] at h
    · exact evalBoolLight_sound (hl.trans h) hr
    · exact evalBoolLight_sound (hl.trans h) hr
    · exact evalShared_sound h hr
  · exact evalShared_sound h hr

public theorem evalDecisionWith_sound {max : USize} {s : ST.Internal.Void IO.RealWorld}
    {check : Nat → BaseIO Bool} (h : (evalDecisionWith env e max check s).val = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n max.toNat = r :=
  evalDecision_sound h hr

theorem evalDecisionCached_sound {env : Environment} {max : USize} {ref : CodeCache env max}
    {s : ST.Internal.Void IO.RealWorld} (h : (evalDecisionCached env e max ref s).val = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n max.toNat = r :=
  evalDecision_sound (env := env) h hr

end Lean.Kernel.Nbe
