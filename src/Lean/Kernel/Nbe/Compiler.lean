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
import all Lean.Kernel.Nbe.Machine

/-!
Cache compiled constants during an evaluation. Each table entry certifies
that running its code is equivalent to unfolding the constant at the recorded arity.
An entry can also carry a precomputed constructor, a projection, or a selector with
fixed branches. The fast machine uses the accompanying proofs when skipping steps.
-/

namespace Lean.Kernel.Nbe.Fast

open Machine

namespace Selector

-- A slot is either a known argument or the single input of the function.
abbrev Slot := Option Closure
def subst (x : Closure) (s : Slot) := s.getD x

def argument (e : Expr) (locals : Array Slot) : Option Slot :=
  match e with
  | .bvar i => local? locals i
  | _ =>
    let c := Closure.mk e #[]
    if e.hasLooseBVars || delays c then none else some (some c)

theorem argument_eq (e : Expr) (locals : Array Slot) (s : Slot) (h : argument e locals = some s)
    (x : Closure) (ok : delays x = false) (clean : ∀ c, some c ∈ locals → delays c = false) :
    close e (locals.map (subst x)) = subst x s ∧ delays (subst x s) = false := by
  unfold argument at h
  split at h
  · rename_i i
    unfold local? at h
    split at h <;> try contradiction
    rename_i hi
    have he := Option.some.inj h
    have hm : s ∈ locals := he ▸ Array.getElem_mem ..
    simp [close, local?, hi, he]
    cases s with
    | none => exact ok
    | some c => exact clean c hm
  · simp only at h
    split at h <;> try contradiction
    rename_i he
    cases h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at he
    rename_i hne
    cases e with
    | bvar i => exact False.elim (hne i rfl)
    | _ => simp [close, subst, he]

def staticArgs : List Slot → Option Args
  | [none] => some []
  | some c :: xs => (staticArgs xs).map (c :: ·)
  | _ => none

theorem staticArgs_eq (xs : List Slot) (cs : Args) (h : staticArgs xs = some cs) (x : Closure) :
    xs.map (subst x) = cs ++ [x] := by
  induction xs generalizing cs with
  | nil => contradiction
  | cons s xs ih =>
    cases s with
    | none =>
      cases xs <;> simp [staticArgs] at h
      subst cs
      rfl
    | some c =>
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

-- Repack the selected branch as a single variable lookup, preserving its eval step.
def compact (ctx : Context) (a : Action) : Action :=
  match a with
  | .eval (.mk f locals) args =>
    match enter ctx f locals args with
    | .eval (.thunk ..) [] => a
    | .eval c [] => .eval (.mk (.bvar 0) #[c]) []
    | _ => a
  | _ => a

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

structure Branch (ctx : Context) (k : Value → Action) where
  ctor : Name
  a : Action
  valid : ∀ n cache, Machine.eval ctx n a cache = Machine.eval ctx n (k (.ctor ctor [])) cache

def tableSize : UInt64 := 512

def index (name : Name) : Nat := (name.hash % tableSize).toNat

def branches (ctx : Context) (r : RecursorVal) (k : Value → Action) :
    Array (Option (Branch ctx k)) :=
  -- Each precomputed branch may visit the entire argument list. Bound this work
  -- even for large recursors. A miss uses the original continuation.
  (r.rules.take 256).foldl (init := Array.replicate tableSize.toNat none) fun table rule =>
    if rule.nfields == 0 then
      let a := k (.ctor rule.ctor [])
      let b : Branch ctx k := ⟨rule.ctor, compact ctx a, compact_eq ctx a⟩
      table.setIfInBounds (index rule.ctor) (some b)
    else table

def lookup {ctx : Context} (k : Value → Action) (table : Array (Option (Branch ctx k)))
    (v : Value) : Action :=
  match v with
  | .ctor name [] =>
    match table[index name]? with
    | some (some b) => if b.ctor == name then b.a else k v
    | _ => k v
  | _ => k v

theorem lookup_eq {ctx : Context} (k : Value → Action) (table : Array (Option (Branch ctx k)))
    (v : Value) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (lookup k table v) cache = Machine.eval ctx n (k v) cache := by
  unfold lookup
  split <;> try rfl
  split <;> try rfl
  rename_i b _
  split <;> try rfl
  rename_i h
  rw [← beq_iff_eq.mp h]
  exact b.valid n cache

theorem force_eq {ctx : Context} (k : Value → Action) (table : Array (Option (Branch ctx k)))
    (x : Closure) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (.force x k) cache = Machine.eval ctx n (.force x (lookup k table)) cache := by
  cases n with
  | zero => simp [Machine.eval]
  | succ n =>
    rw [Machine.eval, Machine.eval]
    simp only [lookup_eq]

abbrev Plan := Nat × (Value → Action)

def finish (ctx : Context) (r : RecursorVal) (args : List Slot) : Option Plan :=
  match recInduct? ctx r, staticArgs args with
  | some ind, some cs =>
    if cs.length = r.getMajorIdx ∧ r.getFirstIndexIdx ≤ cs.length then
      let k := applyRule r ind cs
      some (0, lookup k (branches ctx r k))
    else none
  | _, _ => none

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

-- Only follow prefixes that neither delay nor force an argument. Delta steps
-- count against the original fuel, even when the compiled selector runs.
def trace (ctx : Context) : Nat → Expr → Array Slot → List Slot → Option Plan
  | 0, _, _, _ => none
  | n+1, e, locals, args =>
    match e with
    | .app f a =>
      match argument a locals with
      | some s => trace ctx n f locals (s :: args)
      | none => none
    | .lam _ _ b _ =>
      match args with
      | s :: args => trace ctx n b (locals.push s) args
      | [] => none
    | .const name us =>
      match primitive? ctx name us.length, ctx.env.find? name with
      | none, some info =>
        if info.levelParams.length != us.length then none else
        match info with
        | .defnInfo d =>
          if d.safety != .safe then none else
          match trace ctx n d.value #[] args with
          | some (cost, k) => some (cost+1, k)
          | none => none
        | .recInfo r => finish ctx r args
        | _ => none
      | _, _ => none
    | _ => none

theorem trace_eq (ctx : Context) (budget : Nat) (e : Expr) (locals : Array Slot)
    (args : List Slot) (p : Plan) (h : trace ctx budget e locals args = some p)
    (x : Closure) (ok : delays x = false)
    (hl : ∀ c, some c ∈ locals → delays c = false)
    (ha : ∀ c, some c ∈ args → delays c = false) (n : Nat) (cache : Heap) :
    Machine.eval ctx n (enter ctx e (locals.map (subst x)) (args.map (subst x))) cache =
      Machine.eval ctx (n - p.1) (.force x p.2) cache := by
  induction budget generalizing e locals args p n with
  | zero => contradiction
  | succ b ih =>
    rw [trace.eq_def] at h
    cases e <;> try contradiction
    case app f a =>
      simp only at h
      split at h <;> try contradiction
      rename_i s hs
      have ⟨hc, hd⟩ := argument_eq a locals s hs x ok hl
      rw [enter, hc, bindArg, ite_eq_right (by simp [hd])]
      apply ih f locals (s :: args) p h hl
      intro c he
      rcases List.mem_cons.mp he with he | he
      · subst s; exact hd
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

structure Compiled (ctx : Context) (e : Expr) where
  cost : Nat
  k : Value → Action
  valid : ∀ x, delays x = false → ∀ n cache,
    Machine.eval ctx n (.eval (.mk e #[]) [x]) cache = Machine.eval ctx (n - cost) (.force x k) cache

def compile (ctx : Context) (e : Expr) : Option (Compiled ctx e) :=
  match h : trace ctx 1024 e #[] [none] with
  | none => none
  | some (cost, k) =>
    some ⟨cost+1, k, by
      intro x ok n cache
      cases n with
      | zero => simp [Machine.eval]
      | succ n =>
        rw [Machine.eval, Nat.succ_sub_succ_eq_sub]
        simpa only [step, stepWith, Array.map_empty, List.map_cons, List.map_nil, subst,
          Option.getD_none]
          using trace_eq ctx _ e #[] [none] (cost,k) h x ok (by simp) (by simp) n cache⟩

end Selector

-- Recognize a projection by its body, independently of names and instance arguments.
structure Projection where
  skip : Nat
  typeName : Name
  index : Nat

def projection? : Nat → Expr → Option Projection
  | n+1, .lam _ _ body _ =>
    match body with
    | .proj s i (.bvar 0) => some ⟨0, s, i⟩
    | _ => (projection? n body).map fun p => {p with skip := p.skip + 1}
  | _, _ => none

structure KnownCtor (ctx : Context) (s : Name) where
  name : Name
  ok : ∃ info, ctx.env.find? name = some (.ctorInfo info) ∧ info.induct = s

def knownCtor (ctx : Context) (s : Name) : Option (KnownCtor ctx s) := do
  let some (.inductInfo ind) := ctx.env.find? s | none
  let [name] := ind.ctors | none
  match h : ctx.env.find? name with
  | some (.ctorInfo info) =>
    if hi : info.induct = s then some ⟨name, info, h, hi⟩ else none
  | _ => none

def KnownCtor.project {ctx : Context} {s : Name} (c : KnownCtor ctx s)
    (i : Nat) (args : Args) (v : Value) : Action :=
  match v with
  | .ctor name fields =>
    if c.name == name then
      match fields[i]? with
      | some x => applyClosure x args
      | none => .stuck
    else Machine.project ctx s i args v
  | _ => Machine.project ctx s i args v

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

@[inline] def Projection.apply (p : Projection) (ctx : Context) (args : Args)
    (c : KnownCtor ctx p.typeName) : Action :=
  match args.drop p.skip with
  | [] => .stuck
  | x :: xs => .force x (c.project p.index xs)

theorem projection_eq (ctx : Context) (budget : Nat) (e : Expr) (locals : Array Closure)
    (args : Args) (p : Projection) (h : projection? budget e = some p)
    (c : KnownCtor ctx p.typeName) :
    p.apply ctx args c = enter ctx e locals args := by
  induction budget generalizing e locals args p with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case lam _ _ body _ =>
      rw [projection?.eq_def] at h
      simp only at h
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

inductive Code (ctx : Context) where
  | body (e : Expr) (sel : Option (Selector.Compiled ctx e))
  | projection (e : Expr) (p : Projection) (c : KnownCtor ctx p.typeName)
      (ok : projection? 16 e = some p)
  | apply (f : Args → Action)
  | recursor (r : RecursorVal) (ind : InductiveVal) (idx : Nat)
  | ready (e : Expr) (v : Value) (ok : enter ctx e #[] [] = .done v)

@[inline] def Code.run {ctx : Context} (code : Code ctx) (args : Args) : Action :=
  match code with
  | .body e _ | .ready e .. | .projection e .. => .eval (.mk e #[]) args
  | .apply f => f args
  | .recursor r ind idx =>
    match args.drop idx with
    | major :: extra => .force major (applyRuleWith r ind args extra)
    | [] => .stuck

-- Keep the checked inductive and major index in the table across calls.
def compileRec (ctx : Context) (r : RecursorVal) : Code ctx :=
  match recInduct? ctx r with
  | some ind => .recursor r ind r.getMajorIdx
  | none => .apply fun _ => .stuck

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

def constructorApp (ctx : Context) (e : Expr) : Bool :=
  if !e.isApp || e.approxDepth > 16 then false else
  match e.getAppFn with
  | .const name _ => (ctx.env.find? name).any (·.isCtor)
  | _ => false

-- A constant instance often reduces to a small constructor in one step.
def compileBody (ctx : Context) (e : Expr) : Code ctx :=
  if constructorApp ctx e then
    match h : enter ctx e #[] [] with
    | .done v => .ready e v h
    | _ => .body e none
  else match h : projection? 16 e with
    | some p =>
      match knownCtor ctx p.typeName with
      | some c => .projection e p c h
      | none => .body e none
    | none => .body e (Selector.compile ctx e)

theorem compileBody_eq (ctx : Context) (e : Expr) (args : Args) :
    (compileBody ctx e).run args = .eval (.mk e #[]) args := by
  unfold compileBody
  split
  · split <;> rfl
  · split <;> try rfl
    split <;> rfl

def compile (ctx : Context) (name : Name) (arity : Nat) : Code ctx :=
  match primitive? ctx name arity with
  | some op => .apply op
  | none =>
    match ctx.env.find? name with
    | none => .apply fun _ => .stuck
    | some info =>
      if info.levelParams.length != arity then .apply fun _ => .stuck
      else match info with
      | .defnInfo d =>
        if d.safety != .safe then .apply fun _ => .stuck
        else compileBody ctx d.value
      | .ctorInfo c => .apply fun args =>
        if args.length != c.numParams + c.numFields then .stuck
        else .done (.ctor name (args.drop c.numParams))
      | .recInfo r => compileRec ctx r
      | _ => .apply (constant ctx name arity)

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

-- Tables are local to an evaluation. Each entry certifies its code for this environment and
-- universe arity. A hash collision can only cause a miss.
structure Entry (ctx : Context) where
  name : Name
  arity : Nat
  code : Code ctx
  valid : ∀ args, code.run args = constant ctx name arity args

abbrev Table (ctx : Context) := Array (Option (Entry ctx))

-- Use two power-of-two banks. On the first double collision, start fresh
-- with larger banks. Further collisions preserve the first occupant so a
-- cheap miss cannot repeatedly evict an expensive selector.
def tableSize : UInt64 := 512
def initialSize : UInt64 := 64

def emptyTable (ctx : Context) : Table ctx := Array.replicate (2 * initialSize.toNat) none

@[inline] def resolve {ctx : Context} (table : Table ctx) (name : Name) (arity : Nat) :
    Code ctx × Table ctx :=
  let small := table.size == 2 * initialSize.toNat
  let size := if small then initialSize else tableSize
  let slot := (name.hash &&& (size - 1)).toNat
  match table[slot]? with
  | some (some e) =>
    if e.name == name && e.arity == arity then (e.code, table)
    else
      let alt := size.toNat + ((name.hash >>> 32) &&& (size - 1)).toNat
      match table[alt]? with
      | some (some e) =>
        if e.name == name && e.arity == arity then (e.code, table)
        else if small then
          insert (Array.replicate (2 * tableSize.toNat) none) (name.hash % tableSize).toNat
        else insert table alt
      | _ => insert table alt
  | _ => insert table slot
where
  insert (table : Table ctx) (slot : Nat) :=
    let e : Entry ctx := ⟨name, arity, compile ctx name arity, compile_eq ctx name arity⟩
    (e.code, table.setIfInBounds slot (some e))

theorem resolve_eq {ctx : Context} (table : Table ctx) (name : Name) (arity : Nat) (args : Args) :
    (resolve table name arity).1.run args = constant ctx name arity args := by
  simp only [resolve]
  repeat' first | exact compile_eq .. | split
  all_goals
    rename_i e _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2]
    exact e.valid args

end Lean.Kernel.Nbe.Fast
