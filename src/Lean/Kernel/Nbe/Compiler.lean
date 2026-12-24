/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Machine

/-!
Compile constants on demand and cache the code by name and universe arity.
A definition can have a precomputed constructor, a projection, or a selector
with fixed branches. `Lean.Kernel.Nbe.CompilerProofs` proves that these shortcuts
preserve the behavior of the abstract machine.
-/

namespace Lean.Kernel.Nbe.Fast

open Machine

namespace Selector

-- A slot is either a known argument or the single input of the function.
abbrev Slot := Option Closure

def argument (e : Expr) (locals : Array Slot) : Option Slot :=
  match e with
  | .bvar i => local? locals i
  | _ =>
    let c := Closure.mk e #[]
    if e.hasLooseBVars || delays c then none else some (some c)

def staticArgs : List Slot → Option Args
  | [none] => some []
  | some c :: xs => (staticArgs xs).map (c :: ·)
  | _ => none

-- Repack the selected branch as a single variable lookup, preserving its eval step.
def compact (ctx : Context) (a : Action) : Action :=
  match a with
  | .eval (.mk f locals) args =>
    match enter ctx f locals args with
    | .eval (.thunk ..) [] => a
    | .eval c [] => .eval (.mk (.bvar 0) #[c]) []
    | _ => a
  | _ => a

structure Branch (ctx : Context) (k : Value → Action) where
  ctor : Name
  a : Action
  ok : a = compact ctx (k (.ctor ctor []))

def tableSize : UInt64 := 512

def index (name : Name) : Nat := (name.hash % tableSize).toNat

def branches (ctx : Context) (r : RecursorVal) (k : Value → Action) :
    Array (Option (Branch ctx k)) :=
  -- Each precomputed branch may visit the entire argument list. Bound this work
  -- even for large recursors. A miss uses the original continuation.
  (r.rules.take 256).foldl (init := Array.replicate tableSize.toNat none) fun table rule =>
    if rule.nfields == 0 then
      let a := k (.ctor rule.ctor [])
      let b : Branch ctx k := ⟨rule.ctor, compact ctx a, rfl⟩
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

abbrev Plan := Nat × (Value → Action)

def finish (ctx : Context) (r : RecursorVal) (args : List Slot) : Option Plan :=
  match recInduct? ctx r, staticArgs args with
  | some ind, some cs =>
    if cs.length = r.getMajorIdx ∧ r.getFirstIndexIdx ≤ cs.length then
      let k := applyRule r ind cs
      some (0, lookup k (branches ctx r k))
    else none
  | _, _ => none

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

def traceLimit := 1024

structure Compiled (ctx : Context) (e : Expr) where
  cost : Nat
  k : Value → Action
  ok : ∃ n, trace ctx traceLimit e #[] [none] = some (n, k) ∧ cost = n + 1

def compile (ctx : Context) (e : Expr) : Option (Compiled ctx e) :=
  match h : trace ctx traceLimit e #[] [none] with
  | none => none
  | some (cost, k) => some ⟨cost+1, k, cost, h, rfl⟩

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

@[inline] def Projection.apply (p : Projection) (ctx : Context) (args : Args)
    (c : KnownCtor ctx p.typeName) : Action :=
  match args.drop p.skip with
  | [] => .stuck
  | x :: xs => .force x (c.project p.index xs)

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

-- The environment is fixed for the lifetime of the table.
structure Entry (ctx : Context) where
  name : Name
  arity : Nat
  code : Code ctx
  ok : code = compile ctx name arity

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
    let e : Entry ctx := ⟨name, arity, compile ctx name arity, rfl⟩
    (e.code, table.setIfInBounds slot (some e))

end Lean.Kernel.Nbe.Fast
